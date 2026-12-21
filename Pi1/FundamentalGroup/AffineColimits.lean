/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.AlgebraicGeometry.ColimitsOver
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Category of schemes affine over an affine base

-/

@[expose] public section

universe w t u

noncomputable section

open CategoryTheory Limits Opposite TensorProduct

section

namespace CategoryTheory

variable {C : Type*} [Category C] (P Q : MorphismProperty C) [Q.IsMultiplicative]
  [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange]

/-- The pullback of `f` along the identity is isomorphic to the source of `f`. -/
@[simps! hom]
def Limits.pullbackIdIso [HasPullbacks C] {X Y : C} (f : X ⟶ Y) : pullback f (𝟙 Y) ≅ X :=
  asIso (pullback.fst f (𝟙 Y))

/-- Base change along the identity is isomorphic to the identity functor. -/
def MorphismProperty.Over.pullbackId [HasPullbacks C] (X : C) :
    MorphismProperty.Over.pullback P Q (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun A ↦ MorphismProperty.Over.isoMk (pullbackIdIso A.hom)
      (pullback.condition.trans (Category.comp_id _))) <| by
    intro A B f
    ext
    exact pullback.lift_fst _ _ _

/-- Base change along an isomorphism is an equivalence. -/
def MorphismProperty.Over.pullbackIso [HasPullbacks C] {X Y : C} (e : X ≅ Y) :
    P.Over Q X ≌ P.Over Q Y :=
  .mk (MorphismProperty.Over.pullback P Q e.inv) (MorphismProperty.Over.pullback P Q e.hom)
    ((MorphismProperty.Over.pullbackId P Q _).symm ≪≫
      MorphismProperty.Over.pullbackCongr e.hom_inv_id.symm ≪≫
      MorphismProperty.Over.pullbackComp e.hom e.inv)
    ((MorphismProperty.Over.pullbackComp e.inv e.hom).symm ≪≫
      MorphismProperty.Over.pullbackCongr e.inv_hom_id ≪≫
      MorphismProperty.Over.pullbackId P Q _)

end CategoryTheory

end

section

variable {C : Type*} [Category C]

instance MorphismProperty.top_isStableUnderBaseChange :
    (⊤ : MorphismProperty C).IsStableUnderBaseChange where
  of_isPullback _ _ := trivial

instance (P : MorphismProperty C) : (⊤ : MorphismProperty C).HasOfPostcompProperty P where
  of_postcomp _ _ _ _ := trivial

end

namespace AlgebraicGeometry

section

variable {P Q : MorphismProperty Scheme.{u}} [Q.IsMultiplicative] [P.IsStableUnderBaseChange]
  [Q.IsStableUnderBaseChange] [P.IsMultiplicative]
  [Q.IsStableUnderComposition]
variable {S : Scheme.{u}} {J : Type t} [Category J] (D : J ⥤ P.Over ⊤ S)
  {𝒰 : Scheme.OpenCover.{w} S} [Small.{u} 𝒰.I₀] [Category 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
  [𝒰.LocallyDirected]
variable (d : 𝒰.ColimitGluingData D)
--variable [∀ {i j : d.ι} (hij : d.ℬ i ≤ d.ℬ j),
--  PreservesColimitsOfShape J (MorphismProperty.Over.map Q (d.hPhom hij))]
variable [∀ (i j : 𝒰.I₀) (hij : i ⟶ j),
  PreservesColimitsOfShape J (MorphismProperty.Over.pullback P ⊤ (𝒰.trans hij))]
variable [IsZariskiLocalAtTarget P]

def Scheme.Cover.ColimitGluingData.mapCoconePullback (i : 𝒰.I₀) :
    (MorphismProperty.Over.pullback P ⊤ (𝒰.f i)).mapCocone
      d.gluedCocone ≅ d.cocone i := by
  refine Cocone.ext (d.pullbackGluedIso i) fun j ↦ ?_
  refine (Iso.eq_comp_inv (d.pullbackGluedIso i)).mp ?_
  ext : 1
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine (d.fst_gluedCocone_ι _ _).trans ?_
    exact (congr(_ ≫ $(d.pullbackGluedIso_inv_fst i)).symm.trans (Category.assoc _ _ _).symm)
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine (MorphismProperty.Over.w ((d.cocone i).ι.app j)).symm.trans ?_
    exact (congr(_ ≫ $(d.pullbackGluedIso_inv_snd i)).symm.trans (Category.assoc _ _ _).symm)

end

section

variable {X Y S : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine S] {f : X ⟶ S} {g : Y ⟶ S}

variable (f g)

def ΓpullbackIsoPushout : Γ(pullback f g, ⊤) ≅ pushout f.appTop g.appTop :=
  IsPushout.isoPushout (isPushout_appTop_of_isPullback <| IsPullback.of_hasPullback f g)

@[reassoc (attr := simp)]
lemma inl_ΓpullbackIsoPushout_inv :
    pushout.inl f.appTop g.appTop ≫ (ΓpullbackIsoPushout f g).inv = (pullback.fst f g).appTop := by
  simp [ΓpullbackIsoPushout]

@[reassoc (attr := simp)]
lemma inr_ΓpullbackIsoPushout_inv :
    pushout.inr f.appTop g.appTop ≫ (ΓpullbackIsoPushout f g).inv = (pullback.snd f g).appTop := by
  simp [ΓpullbackIsoPushout]

@[reassoc (attr := simp)]
lemma app_fst_ΓpullbackIsoPushout_hom :
     (pullback.fst f g).appTop ≫ (ΓpullbackIsoPushout f g).hom =
        pushout.inl f.appTop g.appTop := by
  simp [ΓpullbackIsoPushout]

@[reassoc (attr := simp)]
lemma app_snd_ΓpullbackIsoPushout_hom :
     (pullback.snd f g).appTop ≫ (ΓpullbackIsoPushout f g).hom =
        pushout.inr f.appTop g.appTop := by
  simp [ΓpullbackIsoPushout]

variable {f} in
/-- The isomorphism `Γ(X ×[S] Y, ⊤) ≅ Γ(X, ⊤) ⊗ Γ(Y, ⊤)` is natural in `X`. -/
lemma ΓpullbackIsoPushout_hom_naturality {X' : Scheme.{u}} [IsAffine X'] {f' : X' ⟶ S}
    (h : X' ⟶ X) (w : h ≫ f = f') :
    (pullback.lift (pullback.fst f' g ≫ h) (pullback.snd f' g)
        (by simp [w, pullback.condition])).appTop ≫ (ΓpullbackIsoPushout f' g).hom =
      (ΓpullbackIsoPushout f g).hom ≫
        pushout.desc (h.appTop ≫ pushout.inl f'.appTop g.appTop) (pushout.inr f'.appTop g.appTop)
          (by rw [← Scheme.Hom.comp_appTop_assoc, w, pushout.condition]) := by
  rw [← cancel_epi (ΓpullbackIsoPushout f g).inv]
  apply pushout.hom_ext
  · rw [inl_ΓpullbackIsoPushout_inv_assoc, ← Scheme.Hom.comp_appTop_assoc, pullback.lift_fst,
      Scheme.Hom.comp_appTop_assoc, app_fst_ΓpullbackIsoPushout_hom, Iso.inv_hom_id_assoc,
      pushout.inl_desc]
  · simp [← Scheme.Hom.comp_appTop_assoc]

end

variable (S : Scheme.{u})

section General

variable (A : CommRingCat.{u})

def Over.Spec : Over (op A) ⥤ Over (Spec A) :=
  Over.post Scheme.Spec

def Over.Γ : (Over S)ᵒᵖ ⥤ Under Γ(S, ⊤) where
  obj X := Under.mk X.unop.hom.appTop
  map {X Y} f :=
    Under.homMk f.unop.left.appTop <| by
      dsimp
      rw [← Scheme.Hom.comp_appTop, Over.w]

end General

set_option backward.isDefEq.respectTransparency.types false in
/-- The category of affine morphisms with target `S`. -/
def Affine : Type _ := MorphismProperty.Over @IsAffineHom ⊤ S
deriving Category

variable {S} in
abbrev Affine.mk {X : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] : Affine S :=
  MorphismProperty.Over.mk ⊤ f inferInstance

instance (X : Affine S) : IsAffineHom X.hom := X.prop

namespace Affine

set_option backward.isDefEq.respectTransparency.types false in
@[simps! map_right obj_hom]
def Γ : (Affine S)ᵒᵖ ⥤ Under Γ(S, ⊤) :=
  (MorphismProperty.Over.forget @IsAffineHom ⊤ S).op ⋙ Over.Γ S

section

variable {S} {T : Scheme.{u}} (f : T ⟶ S)

set_option backward.isDefEq.respectTransparency.types false in
abbrev pullback : Affine S ⥤ Affine T :=
  MorphismProperty.Over.pullback _ _ f

set_option backward.isDefEq.respectTransparency.types false in
abbrev map [IsAffineHom f] : Affine T ⥤ Affine S :=
  MorphismProperty.Over.map ⊤ ‹IsAffineHom f›

set_option backward.isDefEq.respectTransparency.types false in
abbrev mapPullbackAdjunction [IsAffineHom f] : map f ⊣ pullback f :=
  MorphismProperty.Over.mapPullbackAdj _ _ f _ trivial

instance [IsAffineHom f] : (map f).IsLeftAdjoint :=
  ⟨pullback f, ⟨mapPullbackAdjunction f⟩⟩

instance [IsAffineHom f] : (pullback f).IsRightAdjoint :=
  ⟨map f, ⟨mapPullbackAdjunction f⟩⟩

end

section AffineBase

variable [IsAffine S]

instance (X : Affine S) : IsAffine ((Functor.fromPUnit S).obj X.right) := ‹IsAffine S›

instance (X : Affine S) : IsAffine X.left := isAffine_of_isAffineHom X.hom

instance (X : Affine S) : IsAffine ((𝟭 Scheme).obj X.left) := inferInstanceAs <| IsAffine X.left

def toAffine : Affine S ⥤ Over (AffineScheme.mk S inferInstance) where
  obj X := Over.mk (AffineScheme.ofHom X.hom)
  map {X Y} f := Over.homMk (AffineScheme.ofHom f.left) <| by
    apply ObjectProperty.hom_ext
    exact (CategoryTheory.Over.w f.1)

set_option backward.isDefEq.respectTransparency.types false in
noncomputable
def fromAffine : Over (AffineScheme.mk S inferInstance) ⥤ Affine S where
  obj X := Affine.mk X.hom.hom
  map {X Y} f := MorphismProperty.Over.homMk f.left.hom congr($((Over.w f)).hom)

/-- If `S` is affine, the category of affine morphisms with target `S` is equivalent
to the over category of `S` viewed as affine scheme. -/
def toAffineEquiv : Affine S ≌ Over (AffineScheme.mk S inferInstance) where
  functor := toAffine S
  inverse := fromAffine S
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : (toAffine S).IsEquivalence := (toAffineEquiv S).isEquivalence_functor
instance : (fromAffine S).IsEquivalence := (toAffineEquiv S).isEquivalence_inverse

def Over.AffineΓ : Over (AffineScheme.mk S inferInstance) ⥤ (Under Γ(S, ⊤))ᵒᵖ :=
  Over.post AffineScheme.Γ.rightOp ⋙ (Over.opEquivOpUnder _).functor

instance : (Over.AffineΓ S).IsEquivalence := inferInstanceAs <|
  (Over.post AffineScheme.Γ.rightOp ⋙ (Over.opEquivOpUnder _).functor).IsEquivalence

instance : (Γ S).IsEquivalence :=
  inferInstanceAs <| (toAffine S ⋙ Over.AffineΓ S).leftOp.IsEquivalence

section

variable {T : Scheme.{u}} (f : T ⟶ S) [IsAffine T]

variable {S}

@[simps! hom_right]
def pullbackIsoPushout (X : (Affine S)ᵒᵖ) :
    (Γ T).obj (op ((pullback f).obj X.unop)) ≅
      Under.mk (pushout.inr ((Γ S).obj X).hom f.appTop) :=
  Under.isoMk (ΓpullbackIsoPushout X.unop.hom f) <| app_snd_ΓpullbackIsoPushout_hom _ _

def pullbackΓIso : (pullback f).op ⋙ Γ T ≅ Γ S ⋙ Under.pushout f.appTop :=
  NatIso.ofComponents (pullbackIsoPushout f) fun {X Y} g ↦ by
    ext : 1
    exact ΓpullbackIsoPushout_hom_naturality f g.unop.hom.left (CategoryTheory.Over.w g.unop.hom)

end

variable {J : Type t} [Category J] [UnivLE.{t, u}]

instance [IsAffine S] : HasLimitsOfShape J (Affine S)ᵒᵖ :=
  Adjunction.hasLimitsOfShape_of_equivalence (Γ S)

instance hasColimitsOfShape_of_isAffine : HasColimitsOfShape J (Affine S) :=
  Limits.hasColimitsOfShape_of_hasLimitsOfShape_op

set_option backward.isDefEq.respectTransparency.types false in
instance : HasColimitsOfShape J (MorphismProperty.Over @IsAffineHom ⊤ S) :=
  hasColimitsOfShape_of_isAffine _

variable (T : Scheme.{u}) [IsAffine T] (f : T ⟶ S)

instance [Flat f] : PreservesFiniteLimits (Under.pushout f.appTop) := by
  apply CommRingCat.Under.preservesFiniteLimits_of_flat f.appTop
  apply HasRingHomProperty.appTop (P := @Flat)
  infer_instance

instance preservesColimitsOfShapePullback [PreservesLimitsOfShape Jᵒᵖ (Under.pushout f.appTop)] :
    PreservesColimitsOfShape J (pullback f) :=
  have : PreservesLimitsOfShape Jᵒᵖ ((pullback f).op ⋙ Γ T) :=
    preservesLimitsOfShape_of_natIso (pullbackΓIso f).symm
  have : PreservesLimitsOfShape Jᵒᵖ (pullback f).op :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Γ T)
  preservesColimitsOfShape_of_op _ (pullback f)

instance [Flat f] : PreservesFiniteColimits (pullback f) where
  preservesFiniteColimits _ := inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance [Flat f] :
    PreservesFiniteColimits (MorphismProperty.Over.pullback @IsAffineHom ⊤ f) :=
  inferInstanceAs <| PreservesFiniteColimits (pullback f)

end AffineBase

section

variable {J : Type t} [UnivLE.{t, u}] [SmallCategory J] [FinCategory J] (D : J ⥤ Affine S)

instance (i) : IsAffine (S.directedAffineCover.X i) :=
  i.2

set_option backward.isDefEq.respectTransparency.types false in
variable {S} in
def colimitGluingData : S.directedAffineCover.ColimitGluingData D where
  cocone _ := colimit.cocone _
  isColimit _ := colimit.isColimit _
  prop_trans := by infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : HasColimit D where
  exists_colimit := by
    haveI {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
        PreservesColimitsOfShape J (map (S.homOfLE hUV)) :=
      inferInstance
    haveI {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
        PreservesColimitsOfShape J (pullback (S.homOfLE hUV)) :=
      inferInstance
    use (colimitGluingData D).gluedCocone
    exact (colimitGluingData D).isColimitGluedCocone

end

instance : HasFiniteColimits (Affine S) where
  out J _ _ := { }

set_option backward.isDefEq.respectTransparency.types false in
instance {U : Scheme.{u}} (f : U ⟶ S) [IsOpenImmersion f] [IsAffine U] :
    PreservesFiniteColimits (pullback f) := by
  wlog h : ∃ (V : S.Opens) (h : U = V), IsAffineOpen V ∧ h ▸ f = V.ι
  · let V : S.Opens := f.opensRange
    have _ : IsAffineOpen V := isAffineOpen_opensRange f
    let e : U ≅ V := f.isoOpensRange
    have heq : f = e.hom ≫ V.ι := by simp [e, V]
    rw [heq]
    let iso := MorphismProperty.Over.pullbackComp (P := @IsAffineHom) (Q := ⊤) e.hom V.ι
    constructor
    intro J _ _
    let eq : Affine U ≌ Affine V := MorphismProperty.Over.pullbackIso _ _ e
    have heq : pullback e.hom = eq.inverse := rfl
    have _ : PreservesColimitsOfShape J (pullback e.hom) := by
      rw [heq]
      infer_instance
    have _ : IsAffine V := ‹_›
    have _ : PreservesFiniteColimits (pullback V.ι) :=
      this _ _ ⟨_, rfl, isAffineOpen_opensRange f, rfl⟩
    have _ : PreservesColimitsOfShape J (pullback V.ι ⋙ pullback e.hom) := inferInstance
    exact preservesColimitsOfShape_of_natIso (F := pullback V.ι ⋙ pullback e.hom) iso.symm
  obtain ⟨V, rfl, hV, rfl⟩ := h
  constructor
  intro J _ _
  constructor
  intro D
  haveI {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
      PreservesColimitsOfShape J (map (S.homOfLE hUV)) :=
    inferInstance
  haveI {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
      PreservesColimitsOfShape J (pullback (S.homOfLE hUV)) :=
    inferInstance
  have hc := (colimitGluingData D).isColimitGluedCocone
  apply CategoryTheory.Limits.preservesColimit_of_preserves_colimit_cocone hc
  let iso := (colimitGluingData D).mapCoconePullback D ⟨V, hV⟩
  exact ((colimitGluingData D).isColimit ⟨V, hV⟩).ofIsoColimit iso.symm

end Affine

end AlgebraicGeometry
