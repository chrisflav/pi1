/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Connected.CardComponents
public import Pi1.FundamentalGroup.FiniteEtale
public import Pi1.FundamentalGroup.Rank

/-!
# The category of finite étale morphisms over a connected base is a Galois category

Let `S` be a scheme and denote by `FEt S` the category of finite étale schemes over `S`. Then
`FEt S` is a `PreGaloisCategory`.
-/

@[expose] public section

universe u w

noncomputable section

open CategoryTheory Limits

instance {C : Type*} [Category C] {G : Type*} [Group G] [Finite G] [HasFiniteColimits C] :
    HasColimitsOfShape (SingleObj G) C := by
  obtain ⟨G', hg, hf, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv G
  exact Limits.hasColimitsOfShape_of_equivalence e.toSingleObjEquiv.symm

instance {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {G : Type*} [Group G] [Finite G]
    [PreservesFiniteColimits F] :
    PreservesColimitsOfShape (SingleObj G) F := by
  obtain ⟨(G' : Type), hg, hf, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv G
  exact Limits.preservesColimitsOfShape_of_equiv e.toSingleObjEquiv.symm F

namespace AlgebraicGeometry

namespace FiniteEtale

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency.types false in
/-- The category of finite étale morphisms is a pre-galois category. -/
instance (X : Scheme.{u}) : PreGaloisCategory (FiniteEtale X) where
  hasQuotientsByFiniteGroups G := inferInstance
  monoInducesIsoOnDirectSummand {f g} i hi := by
    rw [FiniteEtale.mono_iff] at hi
    obtain ⟨ho, hc⟩ := hi
    let A : Set g.left := Set.range i.hom.left.base
    have hA : IsClosed A := i.hom.left.isClosedEmbedding.isClosed_range
    let U : g.left.Opens := ⟨Aᶜ, hA.isOpen_compl⟩
    have : IsClosedImmersion U.ι := by
      apply IsClosedImmersion.of_isPreimmersion
      simp only [Scheme.Opens.range_ι, TopologicalSpace.Opens.coe_mk, isClosed_compl_iff, U, A]
      apply IsOpenImmersion.isOpen_range
    let u : FiniteEtale X := ⟨Over.mk (U.ι ≫ g.hom), by simpa using ⟨⟩⟩
    refine ⟨u, MorphismProperty.Over.homMk U.ι, ⟨?_⟩⟩
    apply isColimitOfReflects (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _)
    apply (isColimitMapCoconeBinaryCofanEquiv _ _ _).invFun
    simp only [Functor.comp_obj, MorphismProperty.Comma.forget_obj, Over.forget_obj,
      Functor.comp_map, MorphismProperty.Comma.forget_map, Over.forget_map,
      MorphismProperty.Over.homMk_hom, Over.homMk_left]
    apply Nonempty.some
    apply nonempty_isColimit_binaryCofanMk_of_isCompl
    constructor
    · rw [disjoint_iff]
      ext : 1
      simp [U, A]
    · rw [codisjoint_iff]
      ext : 1
      simp [U, A]

lemma finite_of_isEtale_of_isAffineHom (X : Scheme.{u}) {Ω : Type u} [Field Ω]
    (f : X ⟶ Spec (.of Ω)) [Etale f] [IsAffineHom f] :
    Finite X := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have : Etale f := inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)] at this
  let e : Γ(Spec (CommRingCat.of Ω), ⊤) ≃+* Ω :=
    (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
  algebraize [(f.appTop.hom.comp e.symm.toRingHom)]
  have : Algebra.Etale Ω Γ(X, ⊤) := by
    show (f.appTop.hom.comp e.symm.toRingHom).Etale
    apply RingHom.Etale.respectsIso.2
    assumption
  rw [Algebra.Etale.iff_exists_algEquiv_prod Ω Γ(X, ⊤)] at this
  obtain ⟨I, hI, Ai, _, _, eq, h⟩ := this
  let eq2 : X ≅ ∐ fun i ↦ Spec (.of (Ai i)) :=
    X.isoSpec ≪≫ Scheme.Spec.mapIso eq.toRingEquiv.symm.toCommRingCatIso.op ≪≫
      (asIso (sigmaSpec (fun i ↦ .of (Ai i)))).symm
  let eq3 : X ≃ Σ i, Spec (.of <| Ai i) :=
    eq2.schemeIsoToHomeo.trans (sigmaMk _).symm
  apply Finite.of_equiv _ eq3.symm

instance {Ω : Type u} [Field Ω] (X : FiniteEtale (Spec (.of Ω))) : Fintype X.left :=
  have : Finite X.left := finite_of_isEtale_of_isAffineHom X.left X.hom
  Fintype.ofFinite X.left

@[simps]
def forgetScheme (Ω : Type u) [Field Ω] : FiniteEtale (Spec (.of Ω)) ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of X.left
  map {X Y} f := { hom := TypeCat.ofHom (⇑f.left : ↥X.left → ↥Y.left) }

variable (Ω : Type u) [Field Ω]

lemma _root_.AlgebraicGeometry.IsFiniteEtale.SpecMap_iff {R S : CommRingCat.{u}}
    {f : R ⟶ S} :
    IsFiniteEtale (Spec.map f) ↔ f.hom.FiniteEtale := by
  have := RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.FiniteEtale.respectsIso
  simp only [HasAffineProperty.iff_of_isAffine (P := @IsFiniteEtale), affineAnd, and_iff_right]
  exact MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty RingHom.FiniteEtale)
    (arrowIsoΓSpecOfIsAffine f).symm

instance {ι : Type u} [Finite ι] (R : Type u) [CommRing R] :
    IsFiniteEtale (Spec.map <| CommRingCat.ofHom <| algebraMap R (ι → R)) := by
  rw [IsFiniteEtale.SpecMap_iff]
  simp
  rw [RingHom.finiteEtale_algebraMap_iff]
  constructor

@[simps]
def inventScheme (Ω : Type u) [Field Ω] : FintypeCat.{u} ⥤ FiniteEtale (Spec (.of Ω)) where
  obj S :=
    mk (Spec.map <| CommRingCat.ofHom <| algebraMap Ω (S → Ω))
  map {S T} f :=
    MorphismProperty.Over.homMk
      (Spec.map <| CommRingCat.ofHom <| RingHom.pi (fun s ↦ Pi.evalRingHom _ (f s))) <| by
      dsimp
      rw [← Spec.map_comp]
      rfl
  map_id S := MorphismProperty.Over.Hom.ext (Spec.map_id _)
  map_comp {S T W} f g := MorphismProperty.Over.Hom.ext <|
    Spec.map_comp (CommRingCat.ofHom <| RingHom.pi fun s ↦ Pi.evalRingHom (fun _ ↦ Ω) (g s))
      (CommRingCat.ofHom <| RingHom.pi fun s ↦ Pi.evalRingHom (fun _ ↦ Ω) (f s))

instance (S : FintypeCat.{u}) :
    Fintype (Spec (CommRingCat.of (S.obj → Ω))).toPresheafedSpace :=
  let f : Spec (CommRingCat.of (S.obj → Ω)) ⟶ Spec (.of Ω) :=
    Spec.map (CommRingCat.ofHom <| algebraMap Ω _)
  have : Etale f := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    simp only [CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
    infer_instance
  have : Finite (Spec (CommRingCat.of (S.obj → Ω))).toPresheafedSpace :=
    finite_of_isEtale_of_isAffineHom _ f
  Fintype.ofFinite _

def specPiEquiv (ι : Type u) [Finite ι] (K : Type u) [Field K] :
    Spec (.of (ι → K)) ≃ ι :=
  ((asIso (sigmaSpec (fun _ : ι ↦ .of K))).schemeIsoToHomeo.toEquiv.symm.trans
      (sigmaMk (fun _ : ι ↦ Spec (.of K))).toEquiv.symm).trans
    (Equiv.sigmaUnique ι (fun _ : ι ↦ Spec (.of K)))

@[simp]
lemma specPiEquiv_symm_apply (ι : Type u) [Finite ι] (K : Type u) [Field K]
    (i : ι) : (specPiEquiv ι K).symm i =
      (Spec.map <| CommRingCat.ofHom <| Pi.evalRingHom _ i).base default := by
  simp [specPiEquiv, Iso.schemeIsoToHomeo, ← Scheme.Hom.comp_apply]

lemma specPiEquiv_symm_naturality {ι κ : Type u} [Finite ι] [Finite κ] (K : Type u) [Field K]
    (f : ι → κ) (i : ι) :
    (specPiEquiv κ K).symm (f i) =
      (Spec.map <| CommRingCat.ofHom <| RingHom.pi fun s ↦ Pi.evalRingHom (fun _ ↦ K) (f s)).base
        ((specPiEquiv ι K).symm i) := by
  rw [specPiEquiv_symm_apply, specPiEquiv_symm_apply, ← Scheme.Hom.comp_apply, ← Spec.map_comp]
  rfl

def inventForgetIso : inventScheme Ω ⋙ forgetScheme Ω ≅ 𝟭 FintypeCat :=
  Iso.symm <| NatIso.ofComponents
    (fun S ↦ FintypeCat.equivEquivIso (specPiEquiv S Ω).symm)
    (fun {S T} f ↦ by
      ext x
      exact specPiEquiv_symm_naturality Ω f x)

instance (X : Scheme.{u}) (R : CommRingCat.{u}) [X.Over (Spec R)] (U : X.Opens) :
    Algebra R Γ(X, U) :=
  ((((X ↘ Spec R)).appLE ⊤ U (by simp)).hom.comp
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.toRingHom).toAlgebra

instance (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))] (U : X.Opens) :
    Algebra R Γ(X, U) :=
  ((((X ↘ Spec (.of R))).appLE ⊤ U (by simp)).hom.comp
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom).toAlgebra

@[simp]
lemma _root_.CategoryTheory.Iso.commRingCatIsoToRingEquiv_symm_apply {R S : CommRingCat.{u}}
    (e : R ≅ S) (x : S) :
    e.commRingCatIsoToRingEquiv.symm x = e.symm.hom x := rfl

@[simp]
lemma _root_.CategoryTheory.Iso.commRingCatIsoToRingEquiv_symm_toRingHom {R S : CommRingCat.{u}}
    (e : R ≅ S) :
    e.commRingCatIsoToRingEquiv.symm = e.symm.hom.hom := rfl

lemma appLE_comp_algebraMap {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (U : Y.Opens) (V : X.Opens) (hUV : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V hUV).hom.comp (algebraMap R Γ(Y, U)) = algebraMap R Γ(X, V) := by
  ext r
  simp only [RingHom.algebraMap_toAlgebra, Iso.commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  have h : (Y ↘ Spec (.of R)).appLE ⊤ U (by simp) ≫ f.appLE U V hUV =
      (X ↘ Spec (.of R)).appLE ⊤ V (by simp) := by
    refine (Scheme.Hom.appLE_comp_appLE ..).trans ?_
    simp only [comp_over]
  exact congr(($h).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))

-- set_option pp.proofs true
set_option backward.isDefEq.respectTransparency.types false in
instance (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [Etale (X ↘ Spec (.of R))] [IsAffineHom (X ↘ Spec (.of R))] :
    Algebra.Etale R Γ(X, ⊤) := by
  rw [← RingHom.etale_algebraMap, RingHom.algebraMap_toAlgebra]
  apply RingHom.Etale.respectsIso.2
  simp [Scheme.Hom.appLE]
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of R))
  apply HasRingHomProperty.appTop @Etale
  infer_instance

instance (X : Scheme.{u}) (R : Type u) [Field R] [X.Over (Spec (.of R))]
    [Etale (X ↘ Spec (.of R))] [IsAffineHom (X ↘ Spec (.of R))] :
    Module.Finite R Γ(X, ⊤) :=
  Algebra.FormallyUnramified.finite_of_free R Γ(X, ⊤)

def _root_.AlgebraicGeometry.IsFiniteEtale.isoSpecPi (X : Scheme.{u}) [X.Over (Spec (.of Ω))]
    [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    X ≅ Spec (.of <| Π (m : MaximalSpectrum Γ(X, ⊤)), Γ(X, ⊤) ⧸ m.asIdeal) :=
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  have := Algebra.FormallyUnramified.finite_of_free Ω Γ(X, ⊤)
  have := Algebra.FormallyUnramified.isReduced_of_field Ω Γ(X, ⊤)
  have : IsArtinianRing Γ(X, ⊤) := isArtinian_of_tower Ω inferInstance
  X.isoSpec ≪≫ Scheme.Spec.mapIso ((IsArtinianRing.equivPi _).symm.toCommRingCatIso).op

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma appTop_left_comp_algebraMap {X Y : FiniteEtale (Spec <| .of Ω)} (f : X ⟶ Y) :
    f.left.appTop.hom.comp (algebraMap Ω Γ(Y.left, ⊤)) = algebraMap Ω Γ(X.left, ⊤) := by
  simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, appLE_comp_algebraMap]

@[simp]
lemma appTop_left_algebraMap {X Y : FiniteEtale (Spec <| .of Ω)} (f : X ⟶ Y) (x : Ω) :
    f.left.appTop.hom (algebraMap Ω Γ(Y.left, ⊤) x) = algebraMap Ω Γ(X.left, ⊤) x :=
  DFunLike.congr_fun (appTop_left_comp_algebraMap Ω f) x

instance {S : Scheme.{u}} (X : FiniteEtale S) : IsFiniteEtale (X.left ↘ S) :=
  X.prop

instance (X : FiniteEtale (Spec (.of Ω))) : IsArtinianRing Γ(X.left, ⊤) :=
  isArtinian_of_tower Ω inferInstance

instance (X : FiniteEtale (Spec (.of Ω))) : _root_.IsReduced Γ(X.left, ⊤) :=
  Algebra.FormallyUnramified.isReduced_of_field Ω Γ(X.left, ⊤)

lemma _root_.AlgebraicGeometry.IsFiniteEtale.algebraMap_quotient_bijective [IsSepClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))]
    (m : MaximalSpectrum Γ(X, ⊤)) :
    Function.Bijective (algebraMap Ω (Γ(X, ⊤) ⧸ m.asIdeal)) := by
  let R := Γ(X, ⊤)
  have : IsArtinianRing R := isArtinian_of_tower Ω inferInstance
  have : _root_.IsReduced R := Algebra.FormallyUnramified.isReduced_of_field Ω R
  have : Algebra.FormallyEtale Ω (Π (m : MaximalSpectrum R), (R ⧸ m.asIdeal)) :=
    Algebra.FormallyEtale.of_equiv ((IsArtinianRing.equivPi R).restrictScalars Ω)
  have : Algebra.FormallyEtale Ω (R ⧸ m.asIdeal) := by
    rw [Algebra.FormallyEtale.pi_iff] at this
    exact this m
  let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have : Algebra.IsSeparable Ω (R ⧸ m.asIdeal) := by
    rw [← Algebra.FormallyEtale.iff_isSeparable]
    infer_instance
  exact ⟨FaithfulSMul.algebraMap_injective _ _, IsSepClosed.algebraMap_surjective Ω (R ⧸ m.asIdeal)⟩

/-- If `X` is finite étale over a separably closed field `Ω`, its global sections are the
`Ω`-valued functions on `X`. -/
def _root_.AlgebraicGeometry.IsFiniteEtale.ΓEquivFun [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    Γ(X, ⊤) ≃+* (X → Ω) :=
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  have : IsArtinianRing Γ(X, ⊤) := isArtinian_of_tower Ω inferInstance
  have : _root_.IsReduced Γ(X, ⊤) := Algebra.FormallyUnramified.isReduced_of_field Ω Γ(X, ⊤)
  let e : X ≃ MaximalSpectrum Γ(X, ⊤) :=
    X.isoSpec.schemeIsoToHomeo.toEquiv.trans IsArtinianRing.primeSpectrumEquivMaximalSpectrum
  (IsArtinianRing.equivPi Γ(X, ⊤)).toRingEquiv.trans <|
    (RingEquiv.piCongrRight fun m ↦ (RingEquiv.ofBijective _
      (IsFiniteEtale.algebraMap_quotient_bijective Ω X m)).symm).trans
    (RingEquiv.piCongrLeft' (fun _ ↦ Ω) e.symm)

/-- `ΓEquivFun Ω X a x` is the residue class of `a` at `x`. -/
lemma _root_.AlgebraicGeometry.IsFiniteEtale.sub_ΓEquivFun_mem [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] [IsAffine X] (a : Γ(X, ⊤))
    (x : X) :
    a - algebraMap Ω Γ(X, ⊤) (IsFiniteEtale.ΓEquivFun Ω X a x) ∈
      (X.isoSpec.hom.base x).asIdeal := by
  have : IsArtinianRing Γ(X, ⊤) := isArtinian_of_tower Ω inferInstance
  rw [← Ideal.Quotient.eq]
  exact (RingEquiv.apply_symm_apply (RingEquiv.ofBijective _
    (IsFiniteEtale.algebraMap_quotient_bijective Ω X
      (IsArtinianRing.primeSpectrumEquivMaximalSpectrum (X.isoSpec.hom.base x)))) _).symm

lemma _root_.AlgebraicGeometry.IsFiniteEtale.ΓEquivFun_apply_eq [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] [IsAffine X] {a : Γ(X, ⊤)}
    {x : X} {c : Ω} (h : a - algebraMap Ω Γ(X, ⊤) c ∈ (X.isoSpec.hom.base x).asIdeal) :
    IsFiniteEtale.ΓEquivFun Ω X a x = c := by
  by_contra hne
  have := Ideal.sub_mem _ h (IsFiniteEtale.sub_ΓEquivFun_mem Ω X a x)
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact (X.isoSpec.hom.base x).isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _ this <|
    (sub_ne_zero.mpr hne).isUnit.map (algebraMap Ω Γ(X, ⊤))

lemma _root_.AlgebraicGeometry.IsFiniteEtale.ΓEquivFun_algebraMap [IsSepClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] (c : Ω) :
    IsFiniteEtale.ΓEquivFun Ω X (algebraMap Ω Γ(X, ⊤) c) = algebraMap Ω (X → Ω) c := by
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  ext x
  exact IsFiniteEtale.ΓEquivFun_apply_eq Ω X (by simp)

/-- A finite étale scheme over a separably closed field `Ω` is a finite disjoint union of
copies of `Spec Ω`. -/
def _root_.AlgebraicGeometry.IsFiniteEtale.isoSpecFun [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    X ≅ Spec (.of <| X → Ω) :=
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  X.isoSpec ≪≫ Scheme.Spec.mapIso (IsFiniteEtale.ΓEquivFun Ω X).symm.toCommRingCatIso.op

lemma _root_.AlgebraicGeometry.IsFiniteEtale.isoSpecFun_hom [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] [IsAffine X] :
    (IsFiniteEtale.isoSpecFun Ω X).hom = X.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (IsFiniteEtale.ΓEquivFun Ω X).symm.toRingHom) :=
  rfl

@[reassoc (attr := simp)]
lemma _root_.AlgebraicGeometry.IsFiniteEtale.isoSpecFun_hom_SpecMap [IsSepClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    (IsFiniteEtale.isoSpecFun Ω X).hom ≫
      Spec.map (CommRingCat.ofHom <| algebraMap Ω (X → Ω)) = X ↘ Spec (.of Ω) := by
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  have h : CommRingCat.ofHom (algebraMap Ω (X → Ω)) ≫
      CommRingCat.ofHom (IsFiniteEtale.ΓEquivFun Ω X).symm.toRingHom =
        (Scheme.ΓSpecIso (.of Ω)).inv ≫ (X ↘ Spec (.of Ω)).appTop := by
    ext c
    refine ((RingEquiv.symm_apply_eq _).mpr
      (IsFiniteEtale.ΓEquivFun_algebraMap Ω X c).symm).trans ?_
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [IsFiniteEtale.isoSpecFun_hom, Category.assoc, ← Spec.map_comp, h, Spec.map_comp,
    Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id]

--@[simp]
set_option backward.isDefEq.respectTransparency.types false in
lemma IsArtinianRing.equivPi_naturality_apply (R S : Type*) [CommRing R] [CommRing S]
    [IsArtinianRing R] [IsArtinianRing S] [_root_.IsReduced R] [_root_.IsReduced S]
    (f : R →+* S) (x : R) :
    IsArtinianRing.equivPi S (f x) =
      RingHom.pi
        (fun m ↦ RingHom.comp
          (by exact Ideal.quotientMap m.asIdeal f (by simp))
          (Pi.evalRingHom _ ⟨Ideal.comap f m.asIdeal, IsArtinianRing.isMaximal_of_isPrime _⟩))
        (IsArtinianRing.equivPi R x) := by
  ext m
  simp [IsArtinianRing.equivPi, IsArtinianRing.quotNilradicalEquivPi]

instance (priority := 900) [IsAffine X] (Y : FiniteEtale X) : IsAffine Y.left :=
  let f : Y.left ⟶ X := Y.hom
  isAffine_of_isAffineHom f

lemma isoSpecFun_hom_naturality [IsSepClosed Ω] {X Y : FiniteEtale (Spec (.of Ω))} (f : X ⟶ Y) :
    f.left ≫ (IsFiniteEtale.isoSpecFun Ω Y.left).hom =
      (IsFiniteEtale.isoSpecFun Ω X.left).hom ≫
        Spec.map (CommRingCat.ofHom <|
          RingHom.pi fun s ↦ Pi.evalRingHom (fun _ ↦ Ω) (f.left.base s)) := by
  rw [IsFiniteEtale.isoSpecFun_hom, IsFiniteEtale.isoSpecFun_hom, Category.assoc,
    ← Spec.map_comp, ← Scheme.isoSpec_hom_naturality_assoc, ← Spec.map_comp]
  congr 2
  ext a
  refine ((RingEquiv.symm_apply_eq (IsFiniteEtale.ΓEquivFun Ω X.left)).mpr
    (funext fun x ↦ ?_)).symm
  obtain ⟨a, rfl⟩ := (IsFiniteEtale.ΓEquivFun Ω Y.left).surjective a
  refine ((congr(IsFiniteEtale.ΓEquivFun Ω X.left (f.left.appTop.hom $(RingEquiv.symm_apply_apply
    (IsFiniteEtale.ΓEquivFun Ω Y.left) a)) x)).trans
      (IsFiniteEtale.ΓEquivFun_apply_eq Ω X.left ?_)).symm
  rw [← appTop_left_algebraMap Ω f, ← map_sub]
  have h := IsFiniteEtale.sub_ΓEquivFun_mem Ω Y.left a (f.left.base x)
  rw [← Scheme.Hom.comp_apply, ← Scheme.isoSpec_hom_naturality, Scheme.Hom.comp_apply] at h
  exact h

def forgetInventIso [IsSepClosed Ω] : 𝟭 (FiniteEtale _) ≅ forgetScheme Ω ⋙ inventScheme Ω :=
  NatIso.ofComponents (fun X ↦
    MorphismProperty.Over.isoMk (IsFiniteEtale.isoSpecFun Ω X.left)
      (IsFiniteEtale.isoSpecFun_hom_SpecMap Ω X.left)) fun f ↦
    MorphismProperty.Over.Hom.ext (isoSpecFun_hom_naturality Ω f)

def equivFintypeCat [IsSepClosed Ω] : FiniteEtale (Spec <| .of Ω) ≌ FintypeCat.{u} :=
  CategoryTheory.Equivalence.mk (forgetScheme Ω) (inventScheme Ω)
    (forgetInventIso Ω) (inventForgetIso Ω)

instance [IsSepClosed Ω] : (forgetScheme Ω).IsEquivalence :=
  (equivFintypeCat Ω).isEquivalence_functor

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

def fiber : FiniteEtale X ⥤ FintypeCat :=
  pullback ξ ⋙ forgetScheme Ω

variable {ξ} in
def fiberPt {A : FiniteEtale X} (x : (fiber ξ).obj A) : A.left :=
  (pullback.fst A.hom ξ).base x

set_option backward.isDefEq.respectTransparency.types false in
instance [IsSepClosed Ω] : PreservesFiniteLimits (pullback ξ) :=
  inferInstanceAs <| PreservesFiniteLimits (MorphismProperty.Over.pullback @IsFiniteEtale ⊤ ξ)

def _root_.AlgebraicGeometry.Scheme.connCompOpen {X : Scheme.{u}}
    [Finite (_root_.ConnectedComponents X)]
    (i : _root_.ConnectedComponents X) : X.Opens :=
  ⟨ConnectedComponents.mk ⁻¹' {i}, by
    rw [ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
    exact isOpen_discrete {i}⟩

-- TODO: find the correct assumptions
def _root_.AlgebraicGeometry.Scheme.connectedComponents (X : Scheme.{u})
      [Finite (_root_.ConnectedComponents X)] :
    X.OpenCover where
  I₀ := _root_.ConnectedComponents X
  X c := X.connCompOpen c
  f c := (X.connCompOpen c).ι
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨.mk x, ⟨x, rfl⟩, rfl⟩
    · infer_instance

instance {X : Scheme.{u}} [Finite (_root_.ConnectedComponents X)]
    (i : _root_.ConnectedComponents X) :
    ConnectedSpace (X.connectedComponents.X i) := by
  apply isConnected_iff_connectedSpace.mp
  simp only [Scheme.connCompOpen, TopologicalSpace.Opens.coe_mk]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

instance {X : Scheme.{u}} [Finite (_root_.ConnectedComponents X)]
    (i : _root_.ConnectedComponents X) :
    IsClosedImmersion (X.connectedComponents.f i) := by
  change IsClosedImmersion (X.connCompOpen i).ι
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact ConnectedComponents.isQuotientMap_coe.isClosed_preimage.mpr (isClosed_discrete _)

lemma _root_.AlgebraicGeometry.IsFiniteEtale.isIso_of_isIso_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [IsFiniteEtale f] [PreconnectedSpace Z] [Nonempty Y]
    [IsIso (pullback.snd f g)] : IsIso f := by
  rw [f.isIso_iff_finrank_eq]
  obtain ⟨y⟩ := ‹Nonempty Y›
  ext z
  rw [finrank_eq_const_of_preconnectedSpace f z (g.base y), ← Scheme.Hom.finrank_pullback_snd,
    Scheme.Hom.finrank_eq_one_of_isIso, Pi.one_apply, Pi.one_apply]

set_option backward.isDefEq.respectTransparency.types false in
instance {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsFiniteEtale g] :
    IsFiniteEtale (pullback.fst f g) :=
  MorphismProperty.pullback_fst _ _ ‹_›

set_option backward.isDefEq.respectTransparency.types false in
instance {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsFiniteEtale f] :
    IsFiniteEtale (pullback.snd f g) :=
  MorphismProperty.pullback_snd _ _ ‹_›

set_option backward.isDefEq.respectTransparency.types false in
instance {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsFiniteEtale f] [IsFiniteEtale g] :
    IsFiniteEtale (f ≫ g) :=
  MorphismProperty.comp_mem _ _ _ ‹_› ‹_›

instance _root_.AlgebraicGeometry.IsFiniteEtale.surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [PreconnectedSpace Y] [Nonempty X] [IsFiniteEtale f] :
    Surjective f := by
  rw [← Scheme.Hom.one_le_finrank_iff_surjective]
  obtain ⟨x⟩ := ‹Nonempty X›
  intro y
  rw [finrank_eq_const_of_preconnectedSpace _ _ (f.base x)]
  apply Scheme.Hom.one_le_finrank_map

lemma _root_.AlgebraicGeometry.IsFiniteEtale.isIso_of_isIso_snd' {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [IsFiniteEtale f]
    [Finite (_root_.ConnectedComponents Z)]
    [∀ i : _root_.ConnectedComponents Z, Nonempty ↑(Limits.pullback g
      (Z.connectedComponents.f i))]
    [IsIso (pullback.snd f g)] : IsIso f := by
  show MorphismProperty.isomorphisms _ _
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme.{u})
    Z.connectedComponents]
  intro (i : _root_.ConnectedComponents Z)
  change IsIso (pullback.snd f (Z.connectedComponents.f i))
  let g' := pullback.snd g (Z.connectedComponents.f i)
  have heq : pullback.snd (pullback.snd f (Z.connectedComponents.f i)) g' =
      (pullbackLeftPullbackSndIso f (Z.connectedComponents.f i) g').hom ≫
      (pullback.congrHom rfl pullback.condition.symm).hom ≫
      (pullbackAssoc f g g (Z.connectedComponents.f i)).inv ≫
      (pullback.map _ _ _ _ (pullback.snd _ _) (𝟙 _) (𝟙 _) rfl rfl) := by
    apply pullback.hom_ext <;> simp [g']
  have : IsIso (pullback.map (pullback.snd f g ≫ g) (Z.connectedComponents.f i) g
      (Z.connectedComponents.f i) (pullback.snd f g) (𝟙 _) (𝟙 _) (by simp) (by simp)) :=
    pullback.map_isIso ..
  have : IsIso (pullback.snd (pullback.snd f (Z.connectedComponents.f i)) g') := by
    rw [heq]
    infer_instance
  apply IsFiniteEtale.isIso_of_isIso_snd _ g'

lemma isIso_of_isIso_left {A B : FiniteEtale X} (f : A ⟶ B) [IsIso f.left] : IsIso f := by
  have : IsIso ((forget X ⋙ Over.forget X).map f) := ‹_›
  exact isIso_of_reflects_iso f (forget X ⋙ Over.forget X)

instance [ConnectedSpace X] (Y : FiniteEtale X) :
    Finite (_root_.ConnectedComponents Y.left) := by
  have : ConnectedSpace ↑↑((Functor.fromPUnit X).obj Y.right).toPresheafedSpace := by
    dsimp
    infer_instance
  exact Y.hom.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton Y.hom.isClosedMap
    Y.hom.continuous (fun y ↦ Scheme.Hom.finite_preimage_singleton _ y)

open MorphismProperty

lemma pullback_map_left_fst {Y : Scheme.{u}} (g : Y ⟶ X) {A B : FiniteEtale X} (f : A ⟶ B) :
    ((pullback g).map f).left ≫ pullback.fst B.hom g = pullback.fst A.hom g ≫ f.left :=
  pullback.lift_fst _ _ _

lemma pullback_map_left_snd {Y : Scheme.{u}} (g : Y ⟶ X) {A B : FiniteEtale X} (f : A ⟶ B) :
    ((pullback g).map f).left ≫ pullback.snd B.hom g = pullback.snd A.hom g :=
  pullback.lift_snd _ _ _

instance {Y : Scheme.{u}} [Nonempty Y] (g : Y ⟶ X) [ConnectedSpace X] :
    (pullback g).ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  have : IsIso f.left := by
    have w : f.left ≫ B.hom = A.hom := CategoryTheory.Over.w f.hom
    let m : Limits.pullback A.hom g ⟶ Limits.pullback B.hom g := ((pullback g).map f).left
    have hm : IsIso m :=
      inferInstanceAs <| IsIso ((forget Y ⋙ Over.forget Y).map ((pullback g).map f))
    have : (pullbackRightPullbackFstIso B.hom g f.left).inv ≫
        pullback.snd f.left (pullback.fst B.hom g) = (pullback.congrHom w rfl).hom ≫ m := by
      apply pullback.hom_ext
      · have h : m ≫ pullback.fst B.hom g = pullback.fst A.hom g ≫ f.left :=
          pullback_map_left_fst g f
        simp [h, ← pullback.condition]
      · have h : m ≫ pullback.snd B.hom g = pullback.snd A.hom g := pullback_map_left_snd g f
        simp [h]
    have : IsIso (pullback.snd f.left (pullback.fst B.hom g)) := by
      rw [← isomorphisms.iff, ← cancel_left_of_respectsIso (.isomorphisms _)
        (pullbackRightPullbackFstIso B.hom g f.left).inv, isomorphisms.iff, this]
      infer_instance
    have (i : _root_.ConnectedComponents B.left) :
        Nonempty ↑(Limits.pullback (pullback.fst B.hom g) (B.left.connectedComponents.f i)) := by
      let e := pullbackRightPullbackFstIso B.hom g (B.left.connectedComponents.f i)
      have : Nonempty ↑(Limits.pullback (B.left.connectedComponents.f i ≫ B.hom) g) := by
        obtain ⟨y⟩ := ‹Nonempty Y›
        have : IsFiniteEtale (B.left.connectedComponents.f i) := by
          have : IsOpenImmersion (B.left.connectedComponents.f i) :=
            B.left.connectedComponents.map_prop i
          rw [isFiniteEtale_iff]
          exact ⟨inferInstance, inferInstance⟩
        have : Nonempty (B.left.connectedComponents.X i) := inferInstance
        have : Surjective (B.left.connectedComponents.f i ≫ B.hom) := by
          exact IsFiniteEtale.surjective (Y := X) _
        obtain ⟨z, hz⟩ := (B.left.connectedComponents.f i ≫ B.hom).surjective (g.base y)
        obtain ⟨o, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hz
        use o
      exact ((pullbackSymmetry _ _).hom ≫ (pullbackRightPullbackFstIso B.hom g
        (B.left.connectedComponents.f i)).hom).homeomorph.nonempty
    apply IsFiniteEtale.isIso_of_isIso_snd' f.left (pullback.fst B.hom g)
  apply isIso_of_isIso_left

instance [ConnectedSpace X] [IsSepClosed Ω] : (fiber ξ).ReflectsIsomorphisms := by
  dsimp [fiber]
  infer_instance

instance [IsSepClosed Ω] : PreservesFiniteColimits (fiber ξ) := by
  dsimp [fiber]
  apply Limits.comp_preservesFiniteColimits

open PreGaloisCategory

/-- If `X` is a connected scheme and `ξ : Spec Ω ⟶ X` is a geometric point,
taking fibers over `ξ` is a fiber functor. -/
instance fiberFunctor [ConnectedSpace X] [IsSepClosed Ω] : FiberFunctor (fiber ξ) where
  preservesTerminalObjects := by dsimp [fiber]; infer_instance
  preservesPullbacks := by dsimp [fiber]; infer_instance
  preservesQuotientsByFiniteGroups _ _ := inferInstance

/-- If `X` is a connected scheme, the category of finite étale schemes over `X`
is a Galois category. -/
instance galoisCategory [ConnectedSpace X] : GaloisCategory (FiniteEtale X) where
  hasFiberFunctor := by
    have : Nonempty X := inferInstance
    let x : X := ‹Nonempty X›.some
    let k : Type u := X.residueField x
    let Ω : Type u := AlgebraicClosure k
    let ξ : Spec (.of Ω) ⟶ X :=
      Spec.map (CommRingCat.ofHom <| algebraMap k Ω) ≫ X.fromSpecResidueField x
    exact ⟨fiber ξ, inferInstance⟩

/-- The étale fundamental group of a connected scheme `X` at the geometric point `ξ` is
the automorphism group of the fiber functor at `ξ`. -/
notation:arg "π₁ᵉᵗ" "(" x ")" => Aut (fiber x)

example : IsTopologicalGroup π₁ᵉᵗ(ξ) := inferInstance
example : T2Space π₁ᵉᵗ(ξ) := inferInstance
example : TotallyDisconnectedSpace π₁ᵉᵗ(ξ) := inferInstance
example : CompactSpace π₁ᵉᵗ(ξ) := inferInstance

end AlgebraicGeometry.FiniteEtale
