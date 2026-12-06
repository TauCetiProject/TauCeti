/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FiberTriviality
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Line-bundle classes on the projective line over a ring

Coefficient extension preserves the projective-line twisting sheaf. Its pullback
to the fibre therefore has the same degree as its twist index.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

local notation "ℒ[" R "](" n ")" =>
  (ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n)
    inferInstance : InvertibleSheaf (projectiveLine R))

/-- The line-bundle class of the degree `n` twisting sheaf on the projective line. -/
abbrev twistingSheafClass (R : Type u) [CommRing R] (n : ℤ) :
    LineBundleClass (projectiveLine R) :=
  LineBundleClass.mk ℒ[R](n)

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The line-bundle class of the twist is preserved by extension of scalars. -/
theorem pullback_twistingSheafClass_baseChangeProjection (n : ℤ) :
    LineBundleClass.pullback (baseChangeProjection R S) (twistingSheafClass R n) =
      twistingSheafClass S n := by
  simp only [twistingSheafClass, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨pullbackBaseChangeProjectionTwistingSheafIso R S n⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of R))]

private theorem flat_sectionsBase_of_isAffineOpen (L : InvertibleSheaf X) {W : X.Opens}
    (hW : IsAffineOpen W) [Flat (X ↘ Spec (.of R))] :
    Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op W)) := by
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : Module R Γ(L.obj, W) := sectionsBaseModule R L.obj W
  have : IsScalarTower R Γ(X, W) Γ(L.obj, W) := .of_compHom _ _ _
  have hproj := (L.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp
    (((InvertibleSheaf.toFiniteLocallyFree X).obj L).property) W hW).2
  have hflat : (((X.baseRingToStructurePresheaf R).app (op W)).hom).Flat := by
    rw [X.baseRingToStructurePresheaf_app_eq_appLE R, CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp
      ((X ↘ Spec (.of R)).flat_appLE (isAffineOpen_top _) hW le_top)
  have : Module.Flat R Γ(X, W) := hflat
  exact Module.Flat.trans R Γ(X, W) Γ(L.obj, W)

private theorem exists_trivialization_open_of_trivial_residueFiber
    (p : PrimeSpectrum R) (L : InvertibleSheaf (projectiveLine R))
    (hL : LineBundleClass.pullback (baseChangeProjection R p.asIdeal.ResidueField)
      (LineBundleClass.mk L) = 1) :
    ∃ U : (Spec (.of R)).Opens, p ∈ U ∧
      LineBundleClass.pullback ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U).ι
        (LineBundleClass.mk L) = 1 := by
  let K := p.asIdeal.ResidueField
  let X := projectiveLine R
  let f : X ⟶ Spec (.of R) := X ↘ Spec (.of R)
  let g := baseChangeProjection R K
  have H := isPullback_baseChangeProjection R K
  let M := (InvertibleSheaf.pullback g).obj L
  have hM : LineBundleClass.mk M = 1 := by
    simpa only [LineBundleClass.pullback_mk] using hL
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (hM.trans (LineBundleClass.mk_trivial (X := projectiveLine K)).symm)
  have := subsingleton_cohomology_one_trivial K
  have h₁ : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 1) :=
    (cohomologyAddEquivOfIso e 1).toEquiv.subsingleton
  have hΓ : IsField Γ(projectiveLine K, ⊤) :=
    (RingEquiv.ofBijective _ (bijective_baseRingToGlobalSections K)).symm.isField
      (Field.toIsField K)
  have h₀ := isAffineOpen_basicOpen_coord R 0
  have h₂ := isAffineOpen_basicOpen_coord R 1
  have h₀₂ := h₀.inf h₂
  have := flat_sectionsBase_of_isAffineOpen R L h₀₂
  have := finite_cohomology_one R L.obj
  obtain ⟨a, -, j, hj, s, hs⟩ :=
    L.exists_notMem_section_of_fiber_trivial p H h₀ h₂ h₀₂ (basicOpen_coord_sup_eq_top R) h₁ hΓ hL
  let b := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  let d : Limits.pullback f b ⟶ X := pullback.fst f b
  have hb : IsOpenImmersion b := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of R) a
  have : IsOpenImmersion d := MorphismProperty.pullback_fst _ _ hb
  let q : Spec (.of R) := p
  apply L.exists_trivialization_open_of_fiber_subset_nonvanishingLocus d s f f.isClosedMap q
  have hr : Set.range g = f ⁻¹' {q} := by
    rw [Scheme.Pullback.range_fst_of_isPullback H]
    exact congrArg (Set.preimage f) (PrimeSpectrum.residueField_comap p)
  rw [← hr]
  rintro _ ⟨y, rfl⟩
  exact ⟨j y, hs ⟨y, rfl⟩, by rw [← Scheme.Hom.comp_apply, hj]⟩

/-- A line-bundle class on the projective line over an arbitrary ring is, locally on the base,
the twist whose index is its degree on the residue fibre. -/
theorem exists_twistingSheaf_open (p : PrimeSpectrum R)
    (L : InvertibleSheaf (projectiveLine R)) :
    let g := baseChangeProjection R p.asIdeal.ResidueField
    let n := LineBundleClass.eulerDegree p.asIdeal.ResidueField
      (LineBundleClass.pullback g (LineBundleClass.mk L))
    ∃ U : (Spec (.of R)).Opens, p ∈ U ∧
      let j := ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U).ι
      LineBundleClass.pullback j (LineBundleClass.mk L) =
        LineBundleClass.pullback j (twistingSheafClass R n) := by
  let K := p.asIdeal.ResidueField
  let g := baseChangeProjection R K
  let L' := (InvertibleSheaf.pullback g).obj L
  let n := LineBundleClass.eulerDegree K (LineBundleClass.pullback g (LineBundleClass.mk L))
  -- Use the fibre degree in the local classification and the final twist comparison.
  change ∃ U : (Spec (.of R)).Opens, p ∈ U ∧
    let j := ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U).ι
    LineBundleClass.pullback j (LineBundleClass.mk L) =
      LineBundleClass.pullback j (twistingSheafClass R n)
  have he : LineBundleClass.mk L' = twistingSheafClass K n :=
    LineBundleClass.mk_eq_mk_iff.mpr ((nonempty_iso_twistingSheaf_iff K L' n).mpr
      (by simp only [n, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]; rfl))
  let N := InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual ℒ[R](n))
  have hN : LineBundleClass.pullback g (LineBundleClass.mk N) = 1 := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, pullback_twistingSheafClass_baseChangeProjection,
      LineBundleClass.pullback_mk, he, mul_inv_cancel]
  obtain ⟨U, hp, hU⟩ := exists_trivialization_open_of_trivial_residueFiber R p N hN
  refine ⟨U, hp, ?_⟩
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, mul_inv_eq_one] at hU
  exact hU

end

end TauCeti.AlgebraicGeometry.projectiveLine
