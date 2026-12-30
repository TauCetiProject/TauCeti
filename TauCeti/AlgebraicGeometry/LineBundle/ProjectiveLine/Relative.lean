/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Triviality
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Local classification of line bundles on the projective line over a ring

Every line bundle is, locally on the base near a prime, the twist whose index is its
degree on the residue fibre. This gives local surjectivity of the degree coproduct map
to the relative Picard sheaf. For a finite family of line bundles one can choose a common
basic open neighbourhood of the prime.

The simultaneous classification on a basic open is adapted from Richard Eager's unpublished
Lean formalization of Grassmannians.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (R : Type u) [CommRing R]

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
  have hFree : Scheme.Modules.isFiniteLocallyFree X L.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hFree h₀₂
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
theorem exists_mem_pullback_mk_eq_pullback_twistingSheafClass (p : PrimeSpectrum R)
    (L : InvertibleSheaf (projectiveLine R)) :
    let g := baseChangeProjection R p.asIdeal.ResidueField
    let n := LineBundleClass.eulerDegree p.asIdeal.ResidueField
      (LineBundleClass.pullback g (LineBundleClass.mk L))
    ∃ U : (Spec (.of R)).Opens, p ∈ U ∧
      let j := ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U).ι
      LineBundleClass.pullback j (LineBundleClass.mk L) =
        LineBundleClass.pullback j (twistingSheafClass R n) := by
  intro g n
  let K := p.asIdeal.ResidueField
  let L' := (InvertibleSheaf.pullback g).obj L
  have he : LineBundleClass.mk L' = twistingSheafClass K n := by
    rw [twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff,
      nonempty_iso_twistingSheaf_iff]
    rw [← LineBundleClass.eulerDegree_mk]
    exact congrArg (LineBundleClass.eulerDegree K) (LineBundleClass.pullback_mk g L).symm
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective (twistingSheafClass R n)
  let N := InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)
  have pullback_mk_N {Y : Scheme.{u}} (a : Y ⟶ projectiveLine R) :
      LineBundleClass.pullback a (LineBundleClass.mk N) =
        LineBundleClass.pullback a (LineBundleClass.mk L) *
          (LineBundleClass.pullback a (twistingSheafClass R n))⁻¹ := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, hM,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
  have hN : LineBundleClass.pullback g (LineBundleClass.mk N) = 1 := by
    rw [pullback_mk_N, pullback_twistingSheafClass_baseChangeProjection,
      LineBundleClass.pullback_mk, he, mul_inv_cancel]
  obtain ⟨U, hp, hU⟩ := exists_trivialization_open_of_trivial_residueFiber R p N hN
  refine ⟨U, hp, ?_⟩
  rw [pullback_mk_N, mul_inv_eq_one] at hU
  exact hU

/-- Let finitely many line bundles on the projective line over a ring `R` have degrees
`d j` on the fibre over a prime `P`. There is a basic open neighbourhood `D(a)` of `P`
on which all these bundles become the corresponding twists `𝒪(d j)`. -/
theorem exists_notMem_forall_nonempty_iso_twistingSheaf {κ : Type*} [Finite κ]
    (L : κ → InvertibleSheaf (projectiveLine R)) {d : κ → ℤ} (P : PrimeSpectrum R)
    (hL : ∀ j, ((LineBundleClass.mk (L j)).pullback (baseChangeProjection R
      P.asIdeal.ResidueField)).eulerDegree P.asIdeal.ResidueField = d j) :
    ∃ a ∉ P.asIdeal, ∀ j, Nonempty
      ((Scheme.Modules.pullback (baseChangeProjection R (Localization.Away a))).obj (L j).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule
          (Localization.Away a) (Fin 2 → Localization.Away a)) (d j)) := by
  choose U hPU hU using fun j ↦ exists_mem_pullback_mk_eq_pullback_twistingSheafClass R P (L j)
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, haP, haU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (Set.mem_iInter.2 hPU)
      (isOpen_iInter_of_finite fun j ↦ (U j).isOpen)
  refine ⟨a, haP, fun j ↦ ?_⟩
  replace hU := hU j
  rw [hL j] at hU
  let S := Localization.Away a
  let g := baseChangeProjection R S
  have hg : Set.range g ⊆ Set.range ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U j).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Pullback.range_fst_of_isPullback
      (isPullback_baseChangeProjection R S)]
    apply Set.preimage_mono
    intro q hq
    refine Set.mem_iInter.1 (haU ?_) j
    exact (PrimeSpectrum.localization_away_comap_range S a).le hq
  have key := congrArg (LineBundleClass.pullback (IsOpenImmersion.lift _ g hg)) hU
  simp only [LineBundleClass.pullback_comp, IsOpenImmersion.lift_fac] at key
  rw [pullback_twistingSheafClass_baseChangeProjection] at key
  rw [LineBundleClass.pullback_mk, twistingSheafClass_eq_mk,
    LineBundleClass.mk_eq_mk_iff] at key
  simpa only [InvertibleSheaf.pullback_obj_obj] using key

end

end TauCeti.AlgebraicGeometry.projectiveLine
