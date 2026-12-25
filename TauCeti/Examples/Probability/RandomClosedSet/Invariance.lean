/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Probability.RandomClosedSet.BooleanModel.Invariance

/-!
# Worked examples: stationary and isotropic random closed sets

These examples test the definitions `TauCeti.RandomClosedSet.IsStationary`,
`TauCeti.RandomClosedSet.IsIsotropic` and `TauCeti.IsIsotropicGrainLaw`.

* The empty set and the whole space are stationary and isotropic.
* The uniformly shifted lattice `ℤ + U` in `ℝ` is stationary, although it is neither empty nor the
  whole space, so convexity is needed in
  `TauCeti.RandomClosedSet.IsStationary.ae_eq_empty_or_eq_univ_of_convex`.
* In a nontrivial σ-compact normed space, a random point is never stationary.
* In the trivial space every random closed set is stationary, in particular the whole space, which
  is nonempty and bounded; so nontriviality is needed in
  `TauCeti.RandomClosedSet.IsStationary.ae_eq_empty_or_not_isBounded`.
* Balls about the origin with random radii have an isotropic law.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti.RandomClosedSet

attribute [-instance] QuotientAddGroup.measurableSpace Quotient.instMeasurableSpace
attribute [local instance] TauCeti.compactsMeasurableSpace TauCeti.fellMeasurableSpace

namespace TauCeti.Examples.RandomClosedSetInvariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Deterministic invariant sets -/

/-- The empty set and the whole space are stationary. -/
example {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E] :
    IsStationary P (fun _ ↦ (⊥ : Closeds E)) ∧ IsStationary P (fun _ ↦ (⊤ : Closeds E)) :=
  ⟨isStationary_iff.2 fun _ ↦ rfl, isStationary_iff.2 fun _ ↦ rfl⟩

/-- The empty set and the whole space are isotropic. -/
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsIsotropic P (fun _ ↦ (⊥ : Closeds E)) ∧ IsIsotropic P (fun _ ↦ (⊤ : Closeds E)) :=
  ⟨isIsotropic_iff.2 fun _ ↦ rfl, isIsotropic_iff.2 fun _ ↦ rfl⟩

/-! ### The uniformly shifted lattice -/

/-- The shifted lattice `ℤ + θ` in `ℝ`, for `θ` in the circle `ℝ / ℤ`: the closed set of the
representatives of `θ`. -/
def shiftedLattice (θ : UnitAddCircle) : Closeds ℝ :=
  ({θ} : Closeds UnitAddCircle).preimage (AddCircle.continuous_mk' 1)

theorem mem_shiftedLattice_iff {θ : UnitAddCircle} {x : ℝ} :
    x ∈ shiftedLattice θ ↔ (x : UnitAddCircle) = θ :=
  Iff.rfl

theorem measurable_shiftedLattice : Measurable shiftedLattice := by
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  have : {θ : UnitAddCircle | Disjoint (shiftedLattice θ : Set ℝ) C} =
      ((fun x : ℝ ↦ (x : UnitAddCircle)) '' C)ᶜ := by
    ext θ
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and, disjoint_right,
      SetLike.mem_coe, mem_shiftedLattice_iff]
  rw [this]
  exact (hC.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet.compl

/-- The uniformly shifted lattice is stationary: its translate by `x` is the lattice shifted by
`θ + x`, and the uniform law on the circle is translation invariant. -/
theorem isStationary_shiftedLattice :
    IsStationary (volume : Measure UnitAddCircle) shiftedLattice := by
  refine isStationary_of_measurePreserving measurable_shiftedLattice
    (fun x ↦ measurePreserving_add_right volume (x : UnitAddCircle)) fun x ↦ .of_forall fun θ ↦ ?_
  ext y
  simp only [Closeds.coe_preimage, SetLike.mem_coe, mem_preimage, mem_shiftedLattice_iff,
    AddCircle.coe_sub, sub_eq_iff_eq_add]

/-- The shifted lattice is never empty and never the whole line. -/
example (θ : UnitAddCircle) :
    (shiftedLattice θ : Set ℝ).Nonempty ∧ (shiftedLattice θ : Set ℝ) ≠ univ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨⟨x, mem_shiftedLattice_iff.2 rfl⟩, fun h ↦ ?_⟩
  have hx : x + 1 / 2 ∈ (shiftedLattice (x : UnitAddCircle) : Set ℝ) := by
    rw [h]
    exact mem_univ _
  rw [SetLike.mem_coe, mem_shiftedLattice_iff, AddCircle.coe_add, add_eq_left,
    AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  have hn' : ((2 * n : ℤ) : ℝ) = 1 := by
    push_cast
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  have : 2 * n = 1 := by exact_mod_cast hn'
  omega

/-! ### Random points -/

/-- In a nontrivial σ-compact normed space a random point is not stationary, since it is nonempty
and bounded. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SigmaCompactSpace E] [Nontrivial E]
    [IsProbabilityMeasure P] {ξ : Ω → E} (hξ : Measurable fun ω ↦ ({ξ ω} : Closeds E)) :
    ¬ IsStationary P fun ω ↦ ({ξ ω} : Closeds E) := by
  intro hs
  obtain ⟨ω, hω⟩ := (hs.ae_eq_empty_or_not_isBounded hξ).exists
  simp at hω

/-- In the trivial space the whole space is stationary, nonempty and bounded. -/
example : IsStationary P (fun _ ↦ (⊤ : Closeds (EuclideanSpace ℝ (Fin 0)))) ∧
    ((⊤ : Closeds (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))).Nonempty ∧
    Bornology.IsBounded ((⊤ : Closeds (EuclideanSpace ℝ (Fin 0))) :
      Set (EuclideanSpace ℝ (Fin 0))) :=
  ⟨isStationary_iff.2 fun _ ↦ rfl, ⟨0, mem_univ _⟩, (toFinite _).isBounded⟩

/-! ### Isotropic grain laws -/

/-- Balls about the origin with random radii have an isotropic law. -/
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Measure (NonemptyCompacts E)}
    (hQ : ∀ᵐ K : NonemptyCompacts E ∂Q, ∃ r : ℝ, (K : Set E) = Metric.closedBall 0 r) :
    IsIsotropicGrainLaw Q := by
  refine isIsotropicGrainLaw_of_ae_map_eq fun f ↦ hQ.mono fun K ⟨r, hr⟩ ↦ ?_
  refine NonemptyCompacts.ext ?_
  rw [NonemptyCompacts.coe_map, hr, f.image_closedBall, map_zero]

end TauCeti.Examples.RandomClosedSetInvariance
