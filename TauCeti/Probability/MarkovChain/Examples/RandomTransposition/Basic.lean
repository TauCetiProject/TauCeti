/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The laws of a random transposition and of a random adjacent transposition

Two shuffles of `n` cards are random walks on the permutations of `Fin n`. The random transposition
shuffle exchanges the cards at two positions chosen independently and uniformly, which leaves the
deck unchanged when the positions coincide. The lazy random adjacent transposition shuffle does
nothing with probability `1/2`, and otherwise exchanges the cards at positions `i` and `i + 1`, for
`i` uniform among the `n - 1` possible values.

This file defines the laws of the steps of the two walks and computes their point masses. The
comparison of the two walks is in
`TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Comparison`.

## Main definitions

* `TauCeti.Probability.randomTransposition`: the law of a random transposition.
* `TauCeti.Probability.adjacentTransposition`: the law of a lazy random adjacent transposition.

## Main statements

* `TauCeti.Probability.integral_randomTransposition`: the mean of a function of a random
  transposition is its average over all pairs of positions.
* `TauCeti.Probability.randomTransposition_singleton_one` and
  `TauCeti.Probability.randomTransposition_singleton_swap`: the point masses of the law of a random
  transposition.
* `TauCeti.Probability.adjacentTransposition_singleton_one` and
  `TauCeti.Probability.adjacentTransposition_singleton_transposition`: the point masses of the law
  of a lazy random adjacent transposition.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, 2017: Section 16.1 for the two shuffles.
-/

public section

open MeasureTheory ProbabilityTheory Equiv TauCeti.BraidGroup
open scoped ENNReal

namespace TauCeti.Probability

variable (n : ℕ) [MeasurableSpace (Perm (Fin n))]

/-- The law of the transposition of two positions chosen independently and uniformly; it is the
identity when the two positions coincide. -/
noncomputable def randomTransposition : Measure (Perm (Fin n)) :=
  (uniformOn (Set.univ : Set (Fin n × Fin n))).map fun p ↦ swap p.1 p.2

/-- The defining formula of the law of a random transposition. -/
theorem randomTransposition_def :
    randomTransposition n =
      (uniformOn (Set.univ : Set (Fin n × Fin n))).map fun p ↦ swap p.1 p.2 := (rfl)

instance : IsFiniteMeasure (randomTransposition n) := by
  rw [randomTransposition_def]
  infer_instance

instance [NeZero n] : IsProbabilityMeasure (randomTransposition n) := by
  rw [randomTransposition_def]
  infer_instance

/-- The law of a lazy random adjacent transposition: with probability `1/2` it is the identity, and
otherwise it is uniform among the `n - 1` adjacent transpositions. For `n ≤ 1` there is no adjacent
transposition, and this is half the point mass at the identity. -/
noncomputable def adjacentTransposition : Measure (Perm (Fin n)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
    (2⁻¹ : ℝ≥0∞) • (uniformOn (Set.univ : Set (Fin (n - 1)))).map transposition

/-- The defining formula of the law of a lazy random adjacent transposition. -/
theorem adjacentTransposition_def :
    adjacentTransposition n =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
        (2⁻¹ : ℝ≥0∞) • (uniformOn (Set.univ : Set (Fin (n - 1)))).map transposition := (rfl)

instance : IsFiniteMeasure (adjacentTransposition n) := by
  rw [adjacentTransposition_def]
  have := Measure.smul_finite (Measure.dirac (1 : Perm (Fin n))) (c := 2⁻¹) (by simp)
  have := Measure.smul_finite ((uniformOn (Set.univ : Set (Fin (n - 1)))).map transposition)
    (c := 2⁻¹) (by simp)
  infer_instance

instance [Nontrivial (Fin n)] : IsProbabilityMeasure (adjacentTransposition n) := by
  have h2 : 2 ≤ n := Fin.nontrivial_iff_two_le.mp ‹_›
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin (n - 1)))).map (transposition (n := n))) := inferInstance
  constructor
  rw [adjacentTransposition_def]
  simp [ENNReal.inv_two_add_inv_two]

variable {n} [MeasurableSingletonClass (Perm (Fin n))]

/-- The mean of a function of a random transposition is its average over all pairs of positions. -/
theorem integral_randomTransposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Perm (Fin n) → E) :
    ∫ σ, F σ ∂randomTransposition n = ((n : ℝ) ^ 2)⁻¹ • ∑ a, ∑ b, F (swap a b) := by
  rw [randomTransposition_def, ← Finset.coe_univ, Finset.integral_map_uniformOn_finset]
  simp [Fintype.sum_prod_type, sq]

private theorem randomTransposition_apply_singleton (σ : Perm (Fin n)) :
    randomTransposition n {σ} =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = σ).card / (n : ℝ≥0∞) ^ 2 := by
  have : (fun p : Fin n × Fin n ↦ swap p.1 p.2) ⁻¹' {σ} =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = σ : Finset (Fin n × Fin n)) := by
    ext p
    simp
  rw [randomTransposition_def, Measure.map_apply .of_discrete (measurableSet_singleton σ), this,
    uniformOn_univ, Measure.count_apply_finset]
  simp [sq]

/-- A random transposition of `n ≥ 1` cards is the identity with probability `1 / n`. -/
@[simp]
theorem randomTransposition_singleton_one [NeZero n] :
    randomTransposition n {1} = (n : ℝ≥0∞)⁻¹ := by
  have : (Finset.univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = 1) = Finset.univ.diag := by
    ext p
    simp [swap_eq_one_iff]
  rw [randomTransposition_apply_singleton, this, Finset.diag_card, Finset.card_univ,
    Fintype.card_fin, sq, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp [NeZero.ne n]) (by simp), mul_one]

/-- A random transposition of `n` cards is the transposition of two given distinct positions with
probability `2 / n²`. -/
theorem randomTransposition_singleton_swap {a b : Fin n} (h : a ≠ b) :
    randomTransposition n {swap a b} = 2 / (n : ℝ≥0∞) ^ 2 := by
  have : (Finset.univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = swap a b) =
      {(a, b), (b, a)} := by
    ext ⟨c, d⟩
    simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun hcd ↦ ?_, ?_⟩
    · have ha := congr($hcd a)
      have hb := congr($hcd b)
      simp only [swap_apply_def] at ha hb
      grind
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [rfl, swap_comm _ _]
  rw [randomTransposition_apply_singleton, this, Finset.card_pair (by simp [h])]
  norm_num

/-- The law of a random transposition charges the transpositions and, for `n ≥ 1`, the identity. -/
theorem randomTransposition_singleton_ne_zero_iff {σ : Perm (Fin n)} :
    randomTransposition n {σ} ≠ 0 ↔ ∃ a b, swap a b = σ := by
  rw [randomTransposition_def, Measure.map_apply .of_discrete (measurableSet_singleton σ), Ne,
    uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter, ← Ne, Set.ne_empty_iff_nonempty]
  simp [Set.Nonempty]

private theorem adjacentTransposition_apply_singleton (σ : Perm (Fin n)) :
    adjacentTransposition n {σ} = 2⁻¹ * ({σ} : Set (Perm (Fin n))).indicator 1 1 +
      2⁻¹ * uniformOn (Set.univ : Set (Fin (n - 1))) (transposition ⁻¹' {σ}) := by
  rw [adjacentTransposition_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply,
    Measure.map_apply .of_discrete (measurableSet_singleton σ), smul_eq_mul, smul_eq_mul]

/-- A lazy random adjacent transposition is the identity with probability `1/2`. -/
@[simp]
theorem adjacentTransposition_singleton_one : adjacentTransposition n {1} = 2⁻¹ := by
  have : transposition ⁻¹' {(1 : Perm (Fin n))} = ∅ := by
    ext i
    simp
  simp [adjacentTransposition_apply_singleton, this]

/-- Each of the `n - 1` adjacent transpositions has probability `1 / (2 (n - 1))`. -/
@[simp]
theorem adjacentTransposition_singleton_transposition (i : Fin (n - 1)) :
    adjacentTransposition n {transposition i} = (2 * ((n - 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  have : transposition (n := n) ⁻¹' {transposition i} = {i} := by
    ext j
    simp [transposition_injective.eq_iff]
  rw [adjacentTransposition_apply_singleton, this,
    Set.indicator_of_notMem (by simpa using (transposition_ne_one i).symm), mul_zero, zero_add,
    uniformOn_univ, ENNReal.mul_inv (by simp) (by simp)]
  simp

/-- The law of a lazy random adjacent transposition charges the identity and the adjacent
transpositions. -/
theorem adjacentTransposition_singleton_ne_zero_iff {σ : Perm (Fin n)} :
    adjacentTransposition n {σ} ≠ 0 ↔ σ = 1 ∨ ∃ i, transposition i = σ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hσ
    refine h ?_
    have : transposition ⁻¹' {σ} = ∅ := by
      ext i
      simp [hσ.2 i]
    simp [adjacentTransposition_apply_singleton, this, hσ.1.symm]
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · simp [ENNReal.mul_eq_top]

end TauCeti.Probability
