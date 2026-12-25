/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The random transposition shuffle

Choose two cards independently and uniformly, then exchange them. A repeated draw leaves
the deck unchanged. The step law `TauCeti.Probability.randomTransposition` assigns mass
`1/n` to the identity for a nonempty deck and `2/n²` to each transposition. On the empty
deck there is no pair to draw and the measure is zero.

The singleton formula gives conjugation invariance, which allows the use of the character
bound for convergence to the uniform law. The integral formula computes expectations by
averaging over ordered pairs of cards.

## References

* L. Saloff-Coste, *Random walks on finite groups*, 2004, (4.1), p. 283.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017,
  (8.3), p. 102.
-/

public section

noncomputable section

open MeasureTheory Finset Equiv
open scoped ENNReal

namespace TauCeti.Probability

variable (n : ℕ) [MeasurableSpace (Perm (Fin n))]

/-- The law of the swap of two independent uniform labels in a deck of `n` cards. -/
def randomTransposition : Measure (Perm (Fin n)) :=
  (Measure.uniformOfFinset (univ : Finset (Fin n × Fin n))).map fun p ↦ swap p.1 p.2

theorem randomTransposition_def :
    randomTransposition n =
      (Measure.uniformOfFinset (univ : Finset (Fin n × Fin n))).map fun p ↦ swap p.1 p.2 :=
  (rfl)

@[simp]
theorem randomTransposition_zero {_ : MeasurableSpace (Perm (Fin 0))} :
    randomTransposition 0 = 0 := by
  rw [randomTransposition_def, Measure.eq_zero_of_isEmpty (Measure.uniformOfFinset _),
    Measure.map_zero]

instance isProbabilityMeasure_randomTransposition [NeZero n] :
    IsProbabilityMeasure (randomTransposition n) := by
  rw [randomTransposition_def]
  infer_instance

instance isFiniteMeasure_randomTransposition : IsFiniteMeasure (randomTransposition n) := by
  cases n with
  | zero => rw [randomTransposition_zero]; infer_instance
  | succ => infer_instance

/-- The mass of a measurable set is the count of ordered draws producing it, divided by `n²`. -/
theorem randomTransposition_apply {s : Set (Perm (Fin n))} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) :
    randomTransposition n s =
      #{p : Fin n × Fin n | swap p.1 p.2 ∈ s} / (n : ℝ≥0∞) ^ 2 := by
  rw [randomTransposition_def, Measure.map_apply Measurable.of_discrete hs,
    Measure.uniformOfFinset_apply]
  simp [Fintype.card_prod, sq]

variable [MeasurableSingletonClass (Perm (Fin n))]

/-- The singleton masses, with the diagonal contribution written as `n/n²` so it also
gives zero for the empty deck. -/
theorem randomTransposition_apply_singleton (σ : Perm (Fin n)) :
    open scoped Classical in
    randomTransposition n {σ} =
      (if σ = 1 then (n : ℝ≥0∞) else if σ.IsSwap then 2 else 0) / (n : ℝ≥0∞) ^ 2 := by
  classical
  rw [randomTransposition_apply n (measurableSet_singleton σ)]
  simp only [Set.mem_singleton_iff]
  by_cases hσ : σ = 1
  · subst σ
    have hd : (univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = 1) =
        (univ : Finset (Fin n)).diag := by
      ext p
      simp
    rw [hd]; simp
  rw [ite_eq_right hσ]
  split_ifs with hs
  · obtain ⟨i, j, hij, rfl⟩ := hs
    have hp : (univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = swap i j) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have hi : swap a b i ≠ i := by rw [h, swap_apply_left]; exact hij.symm
        rcases (swap_apply_ne_self_iff.mp hi).2 with rfl | rfl
        · exact Or.inl ⟨rfl, swap_injective_of_left _ h⟩
        · rw [swap_comm] at h
          exact Or.inr ⟨swap_injective_of_left _ h, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact swap_comm _ _
    rw [hp]; simp [hij]
  · have he : (univ.filter fun p : Fin n × Fin n ↦ swap p.1 p.2 = σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun p _ h ↦ ?_
      exact hs ⟨p.1, p.2, fun he ↦ hσ (h.symm.trans (swap_eq_one_iff.mpr he)), h.symm⟩
    rw [he]; simp

/-- The shuffle holds with probability `1/n`. -/
@[simp]
theorem randomTransposition_apply_one [NeZero n] :
    randomTransposition n {1} = (n : ℝ≥0∞)⁻¹ := by
  rw [randomTransposition_apply_singleton, ite_eq_left rfl, sq]
  simpa using ENNReal.mul_div_mul_left 1 (n : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- Each transposition occurs in the two orders of the two distinct draws. -/
@[simp]
theorem randomTransposition_apply_swap {i j : Fin n} (hij : i ≠ j) :
    randomTransposition n {swap i j} = 2 / (n : ℝ≥0∞) ^ 2 := by
  rw [randomTransposition_apply_singleton, ite_eq_right (mt swap_eq_one_iff.mp hij),
    ite_eq_left (show (swap i j).IsSwap from ⟨i, j, hij, rfl⟩)]

/-- Relabeling the cards preserves the mass of every permutation. -/
@[simp]
theorem randomTransposition_apply_singleton_conj (σ τ : Perm (Fin n)) :
    randomTransposition n {τ * σ * τ⁻¹} = randomTransposition n {σ} := by
  simp only [randomTransposition_apply_singleton, conj_eq_one_iff, Perm.isSwap_iff_cycleType,
    Perm.cycleType_conj]

/-- Expectations under the shuffle are averages over ordered pairs, including the diagonal. -/
theorem integral_randomTransposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Perm (Fin n) → E) :
    ∫ σ, f σ ∂randomTransposition n =
      ((n : ℝ) ^ 2)⁻¹ • ∑ p : Fin n × Fin n, f (swap p.1 p.2) := by
  rw [randomTransposition_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_map_uniformOn_finset]
  simp [Fintype.card_prod, sq]

end TauCeti.Probability
