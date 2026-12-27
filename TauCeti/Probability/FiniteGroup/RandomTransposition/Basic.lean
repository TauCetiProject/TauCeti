/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The random transposition shuffle

Choose two cards independently and uniformly, then exchange them. A repeated draw leaves
the deck unchanged. The step law `TauCeti.Probability.randomTransposition` assigns mass
`1/n` to the identity for a nonempty deck and `2/n²` to each transposition. On the empty
deck there is no pair to draw and the measure is zero.

The singleton formula gives conjugation invariance, which allows the use of the character
bound for convergence to the uniform law. The general mass formula counts the ordered
pairs whose swap belongs to a given measurable set.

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

@[simp]
theorem randomTransposition_zero {_ : MeasurableSpace (Perm (Fin 0))} :
    randomTransposition 0 = 0 := by
  rw [randomTransposition_def, ← Finset.coe_univ, uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.eq_zero_of_isEmpty (Measure.uniformOfFinset _),
    Measure.map_zero]

/-- The mass of a measurable set is the count of ordered draws producing it, divided by `n²`. -/
theorem randomTransposition_apply {s : Set (Perm (Fin n))} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) :
    randomTransposition n s =
      #{p : Fin n × Fin n | swap p.1 p.2 ∈ s} / (n : ℝ≥0∞) ^ 2 := by
  rw [randomTransposition_def, ← Finset.coe_univ, uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.map_apply Measurable.of_discrete hs,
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
  split_ifs with hσ hs
  · subst σ
    cases n with
    | zero => simp
    | succ m =>
      rw [randomTransposition_singleton_one, sq]
      simpa using (ENNReal.mul_div_mul_left 1 ((m + 1 : ℕ) : ℝ≥0∞)
        (by simp) (by simp)).symm
  · obtain ⟨i, j, hij, rfl⟩ := hs
    exact randomTransposition_singleton_swap hij
  · rw [ENNReal.zero_div]
    by_contra h
    obtain ⟨i, j, rfl⟩ := randomTransposition_singleton_ne_zero_iff.mp h
    exact hs ⟨i, j, mt swap_eq_one_iff.mpr hσ, rfl⟩

/-- Relabeling the cards preserves the mass of every permutation. -/
@[simp]
theorem randomTransposition_apply_singleton_conj (σ τ : Perm (Fin n)) :
    randomTransposition n {τ * σ * τ⁻¹} = randomTransposition n {σ} := by
  simp only [randomTransposition_apply_singleton, conj_eq_one_iff, Perm.isSwap_iff_cycleType,
    Perm.cycleType_conj]

end TauCeti.Probability
