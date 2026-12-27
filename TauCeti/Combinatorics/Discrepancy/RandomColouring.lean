/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.Discrepancy.SetSystem
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding

/-!
# The random colouring bound for the discrepancy of a matrix

If a real matrix `A` has `m` rows, each of squared Euclidean norm at most `s`, then its
discrepancy is at most `√(2 s log (2m))`. A row of the incidence matrix of a family of sets has
squared norm the size of the set, so `m` sets of size at most `s` have discrepancy at most
`√(2 s log (2m))`, and `m` sets on `n` points have discrepancy at most `√(2 n log (2m))`.

## Main results

* `Matrix.discrepancy_le_sqrt`: the random colouring bound
  `discrepancy A ≤ √(2 s log (2m))`.
* `TauCeti.setSystemDisc_le_sqrt`: the same bound for `m` finite sets of size at most `s`, on any
  type of points.
* `TauCeti.setSystemDisc_le_sqrt_card`: the bound `√(2 n log (2m))` for `m` sets on `n` points.

## Implementation notes

The proof is the probabilistic method with the uniform distribution on the `2 ^ |V|` colourings
`x : V → ℤˣ`, written as a count. For a row `a` the summands `a j * x j` are independent, centred
and bounded by `|a j|`, so by Hoeffding's inequality in the counting form
`TauCeti.Probability.ncard_setOf_sum_sub_mean_ge_le_card_mul_exp`, fewer than
`2 ^ (|V| + 1) exp (-τ² / (2 s))` colourings put the row sum outside `[-τ, τ]`
(`TauCeti.Probability.card_filter_lt_abs_sum_mul_units_lt`). The inequality is strict because the
row sum takes finitely many values, so the least value of `|∑ j, a j * x j|` above `τ` is some
`τ' > τ`. At `τ = √(2 s log (2m))` this is fewer than `2 ^ |V| / m` colourings
per row, so by the union bound some colouring keeps every row sum within `[-τ, τ]`.

## References

* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), §1.1.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963), 13–30.
-/

public section

open Finset Real

namespace Matrix

variable {ι V : Type*} [Fintype ι] [Fintype V]

/-- **The random colouring bound.** If every row of a real matrix `A` with `m` rows has squared
Euclidean norm at most `s`, then the discrepancy of `A` is at most `√(2 s log (2m))`. -/
theorem discrepancy_le_sqrt (A : Matrix ι V ℝ) (s : ℝ) (hs : ∀ i, ∑ j, A i j ^ 2 ≤ s) :
    A.discrepancy ≤ √(2 * s * log (2 * Fintype.card ι)) := by
  classical
  set τ := √(2 * s * log (2 * Fintype.card ι)) with hτ
  rw [A.discrepancy_le_iff (sqrt_nonneg _)]
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨fun _ ↦ 1, isEmptyElim⟩
  | inr hι =>
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A hι.some j)).trans (hs hι.some)
  rcases hs0.eq_or_lt with rfl | hpos
  · -- With `s = 0` every entry vanishes, so every row sum is `0`.
    refine ⟨fun _ ↦ 1, fun i ↦ ?_⟩
    have h0 (j : V) : A i j = 0 := (Finset.sum_sq_eq_zero_iff _ _).1
      ((hs i).antisymm (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))) j (Finset.mem_univ _)
    simp [h0]
  -- With `s > 0`, fewer than `2 ^ |V| / m` colourings are bad for each row: count them.
  by_contra hbad
  push Not at hbad
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ log (2 * Fintype.card ι) := log_nonneg (by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith)
  have htail : exp (-(τ ^ 2 / (2 * s))) = (2 * (Fintype.card ι : ℝ))⁻¹ := by
    rw [hτ, sq_sqrt (by positivity), show 2 * s * log (2 * Fintype.card ι) / (2 * s) =
      log (2 * Fintype.card ι) by field_simp, exp_neg, exp_log (by positivity)]
  have hrow (i : ι) : (#{x : V → ℤˣ | τ < |∑ j, A i j * ((x j : ℤ) : ℝ)|} : ℝ) <
      2 ^ Fintype.card V / Fintype.card ι := by
    refine (TauCeti.Probability.card_filter_lt_abs_sum_mul_units_lt (A i) (sqrt_nonneg _)
      (hs i)).trans_eq ?_
    rw [htail, pow_succ]
    field_simp
  -- Every colouring is bad for some row, so the bad sets cover all `2 ^ |V|` colourings.
  have hcover : (Finset.univ : Finset (V → ℤˣ)) ⊆
      Finset.univ.biUnion fun i ↦ {x : V → ℤˣ | τ < |∑ j, A i j * ((x j : ℤ) : ℝ)|} := by
    intro x _
    obtain ⟨i, hi⟩ := hbad x
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard' : ((2 : ℝ) ^ Fintype.card V) ≤
      ∑ i, (#{x : V → ℤˣ | τ < |∑ j, A i j * ((x j : ℤ) : ℝ)|} : ℝ) := by
    have : (Finset.univ : Finset (V → ℤˣ)).card = 2 ^ Fintype.card V := by
      simp [Fintype.card_units_int]
    exact_mod_cast this ▸ hcard
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hrow i
  have hmass : ∑ _i : ι, (2 : ℝ) ^ Fintype.card V / Fintype.card ι = 2 ^ Fintype.card V := by
    simp [mul_div_cancel₀ _ hm.ne']
  rw [hmass] at hsum
  exact (hcard'.trans_lt hsum).false

end Matrix

namespace TauCeti

variable {ι V : Type*} [Fintype ι]

/-- **The random colouring bound for sets of bounded size.** A family of `m` finite sets, each with
at most `s` points, has discrepancy at most `√(2 s log (2m))`. -/
theorem setSystemDisc_le_sqrt (S : ι → Finset V) (s : ℝ) (hs : ∀ i, (#(S i) : ℝ) ≤ s) :
    setSystemDisc S ≤ √(2 * s * log (2 * Fintype.card ι)) := by
  classical
  -- Only the finitely many points of the sets matter.
  have hS : (fun i ↦ S i ∩ univ.biUnion S) = S :=
    funext fun i ↦ inter_eq_left.2 (subset_biUnion_of_mem S (mem_univ i))
  rw [← hS, ← setSystemDisc_subtype, setSystemDisc_eq_discrepancy]
  refine Matrix.discrepancy_le_sqrt _ s fun i ↦ le_trans ?_ (hs i)
  -- The squared norm of a row of an incidence matrix is the size of its set.
  have hrow {W : Type _} [Fintype W] [DecidableEq W] (T : ι → Finset W) :
      ∑ v, incidenceMatrix T i v ^ 2 = #(T i) := by
    simp [incidenceMatrix_apply]
  rw [hrow, card_subtype]
  exact_mod_cast card_filter_le _ _

/-- **The random colouring bound for families of sets.** A family of `m` sets on `n` points has
discrepancy at most `√(2 n log (2m))`. -/
theorem setSystemDisc_le_sqrt_card [Fintype V] (S : ι → Finset V) :
    setSystemDisc S ≤ √(2 * Fintype.card V * log (2 * Fintype.card ι)) :=
  setSystemDisc_le_sqrt S _ fun i ↦ Nat.cast_le.2 (card_le_univ (S i))

end TauCeti
