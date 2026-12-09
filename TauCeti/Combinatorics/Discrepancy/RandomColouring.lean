/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.Discrepancy.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding

/-!
# The random colouring bound for the discrepancy of a matrix

If a real matrix `A` has `m` rows, each of squared Euclidean norm at most `s`, then its
discrepancy is at most `√(2 s log (2m))`. For the incidence matrix of `m` sets on `n` points this
reads `√(2 n log (2m))`.

## Main results

* `Matrix.discrepancy_le_sqrt`: the random colouring bound
  `discrepancy A ≤ √(2 s log (2m))`.

## Implementation notes

The proof is the probabilistic method with the uniform distribution on the `2 ^ |V|` colourings
`x : V → ℤˣ`, written as a count. For a row `a` the summands `a j * x j` are independent, centred
and bounded by `|a j|`, so by Hoeffding's inequality in the counting form
`TauCeti.Probability.ncard_setOf_sum_sub_mean_ge_le_card_mul_exp`, fewer than
`2 ^ (|V| + 1) exp (-τ² / (2 s))` colourings put the row sum outside `[-τ, τ]`. The inequality is
strict because the row sum takes finitely many values, so the least value of `|∑ j, a j * x j|`
above `τ` is some `τ' > τ`. At `τ = √(2 s log (2m))` this is fewer than `2 ^ |V| / m` colourings
per row, so by the union bound some colouring keeps every row sum within `[-τ, τ]`.

## References

* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), §1.1.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963), 13–30.
-/

public section

open Finset Real

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hoeffding's inequality for the sign sum `∑ j, a j * x j` over the colourings `x : V → ℤˣ`, as
a count: at most `2 ^ |V| * exp (-(t ^ 2 / (2 * ∑ j, a j ^ 2)))` colourings make it at least
`t ≥ 0`. -/
private theorem card_filter_le_sum_mul_units_le (a : V → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (#{x : V → ℤˣ | t ≤ ∑ j, a j * ((x j : ℤ) : ℝ)} : ℝ) ≤
      2 ^ Fintype.card V * exp (-(t ^ 2 / (2 * ∑ j, a j ^ 2))) := by
  have h := TauCeti.Probability.ncard_setOf_sum_sub_mean_ge_le_card_mul_exp
    (Ω := fun _ : V ↦ ℤˣ) (fun j u ↦ a j * ((u : ℤ) : ℝ)) (a := fun j ↦ -|a j|)
    (b := fun j ↦ |a j|) (fun j u ↦ abs_le.1 (by rw [abs_mul, abs_unit_intCast, mul_one])) ht
  have hmean (j : V) : (∑ u : ℤˣ, a j * ((u : ℤ) : ℝ)) / Fintype.card ℤˣ = 0 := by
    simp [UnitsInt.univ]
  have hwidth : ∑ j, (|a j| - -|a j|) ^ 2 = 4 * ∑ j, a j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_neg_eq_add, ← two_mul, mul_pow, sq_abs]; ring
  simp only [hmean, sub_zero, hwidth] at h
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  refine h.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Fintype.card_units_int,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  ring

/-- Hoeffding's inequality for both tails, with strict inequality: if `∑ j, a j ^ 2 ≤ s` with
`s > 0` and `0 ≤ τ`, then fewer than `2 ^ (|V| + 1) * exp (-(τ ^ 2 / (2 * s)))` colourings
`x : V → ℤˣ` have `τ < |∑ j, a j * x j|`. -/
private theorem card_filter_lt_abs_sum_mul_units_lt (a : V → ℝ) {s τ : ℝ} (hτ : 0 ≤ τ)
    (hs : ∑ j, a j ^ 2 ≤ s) (hs0 : 0 < s) :
    (#{x : V → ℤˣ | τ < |∑ j, a j * ((x j : ℤ) : ℝ)|} : ℝ) <
      2 ^ (Fintype.card V + 1) * exp (-(τ ^ 2 / (2 * s))) := by
  rcases (univ.filter fun x : V → ℤˣ ↦ τ < |∑ j, a j * ((x j : ℤ) : ℝ)|).eq_empty_or_nonempty
    with hB | hB
  · rw [hB, Finset.card_empty, Nat.cast_zero]
    positivity
  -- The least value `τ'` of the absolute sign sum above `τ` is attained at some `x₀`.
  obtain ⟨x₀, hx₀B, hx₀⟩ :=
    Finset.exists_min_image _ (fun x : V → ℤˣ ↦ |∑ j, a j * ((x j : ℤ) : ℝ)|) hB
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = |∑ j, a j * ((x₀ j : ℤ) : ℝ)| := ⟨_, rfl⟩
  have hττ' : τ < τ' := hτ' ▸ (Finset.mem_filter.1 hx₀B).2
  -- The row is nonzero, since its sign sum at `x₀` is.
  have hS : 0 < ∑ j, a j ^ 2 := by
    refine (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)).lt_of_ne' fun h0 ↦ ?_
    have ha (j : V) : a j = 0 := by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).1 h0 j
        (Finset.mem_univ _)
    simp only [ha, zero_mul, Finset.sum_const_zero, abs_zero] at hτ'
    linarith
  -- Every counted colouring lies in one of the two one-sided tails at level `τ'`.
  have hsub : (univ.filter fun x : V → ℤˣ ↦ τ < |∑ j, a j * ((x j : ℤ) : ℝ)|) ⊆
      (univ.filter fun x : V → ℤˣ ↦ τ' ≤ ∑ j, a j * ((x j : ℤ) : ℝ)) ∪
        univ.filter fun x : V → ℤˣ ↦ τ' ≤ ∑ j, -a j * ((x j : ℤ) : ℝ) := by
    intro x hx
    have h := hτ' ▸ hx₀ x hx
    rcases abs_choice (∑ j, a j * ((x j : ℤ) : ℝ)) with h' | h' <;> rw [h'] at h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      simpa [neg_mul, Finset.sum_neg_distrib] using h
  have h1 := card_filter_le_sum_mul_units_le a (hτ.trans hττ'.le)
  have h2 := card_filter_le_sum_mul_units_le (fun j ↦ -a j) (hτ.trans hττ'.le)
  simp only [neg_sq] at h2
  have hexp : exp (-(τ' ^ 2 / (2 * ∑ j, a j ^ 2))) < exp (-(τ ^ 2 / (2 * s))) := by
    rw [exp_lt_exp, neg_lt_neg_iff]
    calc τ ^ 2 / (2 * s) < τ' ^ 2 / (2 * s) := by gcongr
      _ ≤ τ' ^ 2 / (2 * ∑ j, a j ^ 2) := by gcongr
  have hmul := mul_lt_mul_of_pos_left hexp (by positivity : (0 : ℝ) < 2 ^ (Fintype.card V + 1))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard' : (#(univ.filter fun x : V → ℤˣ ↦ τ < |∑ j, a j * ((x j : ℤ) : ℝ)|) : ℝ) ≤
      #(univ.filter fun x : V → ℤˣ ↦ τ' ≤ ∑ j, a j * ((x j : ℤ) : ℝ)) +
        #(univ.filter fun x : V → ℤˣ ↦ τ' ≤ ∑ j, -a j * ((x j : ℤ) : ℝ)) := by
    exact_mod_cast hcard
  rw [pow_succ] at hmul ⊢
  linarith

end TauCeti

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
    have h0 : ∀ j, A i j = 0 := fun j ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (A i j)).1
        ((hs i).antisymm (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))) j (Finset.mem_univ _)
      simpa using this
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
    refine (TauCeti.card_filter_lt_abs_sum_mul_units_lt (A i) (sqrt_nonneg _) (hs i)
      hpos).trans_eq ?_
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
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne'] at hsum
  exact (hcard'.trans_lt hsum).false

end Matrix
