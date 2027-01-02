/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Powers of sums of extended nonnegative series

For `1 ≤ p`, the power `U ^ p` of a sum `U = ∑ᵢ uᵢ` of terms in `ℝ≥0∞` is bounded by sums in which
each term `uᵢ` is paired with the power `p - 1` of a part of the remaining mass. These are the
elementary inequalities behind moment bounds for sums of independent nonnegative variables: once
`uᵢ` is factored out, the remaining mass is independent of it, so the expectation of each paired
term splits into a product of lower moments. This is how the moments of the limit of a
supercritical branching additive martingale, and of the sum of the jump sizes of a single cell of a
growth-fragmentation, are controlled by induction on the exponent. For `0 < p ≤ 1` the power of a
sum is at most the sum of the powers.

* `ENNReal.rpow_tsum_le_ofReal_mul_tsum_rpow_tsum_Ici_mul`: for a family indexed by a linear
  order, `(∑ᵢ bᵢ) ^ p ≤ p ∑ⱼ (∑_{i ≥ j} bᵢ) ^ (p - 1) bⱼ`. Each term is weighted with the power of
  the reverse partial sum starting at it. This telescopes the reverse partial sums, and extends the
  finite inequality `ENNReal.min_sum_rpow_le`, applied to the reversed order, to series.
* `ENNReal.rpow_tsum_le_tsum_rpow`: for `0 < p ≤ 1`, `(∑ᵢ uᵢ) ^ p ≤ ∑ᵢ uᵢ ^ p`.
* `ENNReal.rpow_tsum_le_tsum_rpow_add_tsum_mul_rpow_tsum_compl` for `0 < p ≤ 2` and
  `ENNReal.rpow_tsum_le_tsum_rpow_add_mul_tsum_mul_add` for `2 ≤ p`: the power of the sum is the
  sum of the powers plus mixed terms `uᵢ Vᵢ ^ (p - 1)` (and, in the second, `uᵢ ^ (p - 1) Vᵢ`),
  where `Vᵢ = ∑_{j ≠ i} uⱼ`, up to a constant depending only on `p`. At `p = 2` both apply, and the
  first gives the sharper bound. The finite forms are
  `ENNReal.rpow_sum_le_sum_rpow_add_sum_mul_rpow_sum_erase` and
  `ENNReal.rpow_sum_le_sum_rpow_add_mul_sum_mul_add`.
* `ENNReal.tsum_rpow_lt_rpow_tsum`: for `1 < p`, `∑ᵢ uᵢ ^ p < (∑ᵢ uᵢ) ^ p` when the sum is finite
  and two terms are positive. This strict superadditivity shows that a fixed point of a smoothing
  transform with at least two positive weights cannot have a finite moment at the exponent where
  the expected sum of the powers of the weights is one.

No summability hypotheses are needed for the non-strict inequalities: sums and terms may be
infinite.

## References

* J. Bertoin, T. Budd, N. Curien and I. Kortchemski, *Martingales in self-similar
  growth-fragmentations and their connections with random planar maps*, Probab. Theory Related
  Fields 172 (2018), 663–724, Lemma 2.3, for the moment bounds of a growth-fragmentation in
  which inequalities of this kind are used.
-/

public section

open Finset
open scoped ENNReal

namespace ENNReal

variable {ι : Type*}

/-- **Telescoping the reverse partial sums of a series.** For a family `b` indexed by a linear
order and `1 ≤ r`, `(∑ᵢ bᵢ) ^ r ≤ r ∑ⱼ (∑_{i ≥ j} bᵢ) ^ (r - 1) bⱼ`. Writing the reverse partial
sum as `bⱼ + ∑_{i > j} bᵢ`, each term is weighted by the power of itself plus all later terms. -/
theorem rpow_tsum_le_ofReal_mul_tsum_rpow_tsum_Ici_mul [LinearOrder ι] (b : ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) :
    (∑' i, b i) ^ r ≤ ENNReal.ofReal r * ∑' j, (∑' i : Set.Ici j, b i) ^ (r - 1) * b j := by
  classical
  rw [_root_.tsum_eq_iSup_sum, iSup_rpow_of_pos (by linarith)]
  refine iSup_le fun s ↦ ?_
  -- The finite inequality for the forward partial sums of the reversed order.
  have h := min_sum_rpow_le (s.map OrderDual.toDual.toEmbedding) (b ∘ OrderDual.ofDual) ⊤ hr
  simp only [min_top_right, sum_map, filter_map, Function.comp_apply, Equiv.coe_toEmbedding,
    OrderDual.ofDual_toDual, OrderDual.toDual_le_toDual] at h
  refine h.trans ?_
  gcongr ENNReal.ofReal r * ?_
  refine (sum_le_sum fun j _ ↦ ?_).trans (_root_.sum_le_tsum s)
  have hj : ∑ i ∈ s with j ≤ i, b i ≤ ∑' i : Set.Ici j, b i :=
    (sum_subtype_eq_sum_filter (p := (· ∈ Set.Ici j)) b).symm.trans_le (_root_.sum_le_tsum _)
  gcongr

/-- **Splitting the power of a finite sum, `0 < p ≤ 2`.** Pairing each term with the rest,
`(∑ᵢ uᵢ) ^ p ≤ ∑ᵢ uᵢ ^ p + ∑ᵢ uᵢ (∑_{j ≠ i} uⱼ) ^ (p - 1)`. For `p ≤ 1` the mixed terms are not
needed, by subadditivity of `x ↦ x ^ p`. -/
theorem rpow_sum_le_sum_rpow_add_sum_mul_rpow_sum_erase [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ≥0∞) {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    (∑ i ∈ s, u i) ^ p ≤
      ∑ i ∈ s, u i ^ p + ∑ i ∈ s, u i * (∑ j ∈ s.erase i, u j) ^ (p - 1) := by
  rcases le_or_gt p 1 with hp₁ | hp₁
  · exact (rpow_sum_le_sum_rpow s u hp₀ hp₁).trans le_self_add
  rw [rpow_eq_mul_rpow_sub_one _ hp₁.le, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← add_sum_erase s u hi, rpow_eq_mul_rpow_sub_one (u i) hp₁.le, ← mul_add]
  gcongr
  exact rpow_add_le_add_rpow _ _ (by linarith) (by linarith)

/-- **Splitting the power of a finite sum, `2 ≤ p`.** Pairing each term with the rest
`Vᵢ = ∑_{j ≠ i} uⱼ`,
`(∑ᵢ uᵢ) ^ p ≤ ∑ᵢ uᵢ ^ p + (p - 1) 2 ^ (p - 2) ∑ᵢ uᵢ (Vᵢ ^ (p - 1) + uᵢ ^ (p - 2) Vᵢ)`. -/
theorem rpow_sum_le_sum_rpow_add_mul_sum_mul_add [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ≥0∞) {p : ℝ} (hp : 2 ≤ p) :
    (∑ i ∈ s, u i) ^ p ≤ ∑ i ∈ s, u i ^ p + ENNReal.ofReal (p - 1) * 2 ^ (p - 2) *
      ∑ i ∈ s, u i * ((∑ j ∈ s.erase i, u j) ^ (p - 1) + u i ^ (p - 2) * ∑ j ∈ s.erase i, u j) := by
  have hp₁ : 1 ≤ p - 1 := by linarith
  have hp₂ : p - 1 - 1 = p - 2 := by ring
  rw [rpow_eq_mul_rpow_sub_one _ (by linarith), sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← add_sum_erase s u hi]
  set a := u i
  set v := ∑ j ∈ s.erase i, u j
  -- The tangent-line bound at `a + v`, then the power mean bound for `(a + v) ^ (p - 2)`.
  have h₁ : (a + v) ^ (p - 1) ≤ a ^ (p - 1) + ENNReal.ofReal (p - 1) * (a + v) ^ (p - 2) * v := by
    refine (rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub hp₁ a (a + v)).trans ?_
    rw [hp₂]
    gcongr
    exact add_tsub_le_left
  have h₂ : (a + v) ^ (p - 2) * v ≤ 2 ^ (p - 2) * (v ^ (p - 1) + a ^ (p - 2) * v) := by
    calc (a + v) ^ (p - 2) * v ≤ 2 ^ (p - 2) * (a ^ (p - 2) + v ^ (p - 2)) * v := by
          gcongr
          exact add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (by linarith)
      _ = 2 ^ (p - 2) * (v * v ^ (p - 1 - 1) + a ^ (p - 2) * v) := by rw [hp₂]; ring
      _ = 2 ^ (p - 2) * (v ^ (p - 1) + a ^ (p - 2) * v) := by
          rw [← rpow_eq_mul_rpow_sub_one v hp₁]
  calc a * (a + v) ^ (p - 1)
      ≤ a * (a ^ (p - 1) + ENNReal.ofReal (p - 1) * ((a + v) ^ (p - 2) * v)) := by
        rw [← mul_assoc]; gcongr
    _ ≤ a * (a ^ (p - 1) + ENNReal.ofReal (p - 1) * (2 ^ (p - 2) * (v ^ (p - 1) +
          a ^ (p - 2) * v))) := by gcongr
    _ = a ^ p + ENNReal.ofReal (p - 1) * 2 ^ (p - 2) * (a * (v ^ (p - 1) + a ^ (p - 2) * v)) := by
        rw [rpow_eq_mul_rpow_sub_one a (by linarith : 1 ≤ p)]; ring

/-- The part of a finite sum away from `i` is at most the part of the series away from `i`. -/
private lemma sum_erase_le_tsum_compl [DecidableEq ι] (s : Finset ι) (u : ι → ℝ≥0∞) (i : ι) :
    ∑ j ∈ s.erase i, u j ≤ ∑' j : ({i}ᶜ : Set ι), u j := by
  have h : ∑ j ∈ s with j ∈ ({i}ᶜ : Set ι), u j ≤ ∑' j : ({i}ᶜ : Set ι), u j :=
    (sum_subtype_eq_sum_filter u).symm.trans_le (_root_.sum_le_tsum _)
  simpa only [Set.mem_compl_singleton_iff, filter_ne'] using h

/-- **Subadditivity of `x ↦ x ^ p` for series.** For `0 < p ≤ 1`, `(∑ᵢ uᵢ) ^ p ≤ ∑ᵢ uᵢ ^ p`. -/
theorem rpow_tsum_le_tsum_rpow (u : ι → ℝ≥0∞) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑' i, u i) ^ p ≤ ∑' i, u i ^ p := by
  rw [_root_.tsum_eq_iSup_sum, iSup_rpow_of_pos hp₀]
  exact iSup_le fun s ↦ (rpow_sum_le_sum_rpow s u hp₀ hp₁).trans (_root_.sum_le_tsum s)

/-- **Splitting the power of a series, `0 < p ≤ 2`.** Pairing each term with the rest,
`(∑ᵢ uᵢ) ^ p ≤ ∑ᵢ uᵢ ^ p + ∑ᵢ uᵢ (∑_{j ≠ i} uⱼ) ^ (p - 1)`. For `p ≤ 1` the mixed terms are not
needed, by subadditivity of `x ↦ x ^ p`. -/
theorem rpow_tsum_le_tsum_rpow_add_tsum_mul_rpow_tsum_compl (u : ι → ℝ≥0∞) {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    (∑' i, u i) ^ p ≤
      ∑' i, u i ^ p + ∑' i, u i * (∑' j : ({i}ᶜ : Set ι), u j) ^ (p - 1) := by
  classical
  -- For `p < 1` the exponent `p - 1` is negative, so the mixed terms of the finite inequality
  -- cannot be enlarged to those of the series. They are dropped before passing to the series.
  rcases le_or_gt p 1 with hp₁ | hp₁
  · exact (rpow_tsum_le_tsum_rpow u hp₀ hp₁).trans le_self_add
  rw [_root_.tsum_eq_iSup_sum, iSup_rpow_of_pos hp₀]
  refine iSup_le fun s ↦ (rpow_sum_le_sum_rpow_add_sum_mul_rpow_sum_erase s u hp₀ hp₂).trans ?_
  gcongr
  · exact _root_.sum_le_tsum s
  · refine (sum_le_sum fun i _ ↦ ?_).trans (_root_.sum_le_tsum s)
    gcongr
    exact sum_erase_le_tsum_compl s u i

/-- **Splitting the power of a series, `2 ≤ p`.** Pairing each term with the rest
`Vᵢ = ∑_{j ≠ i} uⱼ`,
`(∑ᵢ uᵢ) ^ p ≤ ∑ᵢ uᵢ ^ p + (p - 1) 2 ^ (p - 2) ∑ᵢ uᵢ (Vᵢ ^ (p - 1) + uᵢ ^ (p - 2) Vᵢ)`. -/
theorem rpow_tsum_le_tsum_rpow_add_mul_tsum_mul_add (u : ι → ℝ≥0∞) {p : ℝ} (hp : 2 ≤ p) :
    (∑' i, u i) ^ p ≤ ∑' i, u i ^ p + ENNReal.ofReal (p - 1) * 2 ^ (p - 2) *
      ∑' i, u i * ((∑' j : ({i}ᶜ : Set ι), u j) ^ (p - 1) +
        u i ^ (p - 2) * ∑' j : ({i}ᶜ : Set ι), u j) := by
  classical
  rw [_root_.tsum_eq_iSup_sum, iSup_rpow_of_pos (by linarith)]
  refine iSup_le fun s ↦ (rpow_sum_le_sum_rpow_add_mul_sum_mul_add s u hp).trans ?_
  gcongr
  · exact _root_.sum_le_tsum s
  · refine (sum_le_sum fun i _ ↦ ?_).trans (_root_.sum_le_tsum s)
    have h := sum_erase_le_tsum_compl s u i
    gcongr
    linarith

/-- **Strict superadditivity of powers of a series.** For `1 < p`, if the sum of `u` is finite and
two distinct terms are positive, then `∑ᵢ uᵢ ^ p < (∑ᵢ uᵢ) ^ p`. -/
theorem tsum_rpow_lt_rpow_tsum {u : ι → ℝ≥0∞} {p : ℝ} (hp : 1 < p) {i j : ι} (hij : i ≠ j)
    (hi : u i ≠ 0) (hj : u j ≠ 0) (hu : ∑' k, u k ≠ ∞) :
    ∑' k, u k ^ p < (∑' k, u k) ^ p := by
  classical
  set S := ∑' k, u k
  have hp₁ : 0 < p - 1 := by linarith
  -- Each term is at most `S`, and `u i < S` since `u j` is also counted in `S`.
  have hle (k : ι) : u k ≤ S := _root_.le_tsum u k
  have hlt : u i < S := by
    have hpair : u i + u j ≤ S := by
      simpa [sum_pair hij] using _root_.sum_le_tsum (f := u) {i, j}
    exact (ENNReal.lt_add_right (ne_top_of_le_ne_top hu (hle i)) hj).trans_le hpair
  have hSp : S ^ (p - 1) ≠ ∞ := rpow_ne_top_of_nonneg hp₁.le hu
  calc ∑' k, u k ^ p = ∑' k, u k * u k ^ (p - 1) := by
        simp_rw [← rpow_eq_mul_rpow_sub_one _ hp.le]
    _ < ∑' k, u k * S ^ (p - 1) := by
        refine ENNReal.tsum_lt_tsum (i := i) ?_ (fun k ↦ by gcongr; exact hle k) ?_
        · refine ne_top_of_le_ne_top (b := ∑' k, u k * S ^ (p - 1)) ?_
            (_root_.tsum_le_tsum fun k ↦ by gcongr; exact hle k)
          rw [ENNReal.tsum_mul_right]
          exact mul_ne_top hu hSp
        · rw [mul_comm (u i), mul_comm (u i)]
          exact ENNReal.mul_lt_mul_left hi (ne_top_of_le_ne_top hu (hle i))
            (rpow_lt_rpow hlt hp₁)
    _ = S ^ p := by rw [ENNReal.tsum_mul_right, ← rpow_eq_mul_rpow_sub_one _ hp.le]

end ENNReal
