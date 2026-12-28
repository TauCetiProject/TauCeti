/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Abel sums with coefficients of bounded variation

Let `g` have bounded variation, and let `ξ 0 ≤ ⋯ ≤ ξ n` be points of its domain. By Abel's identity
the sum `∑ g (ξ i) • (z (i + 1) - z i)` is bounded by the supremum of the norms `‖z i‖`, with a
constant given by the variation of `g` and its norms at `ξ 0` and `ξ n`. It depends neither on `n`
nor on the increments of `z`.

This is applied to a function `h` with a derivative `h'` of bounded variation. Along a grid
`τ 0 < ⋯ < τ n` of `n` cells, with `Δ i = τ (i + 1) - τ i` and `a i = h (τ (i + 1)) - h (τ i)`, and
for values `y i`, consider half the energy plus the cross sum,

`(∑ (a i)² / Δ i) / 2 + ∑ (a i / Δ i) (y (i + 1) - y i)`.

It is the sum above for `z i = h (τ i) / 2 + y i` and coefficients `h' (ξ i)`, where the tags `ξ i`
come from the mean value theorem. The bound is uniform in the grid. The expression is minus the
exponent of the density `J` in the change of variables `∫ F(y) dW(y) = ∫ F(y + h) J(y) dW(y)` for
the law `W` of Brownian motion and functions `F` of the values along the grid, if `h (τ 0) = 0` and
`τ 0 = 0`.

## Main results

* `BoundedVariationOn.norm_sum_smul_sub_le`: the bound for Abel sums.
* `TauCeti.abs_half_sum_sq_div_add_sum_div_mul_sub_le`: the bound for half the energy plus the
  cross sum, in terms of a bound for `h (τ i) / 2 + y i`.
* `TauCeti.abs_half_sum_sq_div_add_sum_div_mul_sub_le_of_abs_add_le`: the same in terms of bounds
  for the translated values `y i + h (τ i)` and for `h (τ i)`.
-/

public section

open Finset (range)
open Set

/-- **Abel sums with coefficients of bounded variation.** If `g` has bounded variation on `s`, the
points `ξ 0 ≤ ⋯ ≤ ξ n` lie in `s`, and `‖z i‖ ≤ K` for `i ≤ n + 1`, then the norm of
`∑_{i ≤ n} g (ξ i) • (z (i + 1) - z i)` is at most `K` times the sum of `‖g (ξ 0)‖`, `‖g (ξ n)‖` and
the variation of `g` on `s`. -/
theorem BoundedVariationOn.norm_sum_smul_sub_le {α R E : Type*} [LinearOrder α] [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] {g : α → R} {s : Set α}
    (hg : BoundedVariationOn g s) {n : ℕ} {ξ : ℕ → α} (hξ : MonotoneOn ξ (Iic n))
    (hξs : ∀ i ≤ n, ξ i ∈ s) {z : ℕ → E} {K : ℝ} (hz : ∀ i ≤ n + 1, ‖z i‖ ≤ K) :
    ‖∑ i ∈ range (n + 1), g (ξ i) • (z (i + 1) - z i)‖ ≤
      (‖g (ξ 0)‖ + ‖g (ξ n)‖ + (eVariationOn g s).toReal) * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hz 0 (Nat.zero_le _))
  have hsmul (c : R) {i : ℕ} (hi : i ≤ n + 1) : ‖c • z i‖ ≤ ‖c‖ * K :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  have hsum : ‖∑ i ∈ range n, (g (ξ (i + 1)) - g (ξ i)) • z (i + 1)‖ ≤
      (eVariationOn g s).toReal * K := by
    refine (TauCeti.norm_sum_smul_le_sum_norm_mul fun i hi ↦
      hz (i + 1) (Nat.succ_le_succ (Finset.mem_range.1 hi).le)).trans ?_
    simp_rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hg.sum_dist_le hξ hξs) hK
  rw [TauCeti.sum_range_succ_smul_sub (fun i ↦ g (ξ i))]
  calc _ ≤ ‖g (ξ n)‖ * K + ‖g (ξ 0)‖ * K + (eVariationOn g s).toReal * K :=
        norm_sub_le_of_le (norm_sub_le_of_le (hsmul _ le_rfl) (hsmul _ (Nat.zero_le _))) hsum
    _ = _ := by ring

namespace TauCeti

variable {h h' : ℝ → ℝ} {a b C : ℝ} {n : ℕ} {τ : ℕ → ℝ}

/-- **Energy and cross sum along a grid.** Let `h` be continuous on `[a, b]` with derivative `h'` on
`(a, b)`, where `h'` has bounded variation `V` and `|h'| ≤ C`. Let `τ 0 < ⋯ < τ n`, `n ≠ 0`, be a
grid in `[a, b]`, and `|h (τ i) / 2 + y i| ≤ K` for `i ≤ n`. Then half the energy
`∑ (h (τ (i + 1)) - h (τ i))² / (τ (i + 1) - τ i)` plus the cross sum of the difference quotients of
`h` with the increments of `y` is at most `(2 C + V) K` in absolute value. The bound does not depend
on the grid. -/
theorem abs_half_sum_sq_div_add_sum_div_mul_sub_le (hc : ContinuousOn h (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t) (hv : BoundedVariationOn h' (Ioo a b))
    (hC : ∀ t ∈ Ioo a b, |h' t| ≤ C) (hn : n ≠ 0) (hτ : StrictMonoOn τ (Iic n))
    (hτs : ∀ i ≤ n, τ i ∈ Icc a b) {y : ℕ → ℝ} {K : ℝ}
    (hK : ∀ i ≤ n, |h (τ i) / 2 + y i| ≤ K) :
    |(∑ i ∈ range n, (h (τ (i + 1)) - h (τ i)) ^ 2 / (τ (i + 1) - τ i)) / 2 +
        ∑ i ∈ range n, (h (τ (i + 1)) - h (τ i)) / (τ (i + 1) - τ i) * (y (i + 1) - y i)| ≤
      (2 * C + (eVariationOn h' (Ioo a b)).toReal) * K := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlt {i : ℕ} (hi : i ≤ n) : τ i < τ (i + 1) :=
    hτ (mem_Iic.2 (by lia)) (mem_Iic.2 (by lia)) i.lt_succ_self
  -- By the mean value theorem the difference quotients are values of `h'` at tags in the cells.
  have htag (i : ℕ) : ∃ ξ, i ≤ n → ξ ∈ Ioo (τ i) (τ (i + 1)) ∧
      h' ξ = (h (τ (i + 1)) - h (τ i)) / (τ (i + 1) - τ i) := by
    by_cases hi : i ≤ n
    · have h₁ := hτs i (by lia)
      have h₂ := hτs (i + 1) (by lia)
      obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope h h' (hlt hi)
        (hc.mono (Icc_subset_Icc h₁.1 h₂.2))
        fun t ht ↦ hd t ⟨h₁.1.trans_lt ht.1, ht.2.trans_le h₂.2⟩
      exact ⟨ξ, fun _ ↦ ⟨hξ, hs⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose ξ hξ using htag
  have hξs (i : ℕ) (hi : i ≤ n) : ξ i ∈ Ioo a b :=
    ⟨(hτs i (by lia)).1.trans_lt (hξ i hi).1.1, (hξ i hi).1.2.trans_le (hτs (i + 1) (by lia)).2⟩
  have hξm : MonotoneOn ξ (Iic n) :=
    monotoneOn_of_le_add_one ordConnected_Iic fun i _ hi hi' ↦
      (hξ i hi).1.2.le.trans (hξ (i + 1) hi').1.1.le
  have hb := hv.norm_sum_smul_sub_le hξm hξs (z := fun i ↦ h (τ i) / 2 + y i) hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Nat.zero_le _))
  refine le_of_eq_of_le ?_ (hb.trans (mul_le_mul_of_nonneg_right ?_ hK0))
  · rw [Real.norm_eq_abs, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [(hξ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2, smul_eq_mul]
    ring
  · have h0 := hC _ (hξs 0 (Nat.zero_le _))
    have h1 := hC _ (hξs n le_rfl)
    simp only [Real.norm_eq_abs]
    linarith

/-- **Energy and cross sum for bounded translated values.** In the situation of
`TauCeti.abs_half_sum_sq_div_add_sum_div_mul_sub_le`, assume `|h (τ i)| ≤ H` and
`|y i + h (τ i)| ≤ M` for `i ≤ n` instead of a bound for `h (τ i) / 2 + y i`. Then half the energy
plus the cross sum is at most `(2 C + V) (M + H / 2)` in absolute value. -/
theorem abs_half_sum_sq_div_add_sum_div_mul_sub_le_of_abs_add_le (hc : ContinuousOn h (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t) (hv : BoundedVariationOn h' (Ioo a b))
    (hC : ∀ t ∈ Ioo a b, |h' t| ≤ C) (hn : n ≠ 0) (hτ : StrictMonoOn τ (Iic n))
    (hτs : ∀ i ≤ n, τ i ∈ Icc a b) {y : ℕ → ℝ} {H M : ℝ} (hH : ∀ i ≤ n, |h (τ i)| ≤ H)
    (hM : ∀ i ≤ n, |y i + h (τ i)| ≤ M) :
    |(∑ i ∈ range n, (h (τ (i + 1)) - h (τ i)) ^ 2 / (τ (i + 1) - τ i)) / 2 +
        ∑ i ∈ range n, (h (τ (i + 1)) - h (τ i)) / (τ (i + 1) - τ i) * (y (i + 1) - y i)| ≤
      (2 * C + (eVariationOn h' (Ioo a b)).toReal) * (M + H / 2) := by
  refine abs_half_sum_sq_div_add_sum_div_mul_sub_le hc hd hv hC hn hτ hτs fun i hi ↦ ?_
  have h₁ := abs_le.1 (hH i hi)
  have h₂ := abs_le.1 (hM i hi)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end TauCeti
