/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The regularized `₁F₂(1; b₁, b₂; x)` as a function of its parameters

The regularized hypergeometric function
`𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x = ∑ₙ xⁿ / (Γ(b₁ + n) Γ(b₂ + n))`
underlies the Struve and Lommel functions. Because `1 / Γ` is entire, every term of the series is
entire in `(b₁, b₂, x)`, and the series converges locally uniformly in all three variables, so
`𝐅₁₂(b₁, b₂; x)` is jointly analytic in its parameters and its argument. When a lower parameter
is `1 − n` with `n ∈ ℕ`, the first `n` coefficients vanish and the series reduces to a `₀F₁`.

## Main results

* `Complex.analyticAt_uncurry_regularizedHGFun_one_pair`, `AnalyticAt.regularizedHGFun_one_pair`:
  `𝐅₁₂(b₁, b₂; x)` is jointly analytic in `(b₁, b₂, x) ∈ ℂ × ℂ × ℂ`, and so is its composition
  with analytic maps.
* `Complex.regularizedHGFun_one_pair_one_sub_natCast`: `𝐅₁₂(1 − n, c; x) = xⁿ ₀F₁(; c + n; x)`.

The joint analyticity follows main's proof for `₀F₁`
(`Complex.analyticAt_uncurry_regularizedHGFun_zero_singleton`); the reduction is adapted from
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file `DLMF/Struve/Lommel.lean`
(`differentiable_regularized1F2_params`, `regularized1F2_one_neg_nat`).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Complex

/-- Each term `xⁿ / (Γ(b₁ + n) Γ(b₂ + n))` of `𝐅₁₂(b₁, b₂; x)` is entire in `(b₁, b₂, x)`. -/
private theorem differentiable_regularizedHGFunCoeff_one_pair_mul_pow (n : ℕ) :
    Differentiable ℂ fun q : ℂ × ℂ × ℂ => regularizedHGFunCoeff {1} {q.1, q.2.1} n * q.2.2 ^ n := by
  simp only [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair]
  have h₁ : Differentiable ℂ fun q : ℂ × ℂ × ℂ => (Gamma (q.1 + n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  have h₂ : Differentiable ℂ fun q : ℂ × ℂ × ℂ => (Gamma (q.2.1 + n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  fun_prop

/-- A bound for `1 / Γ(b + M)` gives the bound `1 / Γ(b + M + k) ≤ C / k!` for `‖b‖ ≤ r` and
`M ≥ r + 1`, since then `Re (b + M) ≥ 1`. -/
private theorem norm_inv_Gamma_add_natCast_add_le {r : ℝ} {M : ℕ} (hM : r + 1 ≤ M) {b : ℂ}
    (hb : ‖b‖ ≤ r) {C : ℝ} (hC : ‖(Gamma (b + M))⁻¹‖ ≤ C) (k : ℕ) :
    ‖(Gamma (b + ↑(M + k)))⁻¹‖ ≤ C / k ! := by
  have hre : 1 ≤ (b + M).re := by
    have := neg_le_of_abs_le ((abs_re_le_norm b).trans hb)
    simp only [add_re, natCast_re]
    linarith
  rw [Nat.cast_add, ← add_assoc]
  exact (norm_inv_Gamma_add_natCast_le hre k).trans
    (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _))

/-- On the ball of radius `1` about any point of `ℂ × ℂ × ℂ`, the terms of `𝐅₁₂(b₁, b₂; x)` are
dominated by a summable sequence independent of `(b₁, b₂, x)`. -/
private theorem exists_summable_bound_regularizedHGFun_one_pair (p : ℂ × ℂ × ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ q ∈ Metric.ball p 1,
      ‖regularizedHGFunCoeff {1} {q.1, q.2.1} n * q.2.2 ^ n‖ ≤ u n := by
  -- On the compact closed ball `K` around `p`, `1 / Γ(bᵢ + M)` and the first `M` terms are bounded.
  let K : Set (ℂ × ℂ × ℂ) := Metric.closedBall p 1
  have hK : IsCompact K := isCompact_closedBall p 1
  obtain ⟨M, hM⟩ := exists_nat_gt (‖p‖ + 2)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ
      fun q : ℂ × ℂ × ℂ => q.1 + M)).continuous.continuousOn)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ
      fun q : ℂ × ℂ × ℂ => q.2.1 + M)).continuous.continuousOn)
  choose B hB using fun n => hK.exists_bound_of_continuousOn
    (differentiable_regularizedHGFunCoeff_one_pair_mul_pow n).continuous.continuousOn
  -- The tail is dominated by the exponential series at `r = ‖p‖ + 1`.
  let r : ℝ := ‖p‖ + 1
  let u : ℕ → ℝ := fun n => if n < M then B n else C₁ * C₂ * r ^ M * (r ^ (n - M) / (n - M)!)
  refine ⟨u, ?_, fun n q hq => ?_⟩
  · rw [← summable_nat_add_iff M]
    refine ((Real.summable_pow_div_factorial r).mul_left (C₁ * C₂ * r ^ M)).congr fun k => ?_
    simp [u]
  have hqK : q ∈ K := Metric.ball_subset_closedBall hq
  have hq_norm : ‖q‖ ≤ r := by
    have := norm_le_norm_add_norm_sub' q p
    have := (mem_ball_iff_norm.mp hq).le
    dsimp only [r]
    linarith
  simp only [u]
  split_ifs with hn
  · exact hB n q hqK
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  rw [Nat.add_sub_cancel_left]
  have hrM : r + 1 ≤ M := by dsimp only [r]; linarith
  have h₁ := norm_inv_Gamma_add_natCast_add_le hrM ((norm_fst_le q).trans hq_norm) (hC₁ q hqK) k
  have h₂ := norm_inv_Gamma_add_natCast_add_le hrM
    (((norm_fst_le q.2).trans (norm_snd_le q)).trans hq_norm) (hC₂ q hqK) k
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ q hqK)
  have h₂' : C₂ / k ! ≤ C₂ := div_le_self hC₂0 (mod_cast k.factorial_pos)
  have hx : ‖q.2.2‖ ≤ r := ((norm_snd_le q.2).trans (norm_snd_le q)).trans hq_norm
  rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair, norm_mul, norm_mul, norm_pow,
    pow_add]
  calc ‖(Gamma (q.1 + ↑(M + k)))⁻¹‖ * ‖(Gamma (q.2.1 + ↑(M + k)))⁻¹‖ *
        (‖q.2.2‖ ^ M * ‖q.2.2‖ ^ k)
      ≤ C₁ / k ! * C₂ * (r ^ M * r ^ k) := by
        have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ q hqK)
        gcongr
        exact h₂.trans h₂'
    _ = C₁ * C₂ * r ^ M * (r ^ k / k !) := by ring

/-- `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x` is jointly analytic in the
parameters `b₁`, `b₂` and the argument `x`, at every point of `ℂ × ℂ × ℂ`. -/
theorem analyticAt_uncurry_regularizedHGFun_one_pair (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => regularizedHGFun {1} {q.1, q.2.1} q.2.2) p := by
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_regularizedHGFun_one_pair p
  -- The partial sums are entire and converge uniformly on `ball p 1`.
  have hd : DifferentiableOn ℂ
      (fun q : ℂ × ℂ × ℂ => ∑' n, regularizedHGFunCoeff {1} {q.1, q.2.1} n * q.2.2 ^ n)
      (Metric.ball p 1) :=
    (tendstoUniformlyOn_tsum hu hbound).differentiableOn
      (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun n _ =>
        (differentiable_regularizedHGFunCoeff_one_pair_mul_pow n).differentiableOn)
      Metric.isOpen_ball
  refine (hd.analyticAt_of_finiteDimensional (Metric.ball_mem_nhds p one_pos)).congr
    (Eventually.of_forall fun q => ?_)
  exact (hasSum_regularizedHGFun (by simp) q.2.2).tsum_eq

/-- `𝐅₁₂(b₁, b₂; x)` composed with three functions analytic at `y` is analytic at `y`. -/
@[fun_prop]
theorem _root_.AnalyticAt.regularizedHGFun_one_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f₁ f₂ g : E → ℂ} {y : E} (h₁ : AnalyticAt ℂ f₁ y)
    (h₂ : AnalyticAt ℂ f₂ y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun w => regularizedHGFun {1} {f₁ w, f₂ w} (g w)) y :=
  AnalyticAt.comp (f := fun w => (f₁ w, f₂ w, g w))
    (analyticAt_uncurry_regularizedHGFun_one_pair (f₁ y, f₂ y, g y)) (h₁.prod (h₂.prod hg))

/-- When the first lower parameter is `1 − n` with `n ∈ ℕ`, the first `n` coefficients of
`𝐅₁₂(1 − n, c; x)` vanish, and `𝐅₁₂(1 − n, c; x) = xⁿ ₀F₁(; c + n; x)`, for all complex `c`
and `x`. -/
theorem regularizedHGFun_one_pair_one_sub_natCast (n : ℕ) (c x : ℂ) :
    regularizedHGFun {1} {1 - (n : ℂ), c} x = x ^ n * regularizedHGFun 0 {c + n} x := by
  have hS := hasSum_regularizedHGFun (a := {1}) (b := {1 - (n : ℂ), c}) (by simp) x
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add n, Finset.sum_eq_zero, zero_add,
    ← (hasSum_regularizedHGFun (a := 0) (b := {c + n}) (by simp) x).tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun k => ?_
    have h₁ : 1 - (n : ℂ) + ↑(k + n) = k + 1 := by push_cast; ring
    have h₂ : c + ↑(k + n) = c + n + k := by push_cast; ring
    rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
      regularizedHGFunCoeff_zero_singleton, h₁, h₂, Gamma_nat_eq_factorial, pow_add, mul_inv]
    ring
  · intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have h : 1 - (n : ℂ) + k = -↑(n - k - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair, h, Gamma_neg_nat_eq_zero,
      inv_zero, zero_mul, zero_mul]

end Complex
