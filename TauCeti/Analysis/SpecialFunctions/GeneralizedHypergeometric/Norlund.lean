/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.QuadraticCubic
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Nørlund's expansion of the generalized hypergeometric function

Nørlund's expansion (DLMF 16.10.2) writes a generalized hypergeometric function at a product
argument as a series of terminating ones:

`F(a₁, 𝐚; 𝐛; zζ) = (1 − z)^{−a₁} ∑ₖ (a₁)ₖ/k! · F(−k, 𝐚; 𝐛; ζ) (z/(z − 1))ᵏ`.

With as many parameters in `𝐚` as in `𝐛`, the left side is the principal branch, and the expansion
holds for `‖ζ − 1‖ ≤ 1` and `Re z < 1/2`. With fewer parameters in `𝐚` it holds for every `ζ`.

In the variable `t = z/(z − 1)`, which runs over the unit disk, the expansion is the power series
of `(1 − t)^{−a₁} F(a₁, 𝐚; 𝐛; −ζt/(1 − t))`. Near `t = 0` it is a case of the double series
`Complex.hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric`. For `‖ζ − 1‖ ≤ 1` the
point `−ζt/(1 − t)` stays in the cut plane while `‖t‖ < 1`, so the function is holomorphic on the
unit disk, and its power series converges to it there.

The formula is proved for the regularized functions, where it needs no condition on the lower
parameters `𝐛`. The unregularized form follows by multiplying by `Γ(b₁) ⋯ Γ(b_q)`.

## Main results

* `Complex.sum_range_regularizedHGFunCoeff_mul_ascPochhammer_eq`: the coefficients of the power
  series in `t`.
* `Complex.hasSum_norlund_regularized`: Nørlund's expansion for the regularized functions.
* `Complex.hasSum_norlund`: Nørlund's expansion (DLMF 16.10.2).

## References

* NIST *Digital Library of Mathematical Functions*, (16.10.2), <https://dlmf.nist.gov/16.10>.
* The route is that of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/GeneralizedHypergeometric/NorlundExpansion.lean`.
-/

public section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Complex

/-- The coefficient of `tⁿ` in `(1 − t)^{−a₁} 𝐅(a₁, 𝐚; 𝐛; −ζt/(1 − t))` is
`(a₁)ₙ/n! · 𝐅(−n, 𝐚; 𝐛; ζ)`, a terminating series. -/
theorem sum_range_regularizedHGFunCoeff_mul_ascPochhammer_eq (a₁ : ℂ) (a b : Multiset ℂ) (ζ : ℂ)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), regularizedHGFunCoeff (a₁ ::ₘ a) b k * (-ζ) ^ k *
        ((ascPochhammer ℂ (n - k)).eval (a₁ + k) / (n - k)!) =
      (ascPochhammer ℂ n).eval a₁ / n ! * regularizedHGFun (-(n : ℂ) ::ₘ a) b ζ := by
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem (Multiset.mem_cons_self _ _), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  -- `(a₁)ₙ = (a₁)ₖ (a₁ + k)ₙ₋ₖ` and `(−n)ₖ/n! = (−1)ᵏ/(n − k)!`
  have hsplit := TauCeti.ascPochhammer_add_eval a₁ k (n - k)
  rw [Nat.add_sub_cancel' hkn] at hsplit
  have hch := Nat.inv_factorial_mul_choose (K := ℂ) n k (n - k) (Nat.add_sub_cancel' hkn)
  have hk0 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hneg : (n ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(n : ℂ)) = (-1) ^ k * ((n - k)! : ℂ)⁻¹ := by
    rw [TauCeti.ascPochhammer_eval_neg_natCast]
    linear_combination ((-1) ^ k * (k ! : ℂ)) * hch +
      ((-1) ^ k * ((n - k)! : ℂ)⁻¹) * mul_inv_cancel₀ hk0
  rw [regularizedHGFunCoeff_cons_left, regularizedHGFunCoeff_cons_left, hsplit, neg_pow ζ,
    div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(regularizedHGFunCoeff a b k * (ascPochhammer ℂ k).eval a₁ *
    (ascPochhammer ℂ (n - k)).eval (a₁ + k) * ζ ^ k)) * hneg

/-- For `‖ζ − 1‖ ≤ 1` and `‖t‖ < 1`, the point `−ζt/(1 − t)` lies in the cut plane
`ℂ \ [1, ∞)`. -/
private theorem one_sub_neg_mul_div_one_sub_mem_slitPlane {ζ t : ℂ} (hζ : ‖ζ - 1‖ ≤ 1)
    (ht : ‖t‖ < 1) : 1 - -ζ * t / (1 - t) ∈ slitPlane := by
  have h1t : 1 - t ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one ht)
  by_contra hw
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hw
  -- otherwise the point is `1 + s` with `s ≥ 0`, so that `(1 − ζ + s) t = 1 + s`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = -(1 - -ζ * t / (1 - t)).re := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith [hw.1]
  have hws : 1 - -ζ * t / (1 - t) = -(s : ℂ) := by
    apply Complex.ext
    · simp only [hs, ofReal_neg, neg_neg, ofReal_re]
    · simp only [hw.2, neg_im, ofReal_im, neg_zero]
  have hmul : (1 - ζ + s) * t = 1 + s := by
    field_simp at hws
    linear_combination -hws
  have hnorm : ‖1 + (s : ℂ)‖ = 1 + s := by
    rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by linarith)]
  have hle : ‖1 - ζ + s‖ ≤ 1 + s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev, norm_real, Real.norm_of_nonneg hs0]
    linarith
  have h := congrArg norm hmul
  rw [norm_mul, hnorm] at h
  nlinarith [norm_nonneg t]

/-- The power series of `(1 − t)^{−a₁} 𝐅(a₁, 𝐚; 𝐛; −ζt/(1 − t))` converges to it on the unit
disk. -/
private theorem hasSum_norlund_aux (a₁ : ℂ) {a b : Multiset ℂ} (h : a.card ≤ b.card) {ζ t : ℂ}
    (hζ : a.card = b.card → ‖ζ - 1‖ ≤ 1) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a₁ / n ! *
        regularizedHGFun (-(n : ℂ) ::ₘ a) b ζ * t ^ n)
      ((1 - t) ^ (-a₁) * regularizedGeneralizedHypergeometric (a₁ ::ₘ a) b
        (-ζ * t / (1 - t))) := by
  have hcard : (a₁ ::ₘ a).card ≤ b.card + 1 := by simpa using h
  set f : ℂ → ℂ := fun t => (1 - t) ^ (-a₁) *
    regularizedGeneralizedHypergeometric (a₁ ::ₘ a) b (-ζ * t / (1 - t))
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro w hw
    have hw1 := mem_ball_zero_iff.1 hw
    have hw' := one_sub_mem_slitPlane_of_norm_lt_one hw1
    have hmem : -ζ * w / (1 - w) ∈ hgDomain (a₁ ::ₘ a) b := mem_hgDomain.2 fun hc =>
      one_sub_neg_mul_div_one_sub_mem_slitPlane (hζ (by simpa using hc)) hw1
    have harg : DifferentiableAt ℂ (fun u : ℂ => -ζ * u / (1 - u)) w := by
      fun_prop (disch := exact slitPlane_ne_zero hw')
    exact (((differentiableAt_const _).sub differentiableAt_id).cpow_const hw').mul
      ((analyticOnNhd_regularizedGeneralizedHypergeometric hcard _ hmem).differentiableAt.comp
        (f := fun u : ℂ => -ζ * u / (1 - u)) w harg) |>.differentiableWithinAt
  have htaylor {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * w ^ n) (f w) := by
    convert hasSum_taylorSeries_on_ball hf hw using 2 with n
    simp only [sub_zero, smul_eq_mul]
    ring
  have hr : 0 < 1 / (‖ζ‖ + 2) := by positivity
  -- near `0` the function is the sum of the double series
  have hsmall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a₁ / n ! *
      regularizedHGFun (-(n : ℂ) ::ₘ a) b ζ * w ^ n) (f w) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with w hw
    have hw' : ‖w‖ * (‖ζ‖ + 2) < 1 := (lt_div_iff₀ (by positivity)).1 (mem_ball_zero_iff.1 hw)
    have hE := hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric hcard a₁ (-ζ) 1
      (z := w) (by rw [norm_neg, Nat.cast_one]; linarith)
    simpa only [Nat.cast_one, one_mul, pow_one,
      sum_range_regularizedHGFunCoeff_mul_ascPochhammer_eq] using hE
  have hcoeff := FormalMultilinearSeries.ofScalars_coeff_eq_of_hasSum_nhdsNE hsmall
    (eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)) fun _ => htaylor)
  simpa only [← congrFun hcoeff] using htaylor (mem_ball_zero_iff.2 ht)

/-- **Nørlund's expansion for the regularized functions.** If `𝐚` has at most as many elements as
`𝐛`, `Re z < 1/2`, and `‖ζ − 1‖ ≤ 1` when the numbers are equal, then
`𝐅(a₁, 𝐚; 𝐛; zζ) = ∑ₖ (1 − z)^{−a₁} (a₁)ₖ/k! · 𝐅(−k, 𝐚; 𝐛; ζ) (z/(z − 1))ᵏ`, with the principal
power and the principal branch. There is no condition on the lower parameters. -/
theorem hasSum_norlund_regularized {a₁ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card) {z ζ : ℂ}
    (hζ : a.card = b.card → ‖ζ - 1‖ ≤ 1) (hz : z.re < 1 / 2) :
    HasSum (fun k : ℕ => (1 - z) ^ (-a₁) * ((ascPochhammer ℂ k).eval a₁ / (k ! : ℂ)) *
        regularizedHGFun (-(k : ℂ) ::ₘ a) b ζ * (z / (z - 1)) ^ k)
      (regularizedGeneralizedHypergeometric (a₁ ::ₘ a) b (z * ζ)) := by
  have hs : 1 - z ∈ slitPlane := Or.inl (by rw [sub_re, one_re]; linarith)
  have h1 : 1 - z ≠ 0 := slitPlane_ne_zero hs
  have h2 : z - 1 ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  have he : 1 - z / (z - 1) = (1 - z)⁻¹ := by
    field_simp
    ring
  have harg : -ζ * (z / (z - 1)) / (1 - z / (z - 1)) = z * ζ := by
    rw [he]
    field_simp
    ring
  have hc : (1 - z) ^ (-a₁) * (1 - z / (z - 1)) ^ (-a₁) = 1 := by
    rw [he, inv_cpow _ _ (mem_slitPlane_iff_arg.1 hs).1,
      mul_inv_cancel₀ (cpow_ne_zero_iff.2 (Or.inl h1))]
  have hsum := (hasSum_norlund_aux a₁ h hζ
    (norm_div_sub_one_lt_one_of_re_lt_half hz)).mul_left ((1 - z) ^ (-a₁))
  rw [harg, ← mul_assoc, hc, one_mul] at hsum
  simpa only [← mul_assoc] using hsum

/-- **Nørlund's expansion** (DLMF 16.10.2). If `𝐚` has at most as many elements as `𝐛`,
`Re z < 1/2`, and `‖ζ − 1‖ ≤ 1` when the numbers are equal, then
`F(a₁, 𝐚; 𝐛; zζ) = ∑ₖ (1 − z)^{−a₁} (a₁)ₖ/k! · F(−k, 𝐚; 𝐛; ζ) (z/(z − 1))ᵏ`, with the principal
power and, for equal numbers, the principal branch on the left. The terminating function
`F(−k, 𝐚; 𝐛; ζ)` is written as `Γ(b₁) ⋯ Γ(b_q)` times Mathlib's regularized series. When some
lower parameter lies in `{0, −1, −2, …}` both sides take the junk value `0`. -/
theorem hasSum_norlund {a₁ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card) {z ζ : ℂ}
    (hζ : a.card = b.card → ‖ζ - 1‖ ≤ 1) (hz : z.re < 1 / 2) :
    HasSum (fun k : ℕ => (1 - z) ^ (-a₁) * ((ascPochhammer ℂ k).eval a₁ / (k ! : ℂ)) *
        ((b.map Gamma).prod * regularizedHGFun (-(k : ℂ) ::ₘ a) b ζ) * (z / (z - 1)) ^ k)
      (generalizedHypergeometric (a₁ ::ₘ a) b (z * ζ)) := by
  rw [generalizedHypergeometric_def]
  refine ((hasSum_norlund_regularized h hζ hz).mul_left (b.map Gamma).prod).congr_fun fun k => ?_
  ring

end Complex
