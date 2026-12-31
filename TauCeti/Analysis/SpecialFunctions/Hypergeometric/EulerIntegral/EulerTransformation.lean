/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary

/-!
# Euler's transformation on the unit disc

`Complex.regularizedGaussHGFun_euler` proves Euler's transformation for the regularized Gauss
function by applying Pfaff's transformation twice on a real segment and then
continuing analytically.
`Complex.ordinaryHypergeometric_euler` and `Real.ordinaryHypergeometric_euler` give the ordinary
form for complex and real arguments when the lower parameter is not a nonpositive integer.

## References

* NIST Digital Library of Mathematical Functions, 15.8.1, <https://dlmf.nist.gov/15.8>.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

/-- Euler's transformation on the real segment `|x| < 1/2`, by Pfaff's transformation applied
twice. -/
private theorem regularizedGaussHGFun_euler_ofReal (a b c : ℂ) {x : ℝ} (hx : |x| < 1 / 2) :
    regularizedGaussHGFun a b c x =
      (1 - (x : ℂ)) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c x := by
  obtain ⟨-, hx₂⟩ := abs_lt.1 hx
  have hx1 : x - 1 ≠ 0 := by linarith
  set w : ℝ := x / (x - 1) with hw_def
  have hw_sub : w - 1 = (x - 1)⁻¹ := by
    rw [hw_def, div_sub_one hx1, sub_sub_cancel, one_div]
  have hxw : w / (w - 1) = x := by
    rw [hw_sub, hw_def, div_inv_eq_mul, div_mul_cancel₀ _ hx1]
  have hw₁ : |w| < 1 := by
    simpa only [hw_def, ← ofReal_one, ← ofReal_sub, ← ofReal_div, norm_real,
      Real.norm_eq_abs] using
      norm_div_sub_one_lt_one_of_re_lt_half (z := (x : ℂ)) (by simpa using hx₂)
  have h₁ := regularizedGaussHGFun_pfaff a b c (z := x) (by rw [Real.norm_eq_abs]; linarith)
    (by rwa [Real.norm_eq_abs, ← hw_def])
  have h₂ := regularizedGaussHGFun_pfaff (c - b) a c (z := w) (by rwa [Real.norm_eq_abs])
    (by rw [Real.norm_eq_abs, hxw]; linarith)
  have hwC : (x : ℂ) / ((x : ℂ) - 1) = w := by
    simpa only [ofReal_div, ofReal_sub, ofReal_one] using congrArg ofReal hw_def.symm
  have hxC : (w : ℂ) / ((w : ℂ) - 1) = x := by exact_mod_cast hxw
  have h1w : 1 - (w : ℂ) = (1 - (x : ℂ))⁻¹ := by
    have hreal : 1 - w = (1 - x)⁻¹ := by
      rw [← neg_sub w 1, hw_sub, ← inv_neg, neg_sub]
    exact_mod_cast hreal
  have hx' : ‖(x : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs]; linarith
  have hslit := one_sub_mem_slitPlane_of_norm_lt_one hx'
  have hfactor : (1 - (x : ℂ)) ^ (-a) * (1 - (w : ℂ)) ^ (-(c - b)) =
      (1 - (x : ℂ)) ^ (c - a - b) := by
    rw [h1w, inv_cpow _ _ (slitPlane_arg_ne_pi hslit), ← cpow_neg, neg_neg,
      ← cpow_add _ _ (slitPlane_ne_zero hslit)]
    congr 1
    ring
  calc
    regularizedGaussHGFun a b c x = (1 - (x : ℂ)) ^ (-a) *
        regularizedGaussHGFun (c - b) a c w := by
      rw [h₁, hwC, regularizedGaussHGFun_symm a (c - b) c]
    _ = (1 - (x : ℂ)) ^ (-a) * ((1 - (w : ℂ)) ^ (-(c - b)) *
        regularizedGaussHGFun (c - a) (c - b) c x) := by
      rw [h₂, hxC, regularizedGaussHGFun_symm (c - b) (c - a) c]
    _ = _ := by rw [← mul_assoc, hfactor]

/-- Euler's transformation (DLMF 15.8.1) for the regularized Gauss function on the unit disc:
`𝐅(a, b; c; z) = (1 − z)^{c−a−b} 𝐅(c − a, c − b; c; z)`. -/
theorem regularizedGaussHGFun_euler (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      (1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c z := by
  have hslit : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ∈ slitPlane := fun _ hw =>
    one_sub_mem_slitPlane_of_norm_lt_one hw
  -- the identity theorem on the unit disc
  have hf : AnalyticOnNhd ℂ (regularizedGaussHGFun a b c) (Metric.ball 0 1) :=
    analyticOnNhd_regularizedGaussHGFun a b c
  have hg : AnalyticOnNhd ℂ (fun w => (1 - w) ^ (c - a - b) *
      regularizedGaussHGFun (c - a) (c - b) c w) (Metric.ball 0 1) := fun w hw => by
    have hw' : ‖w‖ < 1 := by simpa using hw
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hslit w hw')).mul
      (analyticOnNhd_regularizedGaussHGFun _ _ _ w hw)
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 0, regularizedGaussHGFun a b c x =
      (1 - (x : ℂ)) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c x := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    exact regularizedGaussHGFun_euler_ofReal a b c (abs_lt.2 hx)
  exact hf.differentiableOn.eqOn_of_frequently_ofReal_eq hg.differentiableOn Metric.isOpen_ball
    (convex_ball 0 1).isPreconnected (t₀ := 0) (by simp)
    hev.frequently (by simpa using hz)

/-- Euler's transformation (DLMF 15.8.1) for `₂F₁` on the unit disc, for `c ∉ −ℕ`. -/
theorem ordinaryHypergeometric_euler (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c z := by
  have hΓ : Gamma c ≠ 0 := Gamma_ne_zero hc
  have h₁ := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (z := z) hc
  have h₂ := ordinaryHypergeometric_div_Gamma_eq (a := c - a) (b := c - b) (z := z) hc
  rw [div_eq_iff hΓ] at h₁ h₂
  rw [h₁, h₂, regularizedGaussHGFun_euler a b c hz]
  ring

section

open Finset
open scoped Nat

private lemma binomial_coeff (lam : ℂ) (n : ℕ) :
    (regularizedGaussHGFunSeries lam 1 1).coeff n =
      (ascPochhammer ℂ n).eval lam / (n ! : ℂ) := by
  rw [coeff_regularizedGaussHGFunSeries, ascPochhammer_eval_one,
    show (1 : ℂ) + n = (n : ℂ) + 1 by ring, Gamma_nat_eq_factorial]
  field_simp

/-- The coefficient form of Euler's transformation, multiplied by a binomial series:
the coefficients of (1 - z)⁻ˡ 𝐅(A, B; C; z) equal those of
(1 - z)⁻⁽ˡ⁺ᴬ⁺ᴮ⁻ᶜ⁾ 𝐅(C - A, C - B; C; z), for all complex parameters. -/
theorem sum_coeff_regularizedGaussHGFunSeries_mul_ascPochhammer (A B C lam : ℂ) (M : ℕ) :
    ∑ t ∈ range (M + 1),
      (regularizedGaussHGFunSeries A B C).coeff t *
        ((ascPochhammer ℂ (M - t)).eval lam / ((M - t)! : ℂ)) =
    ∑ t ∈ range (M + 1),
      (regularizedGaussHGFunSeries (C - A) (C - B) C).coeff t *
        ((ascPochhammer ℂ (M - t)).eval (lam + A + B - C) / ((M - t)! : ℂ)) := by
  have hprod (A B C lam : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
      HasSum (fun n : ℕ =>
        (∑ t ∈ range (n + 1),
          (regularizedGaussHGFunSeries A B C).coeff t *
            ((ascPochhammer ℂ (n - t)).eval lam / ((n - t)! : ℂ))) * z ^ n)
        (regularizedGaussHGFun A B C z * (1 - z) ^ (-lam)) := by
    have hf := summable_norm_regularizedGaussHGFun A B C hz
    have hg := summable_norm_regularizedGaussHGFun lam 1 1 hz
    simp only [binomial_coeff] at hg
    have h := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [(hasSum_regularizedGaussHGFun A B C hz).tsum_eq,
      (TauCeti.hasSum_ascPochhammer_div_factorial_mul_pow lam hz).tsum_eq] at h
    convert h using 1
    ext n
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have htn : t + (n - t) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp ht))
    calc
      _ = (regularizedGaussHGFunSeries A B C).coeff t *
          ((ascPochhammer ℂ (n - t)).eval lam / ((n - t)! : ℂ)) *
          (z ^ t * z ^ (n - t)) := by rw [← pow_add, htn]
      _ = _ := by ring
  have hfun : ∀ z : ℂ, ‖z‖ < 1 →
      regularizedGaussHGFun A B C z * (1 - z) ^ (-lam) =
      regularizedGaussHGFun (C - A) (C - B) C z * (1 - z) ^ (-(lam + A + B - C)) := by
    intro z hz
    have hne : (1 : ℂ) - z ≠ 0 := by
      intro h
      have : z = 1 := (sub_eq_zero.mp h).symm
      simp [this] at hz
    rw [regularizedGaussHGFun_euler A B C hz, mul_comm ((1 - z) ^ (C - A - B)),
      mul_assoc, ← cpow_add _ _ hne]
    congr 2
    ring
  have H := TauCeti.eq_of_forall_norm_lt_hasSum_mul_pow (r := 1) zero_lt_one
    (fun z hz => hprod A B C lam hz)
    (fun z hz => (hfun z hz).symm ▸ hprod (C - A) (C - B) C (lam + A + B - C) hz)
  exact congrFun H M

end

end Complex

namespace Real

/-- Euler's transformation (DLMF 15.8.1) for the real `₂F₁` on `|x| < 1`, for `c ∉ −ℕ`. -/
theorem ordinaryHypergeometric_euler (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c ≠ -k) {x : ℝ}
    (hx : |x| < 1) :
    ₂F₁ a b c x = (1 - x) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c x := by
  have h := Complex.ordinaryHypergeometric_euler a b (c := c) (fun k => mod_cast hc k) (z := x)
    (by rwa [Complex.norm_real, norm_eq_abs])
  have h1 : 0 ≤ 1 - x := by linarith [(abs_lt.1 hx).2]
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_cpow h1]
  exact h

end Real
