/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.PartialSums.Coeff
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Series
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The generalized exponential integral of large order

As `p → +∞`, uniformly for `λ ∈ [0, ∞)`,
`E_p(λp) ∼ e^{−λp}/((λ + 1) p) ∑ A_k(λ)/((λ + 1)^{2k} p^k)` (DLMF 8.20.6), where `A_0 = 1` and
`A_{k+1}(λ) = (1 − 2kλ) A_k(λ) + λ(λ + 1) A_k′(λ)` (DLMF 8.20.4). These polynomials are
`A_k(λ) = p_k(−λ)`, with `p_k` the numerator polynomials `TauCeti.expPartialSumPoly` of the
expansion of the exponential partial sums; the recurrence is
`TauCeti.comp_neg_X_expPartialSumPoly_succ`. At `λ = 0` the value `E_p(0)` is that of the continuous
extension, `1/(p − 1)`.

Write `K(t) = e^{−λp(t−1)} t^{−p}`, so that `e^{λp} E_p(λp) = ∫₁^∞ K`, and
`g_k(t) = A_k(λt)/(1 + λt)^{2k}`. Since `K′ = −p ((1 + λt)/t) K` and `g_{k+1} = (t g_k/(1 + λt))′`,
an integration by parts gives `p ∫ g_k K = g_k(1)/(λ + 1) + ∫ g_{k+1} K`. After `n` steps the
remainder of the normalized function `e^{λp} (λ + 1) p E_p(λp)` is `(λ + 1) p^{1−n} ∫₁^∞ g_n K`.
Here `|g_n| ≤ (2n − 1)‼` for all `λ ≥ 0` and `t ≥ 1`, and `∫₁^∞ |K| ≤ 1/((λ + 1)(Re p − 1))`, so
the remainder is `O(p^{−n})` as `p → +∞`, uniformly in `λ`. The argument needs only `Re p > 1`.

## Main results

* `TauCeti.exp_mul_update_expIntegralE_eq_sum_add`: the exact remainder of
  `e^{λp} (λ + 1) p E_p(λp)` after `n` terms, for `Re p > 1` and `λ ≥ 0`;
* `TauCeti.norm_exp_mul_update_expIntegralE_sub_sum_le`: that remainder is at most
  `(2n − 1)‼ (|p|/(Re p − 1)) |p|^{−n}`;
* `TauCeti.isBigO_exp_mul_update_expIntegralE_sub_sum`: DLMF 8.20.6 as `p → +∞` through real
  values, uniformly for `λ ≥ 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.20(ii), <https://dlmf.nist.gov/8.20.ii>.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace TauCeti

/-! ### The integrands -/

/-- The kernel `K(t) = e^{−λp(t−1)} t^{−p}`. -/
private def kernel (l : ℝ) (p : ℂ) (t : ℝ) : ℂ :=
  cexp (-(l * p * (t - 1))) * (t : ℂ) ^ (-p)

/-- The factor `g_k(t) = A_k(λt)/(1 + λt)^{2k}`, where `A_k(x) = p_k(−x)`. -/
private def factor (l : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  aeval (-(l * t)) (expPartialSumPoly k) / (1 + l * t) ^ (2 * k)

variable {l : ℝ} {p : ℂ} {t : ℝ}

private theorem kernel_def (l : ℝ) (p : ℂ) (t : ℝ) :
    kernel l p t = cexp (-(l * p * (t - 1))) * (t : ℂ) ^ (-p) := rfl

private theorem ofReal_factor (l : ℝ) (k : ℕ) (t : ℝ) : (factor l k t : ℂ) =
    aeval (-(l * t) : ℂ) (expPartialSumPoly k) / (1 + l * t) ^ (2 * k) := by
  rw [factor, ofReal_div, Polynomial.ofReal_aeval]
  push_cast
  rfl

private theorem norm_kernel (ht : 0 < t) :
    ‖kernel l p t‖ = Real.exp (-(l * p.re * (t - 1))) * t ^ (-p.re) := by
  have h : (-(l * p * (t - 1))).re = -(l * p.re * (t - 1)) := by
    rw [← ofReal_one, ← ofReal_sub, neg_re, re_mul_ofReal, re_ofReal_mul]
  rw [kernel, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht, h, neg_re]

private theorem norm_kernel_le (hl : 0 ≤ l) (hp : 0 ≤ p.re) (ht : 1 ≤ t) :
    ‖kernel l p t‖ ≤ t ^ (-p.re) := by
  rw [norm_kernel (one_pos.trans_le ht)]
  refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
  exact mul_nonneg (mul_nonneg hl hp) (sub_nonneg.2 ht)

private theorem integrableOn_kernel (hl : 0 ≤ l) (hp : 1 < p.re) :
    IntegrableOn (kernel l p) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -p.re) (by linarith) one_pos).mono' ?_ ?_
  · unfold kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_kernel_le hl (by linarith) (mem_Ioi.1 ht).le

private theorem hasDerivAt_kernel (ht : 0 < t) :
    HasDerivAt (kernel l p) (-p * ((1 + l * t) / t) * kernel l p t) t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h := Complex.hasDerivAt_add_cpow_mul_exp_mul (-p) 1 (-(l * p)) (z := (t : ℂ) - 1)
    (by simpa only [sub_add_cancel] using ofReal_mem_slitPlane.2 ht)
  refine ((h.comp_sub_const (t : ℂ) 1).comp_ofReal.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  · rw [sub_add_cancel, kernel, neg_mul (l * p : ℂ)]
    field_simp
    ring
  · simp only [sub_add_cancel, kernel, neg_mul, mul_comm]

private theorem norm_factor_le (hl : 0 ≤ l) (ht : 0 ≤ t) (k : ℕ) :
    ‖factor l k t‖ ≤ ((2 * k - 1)‼ : ℝ) := by
  have hlt : 0 ≤ l * t := mul_nonneg hl ht
  have h := norm_aeval_expPartialSumPoly_le k (-(l * t))
  rw [norm_neg, Real.norm_of_nonneg hlt] at h
  rw [factor, norm_div, norm_pow, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + l * t),
    div_le_iff₀ (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_right₀ (by linarith) (by omega)

private theorem continuousOn_factor (hl : 0 ≤ l) (k : ℕ) :
    ContinuousOn (factor l k) (Ici 0) := by
  have hnum : Continuous fun t => aeval (-(l * t)) (expPartialSumPoly k) :=
    (Polynomial.continuous_aeval _).comp (by fun_prop)
  refine hnum.continuousOn.div (by fun_prop) fun t ht => ?_
  have := mul_nonneg hl (mem_Ici.1 ht)
  positivity

/-- `(t g_k/(1 + λt))′ = g_{k+1}`, which is the recurrence DLMF 8.20.4. -/
private theorem hasDerivAt_mul_factor_div (hl : 0 ≤ l) (ht : 0 < t) (k : ℕ) :
    HasDerivAt (fun s => s * factor l k s / (1 + l * s)) (factor l (k + 1) t) t := by
  rcases hl.eq_or_lt with rfl | hl
  · simpa [factor] using hasDerivAt_id' t
  -- for `λ > 0` this is the derivative of the coefficient `d_k` at `-λt`
  have hlt : 0 < l * t := mul_pos hl ht
  have hsign := neg_one_pow_mul_neg_one_pow (α := ℝ) k
  have hd := (hasDerivAt_expPartialSumCoeff k (z := -(l * t)) (by linarith)).comp t
    (((hasDerivAt_id t).const_mul l).neg)
  refine ((hd.const_mul ((-1) ^ (k + 1) / l)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  · rw [factor, sub_neg_eq_add, show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
    field_simp
    linear_combination aeval (-(l * t)) (expPartialSumPoly (k + 1)) * hsign
  · simp only [Function.comp_apply, Pi.neg_apply, id, factor, expPartialSumCoeff_def,
      sub_neg_eq_add]
    rw [pow_succ (1 + l * s), pow_succ (-1 : ℝ) k, mul_div_assoc', div_div, div_mul_div_comm,
      ← mul_div_mul_left _ _ hl.ne']
    congr 1
    linear_combination (-(l * s * aeval (-(l * s)) (expPartialSumPoly k))) * hsign

private theorem integrableOn_factor_mul_kernel (hl : 0 ≤ l) (hp : 1 < p.re) (k : ℕ) :
    IntegrableOn (fun t => (factor l k t : ℂ) * kernel l p t) (Ioi 1) := by
  refine (integrableOn_kernel hl hp).bdd_mul (c := ((2 * k - 1)‼ : ℝ)) ?_ ?_
  · refine ((continuous_ofReal.comp_continuousOn (continuousOn_factor hl k)).mono
      fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi
    exact mem_Ici.2 (one_pos.trans ht).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_real]
    exact norm_factor_le hl (one_pos.trans ht).le k

/-! ### Integration by parts -/

/-- The boundary term of the integration by parts vanishes at infinity. -/
private theorem tendsto_mul_factor_div_mul_kernel (hl : 0 ≤ l) (hp : 1 < p.re) (k : ℕ) :
    Tendsto (fun s : ℝ => ((s * factor l k s / (1 + l * s) : ℝ) : ℂ) * kernel l p s)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun s : ℝ => ((2 * k - 1)‼ : ℝ) * s ^ (-(p.re - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hp)).const_mul ((2 * k - 1)‼ : ℝ)
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s := one_pos.trans_le hs
  have h1 : 1 ≤ 1 + l * s := by linarith [mul_nonneg hl hs0.le]
  calc ‖((s * factor l k s / (1 + l * s) : ℝ) : ℂ) * kernel l p s‖
      = s * ‖factor l k s‖ / (1 + l * s) * ‖kernel l p s‖ := by
        rw [norm_mul, norm_real, norm_div, norm_mul, Real.norm_of_nonneg hs0.le,
          Real.norm_of_nonneg (one_pos.le.trans h1)]
    _ ≤ s * ((2 * k - 1)‼ : ℝ) * s ^ (-p.re) := by
        gcongr
        · refine (div_le_self (by positivity) h1).trans ?_
          gcongr
          exact norm_factor_le hl hs0.le k
        · exact norm_kernel_le hl (by linarith) hs
    _ = ((2 * k - 1)‼ : ℝ) * s ^ (-(p.re - 1)) := by
        rw [show -(p.re - 1) = 1 + -p.re by ring, Real.rpow_add hs0, Real.rpow_one]
        ring

/-- One step of the expansion: `p ∫ g_k K = g_k(1)/(λ + 1) + ∫ g_{k+1} K`. -/
private theorem mul_integral_factor_mul_kernel (hl : 0 ≤ l) (hp : 1 < p.re) (k : ℕ) :
    p * ∫ t in Ioi (1 : ℝ), (factor l k t : ℂ) * kernel l p t =
      factor l k 1 / (l + 1) + ∫ t in Ioi (1 : ℝ), (factor l (k + 1) t : ℂ) * kernel l p t := by
  have hint := (integrableOn_factor_mul_kernel hl hp (k + 1)).sub
    ((integrableOn_factor_mul_kernel hl hp k).const_mul p)
  have hderiv (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun s : ℝ => ((s * factor l k s / (1 + l * s) : ℝ) : ℂ) * kernel l p s)
        ((factor l (k + 1) t : ℂ) * kernel l p t - p * ((factor l k t : ℂ) * kernel l p t)) t := by
    have ht0 : 0 < t := one_pos.trans_le ht
    have h1 : (1 + t * l : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht0.le hl)).ne'
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    refine ((hasDerivAt_mul_factor_div hl ht0 k).ofReal_comp.mul (hasDerivAt_kernel ht0)
      ).congr_deriv ?_
    have hcancel : (t * factor l k t / (1 + l * t) : ℂ) *
        (-p * ((1 + l * t) / t) * kernel l p t) = -(p * (factor l k t * kernel l p t)) := by
      field_simp
    push_cast
    rw [hcancel, sub_eq_add_neg]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint
    (tendsto_mul_factor_div_mul_kernel hl hp k)
  rw [integral_sub (integrableOn_factor_mul_kernel hl hp (k + 1))
    ((integrableOn_factor_mul_kernel hl hp k).const_mul p), integral_const_mul] at h
  have hone : kernel l p 1 = 1 := by simp [kernel]
  rw [hone, mul_one, one_mul, mul_one] at h
  push_cast at h
  rw [add_comm (l : ℂ) 1]
  linear_combination -h

/-- `(Re p − 1) ∫ ‖K‖ ≤ 1/(λ + 1)`, which is one integration by parts for the real order `Re p`. -/
private theorem integral_norm_kernel_le (hl : 0 ≤ l) (hp : 1 < p.re) :
    ∫ t in Ioi (1 : ℝ), ‖kernel l p t‖ ≤ ((l + 1) * (p.re - 1))⁻¹ := by
  have hσ : 1 < ((p.re : ℝ) : ℂ).re := by rwa [ofReal_re]
  -- on `(1, ∞)` the kernel of the real order `Re p` is the norm of the kernel
  have hker : ∀ t ∈ Ioi (1 : ℝ), kernel l (p.re : ℝ) t = (‖kernel l p t‖ : ℝ) := fun t ht => by
    have ht0 : 0 < t := one_pos.trans ht
    rw [norm_kernel ht0, kernel, ofReal_mul, ofReal_exp, ofReal_cpow ht0.le]
    push_cast
    rfl
  have h := mul_integral_factor_mul_kernel hl hσ 0
  have h₀ : ∫ t in Ioi (1 : ℝ), (factor l 0 t : ℂ) * kernel l (p.re : ℝ) t =
      ((∫ t in Ioi (1 : ℝ), ‖kernel l p t‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [factor, hker t ht]
  have h₁ : ∫ t in Ioi (1 : ℝ), (factor l (0 + 1) t : ℂ) * kernel l (p.re : ℝ) t =
      ((∫ t in Ioi (1 : ℝ), factor l 1 t * ‖kernel l p t‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [hker t ht]
  rw [h₀, h₁] at h
  have hreal : p.re * ∫ t in Ioi (1 : ℝ), ‖kernel l p t‖ =
      1 / (l + 1) + ∫ t in Ioi (1 : ℝ), factor l 1 t * ‖kernel l p t‖ := by
    have h1 : factor l 0 1 = 1 := by simp [factor]
    rw [h1] at h
    exact_mod_cast h
  have hle : ∫ t in Ioi (1 : ℝ), factor l 1 t * ‖kernel l p t‖ ≤
      ∫ t in Ioi (1 : ℝ), ‖kernel l p t‖ := by
    have hi := (integrableOn_kernel hl hp).norm
    have hle' : ∀ t ∈ Ioi (1 : ℝ), ‖factor l 1 t‖ ≤ 1 := fun t ht => by
      simpa using norm_factor_le hl (one_pos.trans ht).le 1
    refine setIntegral_mono_on ?_ hi measurableSet_Ioi fun t ht =>
      mul_le_of_le_one_left (norm_nonneg _) ((le_abs_self _).trans (hle' t ht))
    refine hi.bdd_mul (c := 1) ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hle'))
    exact ((continuousOn_factor hl 1).mono fun t ht =>
      mem_Ici.2 (one_pos.trans ht).le).aestronglyMeasurable measurableSet_Ioi
  rw [mul_inv, ← div_eq_mul_inv, le_div_iff₀ (sub_pos.2 hp), ← one_div]
  linarith

/-! ### The expansion -/

/-- **The remainder of the large-order expansion of `E_p(λp)`.** With `A_k(x) = p_k(−x)` the
polynomials of DLMF 8.20.4, for `Re p > 1`, `λ ≥ 0` and every `n`,
`e^{λp} (λ + 1) p E_p(λp)` is
`∑_{k<n} A_k(λ)/((λ + 1)^{2k} p^k)` plus
`(λ + 1) p^{1−n} ∫₁^∞ A_n(λt) (1 + λt)^{−2n} e^{−λp(t−1)} t^{−p} dt`. Here `E_p(0)` is the value
`1/(p − 1)` of the continuous extension. -/
theorem exp_mul_update_expIntegralE_eq_sum_add (hp : 1 < p.re) (hl : 0 ≤ l) (n : ℕ) :
    cexp (l * p) * ((l + 1) * p) * Function.update (expIntegralE p) 0 (p - 1)⁻¹ (l * p) =
      ∑ k ∈ range n, aeval (-l : ℂ) (expPartialSumPoly k) / ((l + 1) ^ (2 * k) * p ^ k) +
        (l + 1) * p / p ^ n * ∫ t in Ioi (1 : ℝ),
          aeval (-(l * t) : ℂ) (expPartialSumPoly n) / (1 + l * t) ^ (2 * n) *
            (cexp (-(l * p * (t - 1))) * (t : ℂ) ^ (-p)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp; linarith
  have hl1 : (l + 1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : l + 1 ≠ 0)
  have hE : cexp (l * p) * Function.update (expIntegralE p) 0 (p - 1)⁻¹ (l * p) =
      ∫ t in Ioi (1 : ℝ), (factor l 0 t : ℂ) * kernel l p t := by
    have hre : 0 ≤ (l * p).re := by
      rw [re_ofReal_mul]
      exact mul_nonneg hl (by linarith)
    rw [update_expIntegralE_zero_eq_integral hp hre, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [factor, kernel, expPartialSumPoly_zero, map_one, mul_zero, pow_zero, div_one,
      ofReal_one, one_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  have hsum : (l + 1) * p * ∫ t in Ioi (1 : ℝ), (factor l 0 t : ℂ) * kernel l p t =
      ∑ k ∈ range n, aeval (-l : ℂ) (expPartialSumPoly k) / ((l + 1) ^ (2 * k) * p ^ k) +
        (l + 1) * p / p ^ n * ∫ t in Ioi (1 : ℝ), (factor l n t : ℂ) * kernel l p t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := mul_integral_factor_mul_kernel hl hp n
      rw [ofReal_factor l n 1, ofReal_one, mul_one, add_comm (1 : ℂ)] at h
      rw [ih, sum_range_succ, add_assoc]
      congr 1
      calc (l + 1) * p / p ^ n * ∫ t in Ioi (1 : ℝ), (factor l n t : ℂ) * kernel l p t
          = (l + 1) / p ^ n * (p * ∫ t in Ioi (1 : ℝ), (factor l n t : ℂ) * kernel l p t) := by
            ring
        _ = _ := by
            rw [h]
            field_simp
            ring
  simp_rw [ofReal_factor, kernel_def] at hsum hE
  rw [← hsum, ← hE]
  ring

/-- **Explicit remainder bound for DLMF 8.20.6**, uniform in `λ ≥ 0`: with `A_k(x) = p_k(−x)`, for
`Re p > 1` the remainder of `e^{λp} (λ + 1) p E_p(λp)` after `n` terms is at most
`(2n − 1)‼ (|p|/(Re p − 1)) |p|^{−n}` in modulus. -/
theorem norm_exp_mul_update_expIntegralE_sub_sum_le (hp : 1 < p.re) (hl : 0 ≤ l) (n : ℕ) :
    ‖cexp (l * p) * ((l + 1) * p) * Function.update (expIntegralE p) 0 (p - 1)⁻¹ (l * p) -
        ∑ k ∈ range n, aeval (-l : ℂ) (expPartialSumPoly k) / ((l + 1) ^ (2 * k) * p ^ k)‖ ≤
      ((2 * n - 1)‼ : ℝ) * (‖p‖ / (p.re - 1)) * (‖p‖ ^ n)⁻¹ := by
  have hl1 : 0 < l + 1 := by linarith
  have hσ : 0 < p.re - 1 := sub_pos.2 hp
  have hint : ‖∫ t in Ioi (1 : ℝ), (factor l n t : ℂ) * kernel l p t‖ ≤
      ((2 * n - 1)‼ : ℝ) * ((l + 1) * (p.re - 1))⁻¹ := by
    refine (norm_integral_le_of_norm_le ((integrableOn_kernel hl hp).norm.const_mul
      ((2 * n - 1)‼ : ℝ)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_right (norm_factor_le hl (one_pos.trans ht).le n) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_kernel_le hl hp) (by positivity)
  have hnorm : ‖(l + 1 : ℂ)‖ = l + 1 := by
    rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg hl1.le]
  rw [exp_mul_update_expIntegralE_eq_sum_add hp hl n, add_sub_cancel_left]
  simp_rw [← ofReal_factor, ← kernel_def]
  rw [norm_mul, norm_div, norm_mul, norm_pow, hnorm]
  calc (l + 1) * ‖p‖ / ‖p‖ ^ n * ‖∫ t in Ioi (1 : ℝ), (factor l n t : ℂ) * kernel l p t‖
      ≤ (l + 1) * ‖p‖ / ‖p‖ ^ n * (((2 * n - 1)‼ : ℝ) * ((l + 1) * (p.re - 1))⁻¹) := by gcongr
    _ = ((2 * n - 1)‼ : ℝ) * (‖p‖ / (p.re - 1)) * (‖p‖ ^ n)⁻¹ := by
        field_simp [hσ.ne']

/-- **DLMF 8.20.6**: with `A_k(x) = p_k(−x)` the polynomials of DLMF 8.20.4, as `p → +∞` through
real values, `e^{λp} (λ + 1) p E_p(λp) = ∑_{k<n} A_k(λ)/((λ + 1)^{2k} p^k) + O(p^{−n})`, uniformly
for `λ ∈ [0, ∞)`. The variable is `q = (p, λ)`, and `E_p(0)` is the value `1/(p − 1)` of the
continuous extension. -/
theorem isBigO_exp_mul_update_expIntegralE_sub_sum (n : ℕ) :
    (fun q : ℝ × ℝ => cexp (q.2 * q.1) * ((q.2 + 1) * q.1) *
          Function.update (expIntegralE q.1) 0 ((q.1 : ℂ) - 1)⁻¹ (q.2 * q.1) -
        ∑ k ∈ range n,
          aeval (-q.2 : ℂ) (expPartialSumPoly k) / ((q.2 + 1) ^ (2 * k) * (q.1 : ℂ) ^ k))
      =O[atTop ×ˢ 𝓟 (Ici 0)] fun q => (q.1 ^ n)⁻¹ := by
  refine .of_bound (((2 * n - 1)‼ : ℝ) * 2) ?_
  filter_upwards [(eventually_ge_atTop 2).prod_mk (mem_principal_self (Ici (0 : ℝ)))]
    with ⟨p, l⟩ ⟨hp, hl⟩
  have hp0 : 0 < p := by linarith
  refine (norm_exp_mul_update_expIntegralE_sub_sum_le (p := p) (by rw [ofReal_re]; linarith) hl
    n).trans ?_
  rw [norm_real, Real.norm_of_nonneg hp0.le, ofReal_re, Real.norm_of_nonneg (by positivity)]
  gcongr
  rw [div_le_iff₀ (by linarith)]
  linarith

-- The printed values DLMF 8.20.5: `A₁ = 1`, `A₂(λ) = 1 − 2λ` and `A₃(λ) = 1 − 8λ + 6λ²`.
example (l : ℝ) : aeval (-l) (expPartialSumPoly 1) = 1 ∧
    aeval (-l) (expPartialSumPoly 2) = 1 - 2 * l ∧
    aeval (-l) (expPartialSumPoly 3) = 1 - 8 * l + 6 * l ^ 2 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [expPartialSumPoly_two, map_ofNat, sub_eq_add_neg]
  · simp [expPartialSumPoly_three, map_ofNat, sub_eq_add_neg]

end TauCeti
