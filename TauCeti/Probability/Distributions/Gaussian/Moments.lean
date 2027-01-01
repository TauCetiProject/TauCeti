/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MeanVariance
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.Basic

/-!
# Moments of the real Gaussian distribution

This file computes the centered moments of a variable `X` with Mathlib's real Gaussian law
`gaussianReal m v`: the absolute moments `E|X - m| ^ r` of every real order `r > -1`, the even
moments `E (X - m)²ⁿ = vⁿ (2n - 1)‼`, and the vanishing of the odd ones. These closed forms are
what moment-based arguments about Gaussian variables consume, for instance Kolmogorov-type
continuity bounds and quadratic-variation estimates for Brownian increments, the half-normal mean
`E|X - m| = √(2v/π)`, `Lᵖ` norms of Gaussian variables, and comparisons with the moments of other
laws.

The absolute centered moment is obtained by folding. For positive variance `v`, after centering,
`|X - m|` has the half-normal law `chiMeasure 1 √v`, whose moments are known; for `v = 0` the
folded law is the point mass at `0`. The even centered moments follow from this formula, and the
odd ones vanish because a centered Gaussian law is symmetric.

The formulas follow the standard calculation in, for example, Johnson, Kotz, and Balakrishnan,
*Continuous Univariate Distributions*, volume 1, Chapter 13.

## Main results

* `integral_abs_sub_rpow_gaussianReal` evaluates every absolute centered moment of real order
  `r > -1`, and `integral_abs_sub_pow_gaussianReal` specializes it to natural orders.
* `integral_abs_pow_three_gaussianReal` evaluates the third absolute moment of a centered law.
* `integral_sub_pow_two_mul_gaussianReal` and `centralMoment_id_two_mul_gaussianReal` evaluate
  the even centered moments.
* `integral_sub_pow_two_mul_add_one_gaussianReal` and
  `centralMoment_id_two_mul_add_one_gaussianReal` say that every odd centered moment vanishes.
* `integral_sq_gaussianReal` evaluates the second raw moment, and
  `lintegral_ofReal_sq_gaussianReal` gives it as a lower Lebesgue integral.
* `setIntegral_sq_tail_gaussianReal_le` and `sqrt_setIntegral_sq_tail_gaussianReal_le` bound the
  quadratic tail integral of `gaussianReal 0 1` by `3 / t²` and its square root by `√3 / t`.
* `exists_lintegral_max_eNorm_rpow_neg_gaussianReal_le` bounds the mean of the negative power
  `max v |x| ^ (-α)`, for `1 < α`, by a constant multiple of `v ^ (-(α - 1 / 2))`.
  `exists_mul_rpow_neg_le_lintegral_max_eNorm_rpow_neg_gaussianReal` is the bound of the same order
  from below, for a centred law of bounded variance and every `α`.
* `integrable_abs_gaussianReal` and `integrable_abs_add_abs_gaussianReal` give absolute
  first-moment integrability for one or two Gaussian coordinates.
* `eLpNorm_id_gaussianReal_eq_sqrt_mul` says that the `Lᵖ` norm of a centered real Gaussian law is
  its standard deviation times that of the standard one, for every exponent.
* `eLpNorm_id_gaussianReal_le` bounds the `Lᵖ` norm of a real Gaussian law, `p ≥ 1`, by its standard
  deviation and its mean.
* `isMomentDeterminate_gaussianReal`: a real Gaussian law is determined by its moments, so the
  method of moments applies to Gaussian limits.
-/

public section

open scoped ENNReal Nat NNReal Real

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

/-- The deviation from the mean is integrable under a Gaussian law. -/
theorem integrable_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ x - m) (gaussianReal m v) :=
  IsGaussian.integrable_fun_id.sub (integrable_const m)

/-- The absolute value is integrable under every real Gaussian law. -/
theorem integrable_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x|) (gaussianReal μ v) := by
  have h := ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl).norm
  simpa using h

/-- The sum of the absolute coordinate values is integrable under two real Gaussian laws. -/
theorem integrable_abs_add_abs_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ => |p.1| + |p.2|)
      (Measure.prod (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)) :=
  ((integrable_abs_gaussianReal μ₁ v₁).comp_fst _).add
    ((integrable_abs_gaussianReal μ₂ v₂).comp_snd _)

/-- The absolute centered moment of order `r > -1` of a real Gaussian distribution:
`E|X - m| ^ r = (2 * v) ^ (r / 2) * Γ ((r + 1) / 2) / √π`, including at zero variance. -/
theorem integral_abs_sub_rpow_gaussianReal (m : ℝ) (v : ℝ≥0) {r : ℝ} (hr : -1 < r) :
    ∫ x, |x - m| ^ r ∂gaussianReal m v = (2 * (v : ℝ)) ^ (r / 2) * Gamma ((r + 1) / 2) / √π := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Real.rpow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, zero_div,
        zero_add, one_mul]
      rw [Real.Gamma_one_half_eq, div_self (Real.sqrt_ne_zero'.mpr pi_pos)]
    · simp [gaussianReal_zero_var, Real.zero_rpow hr0, Real.zero_rpow (div_ne_zero hr0 two_ne_zero)]
  -- Centering and folding send `gaussianReal m v` to the half-normal law `chiMeasure 1 √v`.
  calc
    _ = ∫ x, x ^ r ∂((gaussianReal m v).map (· - m)).map (|·|) := by
      rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop)
        (by fun_prop : Measurable fun x : ℝ ↦ |x| ^ r).aestronglyMeasurable]
    _ = ∫ x, x ^ r ∂chiMeasure 1 √(v : ℝ) := by
      rw [gaussianReal_map_sub_const, sub_self, gaussianReal_map_abs hv]
    _ = _ := by
      rw [integral_rpow_chiMeasure one_pos (by positivity) (by linarith), Real.Gamma_one_half_eq,
        Real.mul_rpow zero_le_two v.coe_nonneg, Real.sqrt_eq_rpow, ← Real.rpow_mul v.coe_nonneg,
        add_comm (1 : ℝ)]
      ring_nf

/-- The `n`th absolute centered moment of a real Gaussian distribution. -/
@[simp]
theorem integral_abs_sub_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x, |x - m| ^ n ∂gaussianReal m v =
      (2 * (v : ℝ)) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2) / √π := by
  simpa only [Real.rpow_natCast] using
    integral_abs_sub_rpow_gaussianReal m v (r := n) (by linarith [n.cast_nonneg (α := ℝ)])

/-- The mean of the absolute value of a centered real Gaussian, the half-normal mean:
`E|X| = √(2 * v / π)` for `X ∼ N(0, v)`. -/
theorem integral_abs_gaussianReal (v : ℝ≥0) : ∫ x, |x| ∂gaussianReal 0 v = √(2 * v / π) := by
  have h := integral_abs_sub_pow_gaussianReal 0 v 1
  simp only [sub_zero, pow_one, Nat.cast_one] at h
  rw [h, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one, mul_one, ← sqrt_eq_rpow,
    sqrt_div' _ pi_pos.le]

/-- The third absolute moment of a centered real Gaussian: `E|X|³ = 2 v √(2 * v / π)` for
`X ∼ N(0, v)`. -/
theorem integral_abs_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ x, |x| ^ 3 ∂gaussianReal 0 v = 2 * v * √(2 * v / π) := by
  have h := integral_abs_sub_pow_gaussianReal 0 v 3
  have hΓ : Gamma ((((3 : ℕ) : ℝ) + 1) / 2) = 1 := by norm_num
  simp only [sub_zero] at h
  -- `(2v)^(3/2) = √(2v)³ = 2v √(2v)`.
  rw [h, hΓ, rpow_div_two_eq_sqrt _ (by positivity), rpow_natCast, pow_succ,
    sq_sqrt (by positivity), sqrt_div' _ pi_pos.le]
  ring

/-- The integral of the `2n`th power about the mean of a real Gaussian distribution is
`vⁿ (2n - 1)‼`. -/
@[simp]
theorem integral_sub_pow_two_mul_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (∫ x, (x - m) ^ (2 * n) ∂gaussianReal m v) =
      (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ := by
  have h := integral_abs_sub_pow_gaussianReal m v (2 * n)
  simp only [pow_abs_two_mul] at h
  rw [h]
  have hhalf_even : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by norm_num
  have hhalf_succ : (((2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [hhalf_even, Real.rpow_natCast, hhalf_succ, Real.Gamma_nat_add_half]
  field_simp [Real.sqrt_ne_zero'.mpr pi_pos]
  simp only [mul_pow]

/-- The `2n`th centered moment of a real Gaussian distribution is
`vⁿ (2n - 1)‼`. -/
@[simp]
theorem centralMoment_id_two_mul_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    centralMoment id (2 * n) (gaussianReal m v) =
      (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ :=
  (centralMoment_eq_integral_sub_pow (X := id) integral_id_gaussianReal _).trans
    (integral_sub_pow_two_mul_gaussianReal m v n)

/-- The second moment of a real Gaussian distribution is its variance plus its squared mean. -/
theorem integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal m v = v + m ^ 2 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := m) (v := v) 2 ENNReal.ofNat_ne_top)
  rw [variance_id_gaussianReal] at h
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal] at h
  linarith

/-- The second moment of a real Gaussian distribution, as a lower Lebesgue integral, is its
variance plus its squared mean. -/
theorem lintegral_ofReal_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal m v = ENNReal.ofReal (v + m ^ 2) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← integral_sq_gaussianReal,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg x)]

/-- The fourth centered moment of a real Gaussian distribution is three times its
squared variance. -/
theorem integral_sub_pow_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, (x - m) ^ 4 ∂gaussianReal m v = 3 * (v : ℝ) ^ 2 := by
  have hfour : (2 * 2 - 1 : ℕ)‼ = 3 := by norm_num [Nat.doubleFactorial]
  simpa only [hfour, Nat.reduceMul, Nat.cast_ofNat, mul_comm] using
    integral_sub_pow_two_mul_gaussianReal m v 2

/-- Every odd power about the mean integrates to zero under a real Gaussian distribution. -/
@[simp]
theorem integral_sub_pow_two_mul_add_one_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x, (x - m) ^ (2 * n + 1) ∂gaussianReal m v = 0 := by
  simpa only [id_eq, integral_id_gaussianReal] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal m v)
      (f := fun x : ℝ ↦ x ^ (2 * n + 1)) (odd_two_mul_add_one n).neg_pow

/-- Every odd centered moment of a real Gaussian distribution vanishes. -/
@[simp]
theorem centralMoment_id_two_mul_add_one_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    centralMoment id (2 * n + 1) (gaussianReal m v) = 0 :=
  (centralMoment_eq_integral_sub_pow (X := id) integral_id_gaussianReal _).trans
    (integral_sub_pow_two_mul_add_one_gaussianReal m v n)

/-- The `Lᵖ` norm, for every exponent, of a centered real Gaussian of variance `v` is `√v` times
that of a standard one. -/
theorem eLpNorm_id_gaussianReal_eq_sqrt_mul (v : ℝ≥0) (p : ℝ≥0∞) :
    eLpNorm id p (gaussianReal 0 v) =
      ENNReal.ofReal √v * eLpNorm id p (gaussianReal 0 1) := by
  rw [← gaussianReal_zero_one_map_const_mul _ (Real.sq_sqrt v.coe_nonneg),
    ← Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
  exact HasLaw.id.eLpNorm_eq_enorm_mul_of_map_mul p

/-- For `p ≥ 1`, the `Lᵖ` norm of the real Gaussian law `N(m, v)` is at most `√v` times that of the
standard Gaussian law, plus `|m|`. -/
theorem eLpNorm_id_gaussianReal_le (m : ℝ) (v : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm id p (gaussianReal m v) ≤
      ‖√(v : ℝ)‖ₑ * eLpNorm id p (gaussianReal 0 1) + ‖m‖ₑ := by
  have hmap : gaussianReal m v = (gaussianReal 0 1).map fun x ↦ m + √(v : ℝ) * x := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
    ext
    exact (Real.sq_sqrt v.coe_nonneg).symm
  rw [hmap, eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop), add_comm]
  refine (eLpNorm_add_le (f := fun _ ↦ m) (g := (√(v : ℝ)) • (id : ℝ → ℝ)) hp).trans ?_
  gcongr
  · rw [eLpNorm_const _ (one_pos.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
    simp
  · exact eLpNorm_const_smul_le

/-- **A real Gaussian law is determined by its moments**: every measure on `ℝ` with the finite
moments of `gaussianReal m v` is `gaussianReal m v`. -/
@[simp]
theorem isMomentDeterminate_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).IsMomentDeterminate :=
  .of_integrable_exp_mul_abs one_pos (integrable_exp_mul_abs (X := id)
    (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)))

/-- Fourth-moment bound on the quadratic tail of a standard real Gaussian. -/
theorem setIntegral_sq_tail_gaussianReal_le {t : ℝ} (ht : 0 < t) :
    ∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1 ≤ 3 / t ^ 2 := by
  have hs : MeasurableSet {r : ℝ | t < |r|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hint4 : Integrable (fun r : ℝ ↦ r ^ 4) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 4
  have hint_dom : Integrable (fun r : ℝ ↦ r ^ 4 / t ^ 2) (gaussianReal 0 1) :=
    hint4.div_const _
  calc
    ∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1
        ≤ ∫ r in {r : ℝ | t < |r|}, r ^ 4 / t ^ 2 ∂gaussianReal 0 1 := by
      refine setIntegral_mono_on (TauCeti.integrable_pow_gaussianReal 0 1 2).integrableOn
        hint_dom.integrableOn hs fun r hr ↦ ?_
      have hsq : t ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs r]
        exact pow_le_pow_left₀ ht.le (le_of_lt hr) 2
      rw [le_div_iff₀ (pow_pos ht 2)]
      nlinarith [sq_nonneg r]
    _ ≤ ∫ r, r ^ 4 / t ^ 2 ∂gaussianReal 0 1 :=
      setIntegral_le_integral hint_dom (Filter.Eventually.of_forall fun _ ↦ by positivity)
    _ = 3 / t ^ 2 := by
      rw [integral_div]
      have h4 := integral_sub_pow_four_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
      rw [h4]

/-- Square-root fourth-moment bound on the quadratic tail of a standard real Gaussian. -/
theorem sqrt_setIntegral_sq_tail_gaussianReal_le {t : ℝ} (ht : 0 < t) :
    √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ √3 / t := by
  calc
    √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ √(3 / t ^ 2) :=
      Real.sqrt_le_sqrt (setIntegral_sq_tail_gaussianReal_le ht)
    _ = √3 / t := by rw [Real.sqrt_div (by norm_num), Real.sqrt_sq ht.le]

open scoped ENNReal in
/-- For `1 < α`, the mean of `max v |x| ^ (-α)` under a real Gaussian law of variance `v` is at
most a constant multiple of `v ^ (-(α - 1 / 2))`, and the constant depends only on `α`. At `v = 0`
the bound is `∞`. -/
theorem exists_lintegral_max_eNorm_rpow_neg_gaussianReal_le {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (m : ℝ) (v : ℝ≥0),
      ∫⁻ x, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal m v ≤
        C * (v : ℝ≥0∞) ^ (-(α - 1 / 2)) := by
  set K := ∫⁻ x : ℝ, max 1 ‖x‖ₑ ^ (-α) with hK
  have hKtop : K ≠ ∞ := TauCeti.lintegral_max_one_eNorm_rpow_neg_ne_top volume (by simpa using hα)
  refine ⟨1 + K, by finiteness, fun m v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · -- at variance `0` the right-hand side is infinite
    rw [ENNReal.coe_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp)]
    exact le_top
  have hv' : (0 : ℝ) < v := by positivity
  have hv0 : (v : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hv
  have hdens (x : ℝ) : gaussianPDF m v x ≤ (v : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
    refine (gaussianPDF_le m v x).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hv', Real.rpow_neg hv'.le,
      ← Real.sqrt_eq_rpow]
    gcongr
    nlinarith [Real.two_le_pi]
  -- the substitution `x = v y`
  have hscale : ∫⁻ x : ℝ, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) = (v : ℝ≥0∞) ^ (1 - α) * K := by
    have h := Measure.lintegral_comp_inv_smul (volume : Measure ℝ)
      (fun x : ℝ ↦ max (1 : ℝ≥0∞) ‖x‖ₑ ^ (-α)) hv'.ne'
    rw [Module.finrank_self, pow_one, abs_of_pos hv', ENNReal.ofReal_coe_nnreal, ← hK] at h
    rw [sub_eq_neg_add, ENNReal.rpow_add _ _ hv0 ENNReal.coe_ne_top, ENNReal.rpow_one, mul_assoc,
      ← h, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top (by finiteness), mul_max, mul_one,
      smul_eq_mul, eNorm_mul, eNorm_inv hv'.ne', NNReal.eNorm_eq, ← mul_assoc,
      ENNReal.mul_inv_cancel hv0 ENNReal.coe_ne_top, one_mul]
  calc ∫⁻ x, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal m v
      = ∫⁻ x, gaussianPDF m v x * max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) := by
        rw [gaussianReal_of_var_ne_zero m hv, lintegral_withDensity_eq_lintegral_mul _
          (measurable_gaussianPDF m v) (by fun_prop)]
        simp only [Pi.mul_apply]
    _ ≤ ∫⁻ x : ℝ, (v : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) := by
        gcongr with x
        exact hdens x
    _ = K * (v : ℝ≥0∞) ^ (-(α - 1 / 2)) := by
        rw [lintegral_const_mul' _ _ (by finiteness), hscale, ← mul_assoc,
          ← ENNReal.rpow_add _ _ hv0 ENNReal.coe_ne_top, mul_comm]
        ring_nf
    _ ≤ _ := by gcongr; exact le_add_self

open scoped ENNReal in
/-- For variances `v ≤ V`, the mean of `max v |x| ^ (-α)` under the centred real Gaussian law of
variance `v` is at least a nonzero constant multiple of `v ^ (-(α - 1 / 2))`, and the constant
depends only on `V`. -/
theorem exists_mul_rpow_neg_le_lintegral_max_eNorm_rpow_neg_gaussianReal (V : ℝ≥0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ (α : ℝ), ∀ v ≤ V,
      c * (v : ℝ≥0∞) ^ (-(α - 1 / 2)) ≤ ∫⁻ x, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal 0 v := by
  set k : ℝ := 2 * (√(2 * π))⁻¹ * exp (-V / 2) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨ENNReal.ofReal k, (ENNReal.ofReal_pos.2 hk0).ne', fun α v hvV ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · -- at variance `0` the law is a unit mass at `0`, where the kernel is `0 ^ (-α)`
    rcases le_or_gt α 0 with hα | hα
    · simp [ENNReal.zero_rpow_of_pos (show 0 < 2⁻¹ - α by linarith)]
    · simp [ENNReal.zero_rpow_of_neg (neg_neg_of_pos hα)]
  have hv' : (0 : ℝ) < v := by positivity
  have hv0 : (v : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hv
  -- the kernel is `v ^ (-α)` on `[-v, v]`, an interval of mass of order `√v`
  have hmass : ENNReal.ofReal k * (v : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ gaussianReal 0 v (Icc (-v) v) := by
    have h := ofReal_mul_le_gaussianReal_Icc 0 0 v v
    simp only [zero_sub, sub_self, abs_zero, zero_add] at h
    refine le_trans ?_ h
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hv', ← ENNReal.ofReal_mul hk0.le,
      ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : exp (-V / 2) ≤ exp (-(v - 0) ^ 2 / (2 * v)) := by
      have : -((v : ℝ) - 0) ^ 2 / (2 * v) = -v / 2 := by field_simp; ring
      rw [this]
      gcongr
    calc k * √v = (√(2 * π) * √v)⁻¹ * exp (-V / 2) * (2 * v) := by
          rw [hk]
          field_simp
          rw [Real.sq_sqrt hv'.le]
      _ ≤ gaussianPDFReal 0 v v * (2 * v) := by
          rw [gaussianPDFReal, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
          gcongr
  calc ENNReal.ofReal k * (v : ℝ≥0∞) ^ (-(α - 1 / 2))
      = (v : ℝ≥0∞) ^ (-α) * (ENNReal.ofReal k * (v : ℝ≥0∞) ^ (1 / 2 : ℝ)) := by
        rw [mul_left_comm, ← ENNReal.rpow_add _ _ hv0 ENNReal.coe_ne_top]
        ring_nf
    _ ≤ (v : ℝ≥0∞) ^ (-α) * gaussianReal 0 v (Icc (-v) v) := by gcongr
    _ = ∫⁻ _ in Icc (-v : ℝ) v, (v : ℝ≥0∞) ^ (-α) ∂gaussianReal 0 v := by rw [setLIntegral_const]
    _ = ∫⁻ x in Icc (-v : ℝ) v, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal 0 v := by
        refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [max_eq_left]
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (abs_le.2 hx)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}

/-- The absolute centered moments of a real Gaussian random variable. -/
theorem integral_abs_sub_pow_gaussianReal (hX : HasLaw X (gaussianReal m v) P) (n : ℕ) :
    ∫ ω, |X ω - m| ^ n ∂P =
      (2 * (v : ℝ)) ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ |x - m| ^ n),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_abs_sub_pow_gaussianReal]

/-- The mean absolute deviation of a real Gaussian random variable. -/
theorem integral_abs_sub_gaussianReal (hX : HasLaw X (gaussianReal m v) P) :
    ∫ ω, |X ω - m| ∂P = √(2 * v / Real.pi) := by
  have hXm : HasLaw (fun ω ↦ X ω - m) (gaussianReal 0 v) P := by
    simpa only [sub_self] using ProbabilityTheory.gaussianReal_sub_const hX m
  rw [← Function.comp_def (f := abs), hXm.integral_comp (by fun_prop),
    TauCeti.Probability.integral_abs_gaussianReal]

/-- The even centered moments of a real Gaussian random variable. -/
theorem integral_sub_pow_two_mul_gaussianReal
    (hX : HasLaw X (gaussianReal m v) P) (n : ℕ) :
    ∫ ω, (X ω - m) ^ (2 * n) ∂P = (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x - m) ^ (2 * n)),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal]

/-- The even central moments of a real Gaussian random variable. -/
theorem centralMoment_two_mul_gaussianReal
    (hX : HasLaw X (gaussianReal m v) P) (n : ℕ) :
    centralMoment X (2 * n) P = (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ :=
  (TauCeti.centralMoment_eq_integral_sub_pow hX.integral_gaussianReal _).trans
    (hX.integral_sub_pow_two_mul_gaussianReal n)

/-- The second raw moment of a real Gaussian random variable. -/
theorem integral_sq_gaussianReal (hX : HasLaw X (gaussianReal m v) P) :
    ∫ ω, X ω ^ 2 ∂P = v + m ^ 2 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]

/-- The fourth centered moment of a real Gaussian random variable. -/
theorem integral_sub_pow_four_gaussianReal (hX : HasLaw X (gaussianReal m v) P) :
    ∫ ω, (X ω - m) ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x - m) ^ 4),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sub_pow_four_gaussianReal]

/-- The odd centered moments of a real Gaussian random variable vanish. -/
theorem integral_sub_pow_two_mul_add_one_gaussianReal
    (hX : HasLaw X (gaussianReal m v) P) (n : ℕ) :
    ∫ ω, (X ω - m) ^ (2 * n + 1) ∂P = 0 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x - m) ^ (2 * n + 1)),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal]

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The odd central moments of a real Gaussian random variable vanish. -/
@[simp]
theorem centralMoment_two_mul_add_one_gaussianReal
    (hX : HasGaussianLaw X P) (n : ℕ) : centralMoment X (2 * n + 1) P = 0 := by
  have hLaw := hX.hasLaw_gaussianReal
  exact (TauCeti.centralMoment_eq_integral_sub_pow hLaw.integral_gaussianReal _).trans
    (hLaw.integral_sub_pow_two_mul_add_one_gaussianReal n)

end ProbabilityTheory.HasGaussianLaw
