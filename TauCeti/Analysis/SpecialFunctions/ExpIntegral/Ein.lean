/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Series
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Series

/-!
# The exponential integral `E₁` and the complementary exponential integral `Ein`

The complementary exponential integral `Ein(z) = ∫₀^z (1 − e^{−t})/t dt` (DLMF 6.2.3) is an entire
function. The exponential integral `E₁`, the case `p = 1` of the generalized exponential integral
`TauCeti.expIntegralE`, is `E₁(z) = Ein(z) − ln z − γ` on the plane cut along the negative real
axis (DLMF 6.2.4), where `γ` is Euler's constant `Real.eulerMascheroniConstant`; so `Ein` carries
the single-valued part of `E₁` and `ln z` its branching.

## Main definitions

* `TauCeti.expIntegralEin z`: `Ein(z)`, as the integral `∫₀¹ (1 − e^{−zs})/s ds` along the
  segment from `0` to `z`.

## Main results

* `TauCeti.integral_one_sub_cexp_neg_mul_mul_cos_mul_div`:
  `∫₀¹ (1 − e^{−at} cos(bt))/t dt = (Ein(a + ib) + Ein(a − ib))/2`.
* `TauCeti.hasSum_expIntegralEin`: the power series `Ein(z) = ∑_{n ≥ 1} (−1)^{n−1} zⁿ/(n! n)`
  (DLMF 6.6.4).
* `TauCeti.differentiable_expIntegralEin`, `TauCeti.hasDerivAt_expIntegralEin`,
  `TauCeti.hasDerivAt_expIntegralEin_zero`: `Ein` is entire, with `Ein′(z) = (1 − e^{−z})/z` for
  `z ≠ 0` and `Ein′(0) = 1`.
* `TauCeti.expIntegralEin_conj`, `TauCeti.expIntegralEin_ofReal`,
  `TauCeti.ofReal_re_expIntegralEin`: `Ein(conj z)` is the conjugate of `Ein(z)`, and `Ein` is real
  on the real axis.
* `TauCeti.expIntegralE_one`: `E₁(z) = Ein(z) − ln z − γ` on `slitPlane` (DLMF 6.2.4).
* `TauCeti.expIntegralELog_one`: `E₁(e^w) = Ein(e^w) − w − γ` on the logarithmic plane
  (DLMF 6.4.1), with `TauCeti.expIntegralELog_one_add_pi_mul_I` and
  `TauCeti.expIntegralELog_one_sub_pi_mul_I` for `E₁(e^{w ± πi}) = Ein(−e^w) − w − γ ∓ πi`
  (DLMF 6.4.3). The monodromy DLMF 6.4.2 is
  `TauCeti.expIntegralELog_natCast_add_one_add_two_pi_mul_I` at `n = 0`.
* `TauCeti.tendsto_expIntegralEin_sub_log_atTop`: `Ein(x) − ln x → γ` as `x → +∞`.

## Implementation notes

The power series of `Ein` is obtained by integrating the exponential series term by term, and
DLMF 6.2.4 then follows from the series DLMF 8.19.8 of `E₁`
(`TauCeti.hasSum_mul_digamma_sub_log_sub_expIntegralE`), whose terms are the negatives of those
of `Ein`. DLMF 6.4.1 extends it from the strip `|Im w| < π` to all `w` by the identity theorem.

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(i), §6.4 and §6.6,
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §3.1, p. 40.
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (5.1.2) and (5.1.4)–(5.1.5), pp. 180–181.
* A. F. Nikiforov and V. B. Uvarov, *Special Functions of Mathematical Physics*, Birkhauser,
  1988, Ch. II, §11.4, (17), p. 101.

The statements of DLMF 6.2.4 and 6.4.1 follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/ExpIntegrals/AnalyticProperties.lean` and
`DLMF/ExpIntegrals/Continuation.lean`; there `Ein` is defined by its power series, and the proofs
here are for the integral definition.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology ComplexConjugate

namespace TauCeti

/-- The complementary exponential integral `Ein(z) = ∫₀^z (1 − e^{−t})/t dt` (DLMF 6.2.3), an
entire function. The integral is taken along the segment from `0` to `z`, written with the
parameter `s ∈ [0, 1]`; the integrand `(1 − e^{−zs})/s` has a removable singularity at `s = 0`. -/
def expIntegralEin (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (1 - cexp (-(z * s))) / s

/-- The defining formula DLMF 6.2.3. -/
theorem expIntegralEin_def (z : ℂ) :
    expIntegralEin z = ∫ s in (0 : ℝ)..1, (1 - cexp (-(z * s))) / s := (rfl)

/-- `Ein(0) = 0`. -/
@[simp]
theorem expIntegralEin_zero : expIntegralEin 0 = 0 := by
  simp only [expIntegralEin_def, zero_mul, neg_zero, Complex.exp_zero, sub_self, zero_div,
    intervalIntegral.integral_zero]

/-! ### The integrand -/

/-- The integrand of `Ein` is bounded on `[0, 1]`: `‖(1 − e^{−zs})/s‖ ≤ ‖z‖ e^{‖z‖}`. At `s = 0`
the left-hand side is the junk value `0`. -/
private theorem norm_one_sub_exp_neg_mul_div_le (z : ℂ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖(1 - cexp (-(z * s))) / s‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [Complex.ofReal_zero, div_zero, norm_zero]
    positivity
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(z * s)) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs, norm_sub_rev]
  have hzs : ‖z‖ * s ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) hs1
  calc ‖cexp (-(z * s)) - 1‖ ≤ ‖z‖ * s * Real.exp (‖z‖ * s) := h
    _ ≤ ‖z‖ * s * Real.exp ‖z‖ := by gcongr
    _ = ‖z‖ * Real.exp ‖z‖ * s := by ring

/-- The integrand of `Ein` is measurable. -/
private theorem measurable_one_sub_exp_neg_mul_div (z : ℂ) :
    Measurable fun s : ℝ ↦ (1 - cexp (-(z * s))) / (s : ℂ) :=
  (measurable_const.sub (Complex.measurable_exp.comp
    (measurable_const.mul Complex.measurable_ofReal).neg)).div Complex.measurable_ofReal

/-- The integrand of `Ein` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_exp_neg_mul_div (z : ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - cexp (-(z * s))) / (s : ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := ‖z‖ * Real.exp ‖z‖) (by simp)
    (measurable_one_sub_exp_neg_mul_div z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact norm_one_sub_exp_neg_mul_div_le z hs.1.le hs.2

/-- A linear combination of two `Ein` integrands integrates to the same combination of values of
`Ein`. -/
theorem integral_add_expIntegralEin (a b c d : ℂ) :
    ∫ s in (0 : ℝ)..1, (c * ((1 - cexp (-(a * s))) / s) + d * ((1 - cexp (-(b * s))) / s)) =
      c * expIntegralEin a + d * expIntegralEin b := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_one_sub_exp_neg_mul_div a).const_mul c)
    ((intervalIntegrable_one_sub_exp_neg_mul_div b).const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, expIntegralEin_def,
    expIntegralEin_def]

/-- `e^{−(a + ib)t} = e^{−at} (cos(bt) − i sin(bt))`. -/
theorem cexp_neg_add_mul_I_mul (a b t : ℂ) :
    cexp (-((a + b * I) * t)) =
      cexp (-(a * t)) * (Complex.cos (b * t) - Complex.sin (b * t) * I) := by
  rw [show -((a + b * I) * t) = -(a * t) + -(b * t) * I by ring, Complex.exp_add_mul_I,
    Complex.cos_neg, Complex.sin_neg, neg_mul, ← sub_eq_add_neg]

/-- `e^{−(a − ib)t} = e^{−at} (cos(bt) + i sin(bt))`. -/
theorem cexp_neg_sub_mul_I_mul (a b t : ℂ) :
    cexp (-((a - b * I) * t)) =
      cexp (-(a * t)) * (Complex.cos (b * t) + Complex.sin (b * t) * I) := by
  rw [show -((a - b * I) * t) = -(a * t) + b * t * I by ring, Complex.exp_add_mul_I]

/-- `(1 − e^{−at} cos(bt))/t` is the half-sum of the integrands of `Ein(a + ib)` and
`Ein(a − ib)`. -/
private theorem one_sub_cexp_neg_mul_mul_cos_mul_div (a b t : ℂ) :
    (1 - cexp (-(a * t)) * Complex.cos (b * t)) / t =
      2⁻¹ * ((1 - cexp (-((a + b * I) * t))) / t) +
        2⁻¹ * ((1 - cexp (-((a - b * I) * t))) / t) := by
  rw [cexp_neg_add_mul_I_mul, cexp_neg_sub_mul_I_mul]
  ring

/-- `t ↦ (1 − e^{−at} cos(bt))/t` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_cexp_neg_mul_mul_cos_mul_div (a b : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - cexp (-(a * t)) * Complex.cos (b * t)) / (t : ℂ))
      volume 0 1 := by
  simp only [one_sub_cexp_neg_mul_mul_cos_mul_div]
  exact ((intervalIntegrable_one_sub_exp_neg_mul_div _).const_mul _).add
    ((intervalIntegrable_one_sub_exp_neg_mul_div _).const_mul _)

/-- `∫₀¹ (1 − e^{−at} cos(bt))/t dt = (Ein(a + ib) + Ein(a − ib))/2`. -/
theorem integral_one_sub_cexp_neg_mul_mul_cos_mul_div (a b : ℂ) :
    ∫ t in (0 : ℝ)..1, (1 - cexp (-(a * t)) * Complex.cos (b * t)) / t =
      (expIntegralEin (a + b * I) + expIntegralEin (a - b * I)) / 2 := by
  simp only [one_sub_cexp_neg_mul_mul_cos_mul_div]
  rw [integral_add_expIntegralEin]
  ring

/-! ### The power series -/

/-- **DLMF 6.6.4**: `Ein(z) = ∑_{n ≥ 1} (−1)^{n−1} zⁿ/(n! n)` for every `z`, written with
`n = k + 1`. -/
theorem hasSum_expIntegralEin (z : ℂ) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * z ^ (k + 1) / ((k + 1)! * (k + 1))) (expIntegralEin z) := by
  have hint (k : ℕ) : ∫ s in (0 : ℝ)..1, (-1) ^ k * z ^ (k + 1) / (k + 1)! * (s : ℂ) ^ k =
      (-1) ^ k * z ^ (k + 1) / ((k + 1)! * (k + 1)) := by
    have h : ∫ s in (0 : ℝ)..1, ((s ^ k : ℝ) : ℂ) = ((k : ℂ) + 1)⁻¹ := by
      rw [intervalIntegral.integral_ofReal, integral_pow]
      simp
    simp only [Complex.ofReal_pow] at h
    rw [intervalIntegral.integral_const_mul, h, ← div_eq_mul_inv, div_div]
  simp only [← hint]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ ‖z‖ ^ (k + 1) / (k + 1)!) (fun k ↦ by fun_prop) (fun k ↦ ?_)
    (ae_of_all _ fun _ _ ↦ (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ‖z‖))
    intervalIntegrable_const ?_
  · filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1.le hs.2)
  · filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
    convert (Complex.hasSum_exp_sub_one (-(z * s))).mul_left (-(s : ℂ)⁻¹) using 1
    · funext k
      field_simp
      ring
    · field_simp
      ring

/-! ### The derivative -/

/-- `Ein′(z) = ∫₀¹ e^{−zs} ds` for every `z`, by differentiation under the integral sign. -/
private theorem hasDerivAt_expIntegralEin_integral (z : ℂ) :
    HasDerivAt expIntegralEin (∫ s in (0 : ℝ)..1, cexp (-(z * s))) z := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (s : ℝ) ↦ (1 - cexp (-(w * s))) / (s : ℂ)) (F' := fun w (s : ℝ) ↦ cexp (-(w * s)))
    (bound := fun _ ↦ Real.exp (‖z‖ + 1)) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w ↦ (measurable_one_sub_exp_neg_mul_div w).aestronglyMeasurable)
    (intervalIntegrable_one_sub_exp_neg_mul_div z) (by fun_prop) ?_ intervalIntegrable_const
    ?_).2
  · filter_upwards with s hs w hw
    rw [uIoc_of_le zero_le_one] at hs
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have h := norm_sub_norm_le w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    calc (-(w * s)).re ≤ ‖-(w * s)‖ := Complex.re_le_norm _
      _ = ‖w‖ * s := by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      _ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg w) hs.2
      _ ≤ ‖z‖ + 1 := hw'
  · filter_upwards with s hs w _
    rw [uIoc_of_le zero_le_one] at hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
    have h := (((hasDerivAt_mul_const (x := w) (s : ℂ)).neg.cexp).const_sub 1).div_const (s : ℂ)
    simp only [Pi.neg_apply] at h
    convert h using 1
    field_simp

/-- `Ein′(z) = (1 − e^{−z})/z` for `z ≠ 0`. -/
theorem hasDerivAt_expIntegralEin {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt expIntegralEin ((1 - cexp (-z)) / z) z := by
  have h := integral_exp_mul_complex (a := 0) (b := 1) (neg_ne_zero.2 hz)
  simp only [neg_mul, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h
  convert hasDerivAt_expIntegralEin_integral z using 1
  rw [h, ← neg_div_neg_eq, neg_sub]

/-- `Ein′(0) = 1`. -/
theorem hasDerivAt_expIntegralEin_zero : HasDerivAt expIntegralEin 1 0 := by
  convert hasDerivAt_expIntegralEin_integral 0 using 1
  simp only [zero_mul, neg_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
    one_smul]

/-- `Ein(cz)` has derivative `(1 − e^{−cz})/z` at `z ≠ 0`. -/
theorem hasDerivAt_expIntegralEin_mul (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun z ↦ expIntegralEin (c * z)) ((1 - cexp (-(c * z))) / z) z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hasDerivAt_const z (expIntegralEin 0)
  refine ((hasDerivAt_expIntegralEin (mul_ne_zero hc hz)).comp z
    (hasDerivAt_const_mul c)).congr_deriv ?_
  field_simp

/-- `Ein(cz)` has derivative `c` at `0`. -/
theorem hasDerivAt_expIntegralEin_mul_zero (c : ℂ) :
    HasDerivAt (fun z ↦ expIntegralEin (c * z)) c 0 := by
  have h := hasDerivAt_expIntegralEin_zero
  rw [← mul_zero c] at h
  exact (h.comp (0 : ℂ) (hasDerivAt_const_mul c)).congr_deriv (one_mul c)

/-- `Ein′(z) = (1 − e^{−z})/z` for `z ≠ 0`. -/
@[simp]
theorem deriv_expIntegralEin {z : ℂ} (hz : z ≠ 0) :
    deriv expIntegralEin z = (1 - cexp (-z)) / z :=
  (hasDerivAt_expIntegralEin hz).deriv

/-- `Ein′(0) = 1`. -/
@[simp]
theorem deriv_expIntegralEin_zero : deriv expIntegralEin 0 = 1 :=
  hasDerivAt_expIntegralEin_zero.deriv

/-- `Ein` is entire. -/
theorem differentiable_expIntegralEin : Differentiable ℂ expIntegralEin := fun z ↦
  (hasDerivAt_expIntegralEin_integral z).differentiableAt

/-! ### Conjugation and real arguments -/

/-- `Ein(conj z)` is the conjugate of `Ein(z)`. -/
theorem expIntegralEin_conj (z : ℂ) : expIntegralEin (conj z) = conj (expIntegralEin z) := by
  simp only [expIntegralEin_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, map_sub, map_one, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]

/-- On the real axis `Ein` is the real integral `∫₀¹ (1 − e^{−xs})/s ds`. -/
theorem expIntegralEin_ofReal (x : ℝ) :
    expIntegralEin x = ((∫ s in (0 : ℝ)..1, (1 - Real.exp (-(x * s))) / s : ℝ) : ℂ) := by
  rw [expIntegralEin_def, ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_mul]

/-- `Ein` is real on the real axis. -/
@[simp]
theorem expIntegralEin_ofReal_im (x : ℝ) : (expIntegralEin x).im = 0 := by
  rw [expIntegralEin_ofReal, Complex.ofReal_im]

/-- `Ein(x)` is the real number `(Ein(x)).re` for real `x`. -/
theorem ofReal_re_expIntegralEin (x : ℝ) : ((expIntegralEin x).re : ℂ) = expIntegralEin x := by
  rw [expIntegralEin_ofReal, Complex.ofReal_re]

/-! ### The exponential integral `E₁` -/

/-- **DLMF 6.2.4**: `E₁(z) = Ein(z) − ln z − γ` on `slitPlane`, with the principal logarithm and
Euler's constant `γ`. -/
theorem expIntegralE_one {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE 1 z = expIntegralEin z - log z - Real.eulerMascheroniConstant := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_mul_digamma_sub_log_sub_expIntegralE 0 hz)
  have h' : HasSum (fun k : ℕ ↦ (-z) ^ (k + 1) / ((k + 1)! * (((k + 1 : ℕ) : ℂ) - (0 : ℕ))))
      (-expIntegralEin z) := by
    convert (hasSum_expIntegralEin z).neg using 1
    funext k
    push_cast
    rw [sub_zero]
    ring
  have key := h.unique h'
  simp only [Nat.cast_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, digamma_one, Finset.range_one, Finset.sum_singleton, sub_zero, mul_zero, div_zero]
    at key
  linear_combination -key

/-! ### `E₁` on the logarithmic plane -/

/-- **DLMF 6.4.1**: `E₁(e^w) = Ein(e^w) − w − γ` for every `w`, the continuation of DLMF 6.2.4 to
the logarithmic plane. -/
theorem expIntegralELog_one (w : ℂ) :
    expIntegralELog 1 w = expIntegralEin (cexp w) - w - Real.eulerMascheroniConstant := by
  have hf : AnalyticOnNhd ℂ (expIntegralELog 1) univ :=
    (differentiable_expIntegralELog 1).differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ
      (fun w ↦ expIntegralEin (cexp w) - w - Real.eulerMascheroniConstant) univ :=
    (((differentiable_expIntegralEin.comp Complex.differentiable_exp).sub
      differentiable_id).sub_const _).differentiableOn.analyticOnNhd isOpen_univ
  -- the two sides agree on the strip `|Im w| < π`, which `exp` maps into `slitPlane`
  have hopen : IsOpen {w : ℂ | -π < w.im ∧ w.im < π} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have h0 : (0 : ℂ) ∈ {w : ℂ | -π < w.im ∧ w.im < π} := by
    simp only [mem_ofPred_eq, Complex.zero_im, neg_lt_zero, Real.pi_pos, and_self]
  have hev : expIntegralELog 1 =ᶠ[𝓝 0]
      fun w ↦ expIntegralEin (cexp w) - w - Real.eulerMascheroniConstant := by
    filter_upwards [hopen.mem_nhds h0] with w hw
    have hlog : log (cexp w) = w := Complex.log_exp hw.1 hw.2.le
    have hs : cexp w ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [← Complex.log_im, hlog]; exact hw.2.ne, Complex.exp_ne_zero w⟩
    have h := expIntegralE_one hs
    rw [hlog] at h
    rw [← h, ← expIntegralELog_log 1 hs, hlog]
  exact congrFun (hf.eq_of_eventuallyEq hg hev) w

/-- **DLMF 6.4.1** at `w = log z`: for `z ≠ 0`, `E₁(e^{log z}) = Ein(z) − log z − γ`. For
`z ∈ slitPlane` this is DLMF 6.2.4; for `z` on the negative real axis it is the value of the
continuation of `E₁` at argument `π`. -/
theorem expIntegralELog_one_log {z : ℂ} (hz : z ≠ 0) :
    expIntegralELog 1 (log z) = expIntegralEin z - log z - Real.eulerMascheroniConstant := by
  rw [expIntegralELog_one, Complex.exp_log hz]

/-- **DLMF 6.4.3**, upper sign: `E₁(e^{w + πi}) = Ein(−e^w) − w − γ − πi`. -/
theorem expIntegralELog_one_add_pi_mul_I (w : ℂ) :
    expIntegralELog 1 (w + π * I) =
      expIntegralEin (-cexp w) - w - Real.eulerMascheroniConstant - π * I := by
  rw [expIntegralELog_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  ring

/-- **DLMF 6.4.3**, lower sign: `E₁(e^{w − πi}) = Ein(−e^w) − w − γ + πi`. -/
theorem expIntegralELog_one_sub_pi_mul_I (w : ℂ) :
    expIntegralELog 1 (w - π * I) =
      expIntegralEin (-cexp w) - w - Real.eulerMascheroniConstant + π * I := by
  rw [expIntegralELog_one, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  ring

/-! ### Limits at `+∞` -/

/-- `Ein(x) − ln x → γ` as `x → +∞` along the real axis. -/
theorem tendsto_expIntegralEin_sub_log_atTop :
    Tendsto (fun x : ℝ ↦ expIntegralEin x - Real.log x) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  have h := tendsto_expIntegralE_one_atTop.add_const (Real.eulerMascheroniConstant : ℂ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [expIntegralE_one (Complex.ofReal_mem_slitPlane.2 hx), Complex.ofReal_log hx.le]
  ring

end TauCeti
