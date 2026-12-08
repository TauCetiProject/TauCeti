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

* `TauCeti.hasSum_expIntegralEin`: the power series `Ein(z) = ∑_{n ≥ 1} (−1)^{n−1} zⁿ/(n! n)`
  (DLMF 6.6.4).
* `TauCeti.differentiable_expIntegralEin`, `TauCeti.hasDerivAt_expIntegralEin`,
  `TauCeti.hasDerivAt_expIntegralEin_zero`: `Ein` is entire, with `Ein′(z) = (1 − e^{−z})/z` for
  `z ≠ 0` and `Ein′(0) = 1`.
* `TauCeti.expIntegralEin_conj`, `TauCeti.expIntegralEin_ofReal`: `Ein(conj z)` is the conjugate of
  `Ein(z)`, and `Ein` is real on the real axis.
* `TauCeti.expIntegralE_one_eq_integral`, `TauCeti.expIntegralE_one_eq_exp_neg_mul_integral`,
  `TauCeti.expIntegralE_one_ofReal`: `E₁(z) = ∫_z^∞ e^{−t}/t dt` along the horizontal ray
  (DLMF 6.2.1), `E₁(z) = e^{−z} ∫₀^∞ e^{−t}/(t + z) dt` (DLMF 6.2.2), and
  `E₁(x) = ∫_x^∞ e^{−t}/t dt` on the real axis.
* `TauCeti.hasDerivAt_expIntegralE_one`, `TauCeti.expIntegralE_one_conj`: `E₁′(z) = −e^{−z}/z` on
  `slitPlane`, and `E₁(conj z)` is the conjugate of `E₁(z)`.
* `TauCeti.expIntegralE_one`: `E₁(z) = Ein(z) − ln z − γ` on `slitPlane` (DLMF 6.2.4).
* `TauCeti.expIntegralELog_one`: `E₁(e^w) = Ein(e^w) − w − γ` on the logarithmic plane
  (DLMF 6.4.1), with `TauCeti.expIntegralELog_one_add_pi_mul_I` and
  `TauCeti.expIntegralELog_one_sub_pi_mul_I` for `E₁(e^{w ± πi}) = Ein(−e^w) − w − γ ∓ πi`
  (DLMF 6.4.3). The monodromy DLMF 6.4.2 is `TauCeti.expIntegralELog_one_add_two_pi_mul_I`.
* `TauCeti.tendsto_expIntegralE_one_atTop`, `TauCeti.tendsto_expIntegralEin_sub_log_atTop`:
  `E₁(x) → 0` and `Ein(x) − ln x → γ` as `x → +∞`.

## Implementation notes

The power series of `Ein` is obtained by integrating the exponential series term by term, and
DLMF 6.2.4 then follows from the series DLMF 8.19.8 of `E₁`
(`TauCeti.hasSum_mul_digamma_sub_log_sub_expIntegralE`), whose terms are the negatives of those
of `Ein`. DLMF 6.4.1 extends it from the strip `|Im w| < π` to all `w` by the identity theorem.
The integral representations of `E₁` hold for every `z`, as identities between Bochner integrals;
for `z` on the closed negative real axis these are junk values.

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(i), §6.4 and §6.6,
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §3.1, p. 40.
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (5.1.2) and (5.1.4)–(5.1.5), pp. 180–181.
* A. F. Nikiforov and V. B. Uvarov, *Special Functions of Mathematical Physics*, Birkhauser,
  1988, Ch. II, §11.4, (17), p. 101.

The statements of DLMF 6.2.1, 6.2.2, 6.2.4 and 6.4.1 follow B. Braams, `lean-DLMF`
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
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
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

/-- `Ein′(z) = (1 − e^{−z})/z` for `z ≠ 0`. -/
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

/-! ### The exponential integral `E₁` -/

/-- **DLMF 6.2.1**: `E₁(z) = ∫_z^∞ e^{−t}/t dt`, the integral taken along the horizontal ray
`z + t`, `t > 0`. This holds for every `z`; the integral converges absolutely for
`z ∈ slitPlane`. -/
theorem expIntegralE_one_eq_integral (z : ℂ) :
    expIntegralE 1 z = ∫ t in Ioi (0 : ℝ), cexp (-(z + t)) / (z + t) := by
  rw [expIntegralE_eq_cpow_mul_integral, sub_self, cpow_zero, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cpow_neg_one, inv_mul_eq_div]

/-- **DLMF 6.2.2** (equivalently 2.5.49): `E₁(z) = e^{−z} ∫₀^∞ e^{−t}/(t + z) dt`. This holds for
every `z`; the integral converges absolutely for `z ∈ slitPlane`. -/
theorem expIntegralE_one_eq_exp_neg_mul_integral (z : ℂ) :
    expIntegralE 1 z = cexp (-z) * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) / (t + z) := by
  rw [expIntegralE_one_eq_integral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [neg_add, Complex.exp_add, add_comm z, mul_div_assoc]

/-- On the real axis `E₁(x) = ∫_x^∞ e^{−t}/t dt`, a real integral. The identity also holds at the
junk values of both sides; the integral converges for `x > 0`. -/
theorem expIntegralE_one_ofReal (x : ℝ) :
    expIntegralE 1 x = ((∫ t in Ioi x, Real.exp (-t) / t : ℝ) : ℂ) := by
  rw [expIntegralE_ofReal, sub_self, cpow_zero, one_mul, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cpow_neg_one, inv_mul_eq_div, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg]

/-- `E₁′(z) = −e^{−z}/z` on `slitPlane`. -/
theorem hasDerivAt_expIntegralE_one {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (expIntegralE 1) (-cexp (-z) / z) z := by
  have h := hasDerivAt_expIntegralE 1 hz
  rwa [sub_self, expIntegralE_zero_left, ← neg_div] at h

/-- `E₁(conj z)` is the conjugate of `E₁(z)`. Off `slitPlane` both sides are junk values. -/
theorem expIntegralE_one_conj (z : ℂ) : expIntegralE 1 (conj z) = conj (expIntegralE 1 z) := by
  simp only [expIntegralE_one_eq_integral, ← integral_conj, map_div₀, ← Complex.exp_conj, map_neg,
    map_add, Complex.conj_ofReal]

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

/-- `E₁(x) → 0` as `x → +∞` along the real axis. -/
theorem tendsto_expIntegralE_one_atTop :
    Tendsto (fun x : ℝ ↦ expIntegralE 1 x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [expIntegralE_one_ofReal, Complex.norm_real, ← integral_exp_neg_Ioi x]
  refine norm_integral_le_of_norm_le (integrableOn_exp_neg_Ioi x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := hx.trans (le_of_lt ht)
  rw [norm_div, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by linarith)]
  exact div_le_self (Real.exp_pos _).le ht1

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
