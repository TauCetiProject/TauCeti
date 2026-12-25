/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Periodic
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The trapezoidal rule for analytic periodic integrands

Let `f : ℂ → ℂ` be holomorphic on the strip `|Im z| < a`, `a > 0`, with `f (z + 2π) = f z` and
`‖f z‖ ≤ M` there. The `N`-point trapezoidal rule `(2π/N) ∑_{j<N} f(2πj/N)` for `∫_0^{2π} f`,
`N ≥ 1`, then has error at most `4πM/(e^{aN} - 1)`: it converges geometrically in `N`
(`TauCeti.norm_trapezoid_sub_integral_le_of_strip`). For a periodic integrand the rule has the
same value as the composite trapezoidal rule on `[0, 2π]` with `N` subintervals, since the two
endpoint values agree (`TauCeti.periodicTrapezoid_eq_trapezoidal_integral` for real functions).

The proof compares Fourier coefficients. For every `0 < δ < a`, Cauchy's theorem on a rectangle
moves the coefficient integrals to the lines `Im z = ±δ`, so the `n`-th Fourier coefficient `cₙ`
of `f` on `[0, 2π]` has norm at most `M e^{-|n|δ}`
(`TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`). These coefficients are summable, and
by aliasing (`TauCeti.hasSum_sampleDFT_and_norm_sub_le`) the rule is `2π ∑_{l ∈ ℤ} c_{lN}`, while
the integral is `2π c₀`. The error is therefore at most
`2π ∑_{l ≠ 0} M e^{-|l|Nδ} = 4πM/(e^{δN} - 1)`, and letting `δ` tend to `a` gives the bound.

For each fixed `N ≥ 1`, the rule gives `4π` for `2 cos (N z)` while the integral is zero.
Its strip supremum norm is `2 cosh (a N)`, so the ratio of the bound to the error tends to one
as `a → ∞`. Thus no smaller constant works uniformly in the strip width.

## Main results

* `TauCeti.norm_trapezoid_sub_integral_le_of_strip`: the geometric error bound.
* `TauCeti.isLeast_trapezoid_strip_constant` gives the sharp constant for each `N ≥ 1`.
* `TauCeti.norm_trapezoid_sub_integral_one_div_sub_cos_le` applies the estimate
  to `1 / (c - cos z)` for `a > 0` with `cosh a < ‖c‖`.

## References

* L. N. Trefethen and J. A. C. Weideman, *The exponentially convergent trapezoidal rule*,
  SIAM Review 56 (2014), 385–458, Theorem 3.2 and equations (3.17) and (3.18), pp. 396–397,
  and the sharpness example following Theorem 2.2.
-/

public section

open Complex Real Filter Set Topology

namespace TauCeti

/-- The Fourier coefficients on `[0, 2π]` of a `2π`-periodic function holomorphic and bounded by
`M` on the strip `|Im z| < a` satisfy `‖cₙ‖ ≤ M e^{-|n|δ}` for every `0 ≤ δ < a`. -/
private lemma norm_fourierCoeffOn_le_of_strip {f : ℂ → ℂ} {a M δ : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im| < a})
    (hper : ∀ z : ℂ, |z.im| < a → f (z + 2 * π) = f z)
    (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) (hδ : 0 ≤ δ) (hδa : δ < a) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f t) n‖ ≤
      M * Real.exp (-(|(n : ℝ)| * δ)) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hsub : {z : ℂ | |z.im| ≤ δ} ⊆ {z | |z.im| < a} := fun z hz ↦ lt_of_le_of_lt hz hδa
  have hp : Function.Periodic (fun t : ℝ ↦ f t) (2 * π) := fun t ↦ by
    simpa using hper t (by simpa using hδ.trans_lt hδa)
  have h := norm_fourierCoeff_le_of_differentiableOn_strip (T := 2 * π) (f := hp.lift) hδ
    (fun x ↦ hp.lift_coe x) (fun z hz ↦ by exact_mod_cast hper z (hsub hz)) (hf.mono hsub)
    (fun z hz ↦ hM z (hsub hz)) n
  rw [fourierCoeff_eq_fourierCoeffOn 0] at h
  simp only [Function.Periodic.lift_coe, zero_add] at h
  have hexp : 2 * π * |(n : ℝ)| * δ / (2 * π) = |(n : ℝ)| * δ := by field_simp
  rwa [hexp] at h

/-- The `N`-point trapezoidal rule minus the integral over `[0, 2π]` is `2π` times the
difference of the trapezoidal value `sampleDFT N f 0` and the Fourier coefficient `c₀` of `f`. -/
private lemma trapezoid_sub_integral_eq (f : ℝ → ℂ) (N : ℕ) [NeZero N] :
    periodicTrapezoid f N - ∫ x in (0 : ℝ)..2 * π, f x =
      2 * π * (sampleDFT N f 0 - AddCircle.fourierCoeffOn Real.two_pi_pos f 0) := by
  have hint : ∫ x in (0 : ℝ)..2 * π, f x =
      2 * π * AddCircle.fourierCoeffOn Real.two_pi_pos f 0 := by
    simp only [AddCircle.fourierCoeffOn_eq_integral, neg_zero, AddCircle.fourier_zero,
      one_smul, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  rw [periodicTrapezoid_eq_two_pi_mul_sampleDFT, hint, mul_sub]

/-- The trapezoidal error bound at contour height `δ` above or below the real axis.
The condition `δ < a` keeps both contours inside the strip, and `0 < δ` gives geometric decay
of the Fourier coefficients. -/
private lemma norm_trapezoid_sub_integral_le_of_lt {f : ℂ → ℂ} {a M δ : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im| < a})
    (hper : ∀ z : ℂ, |z.im| < a → f (z + 2 * π) = f z)
    (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) (hδ : 0 < δ) (hδa : δ < a) {N : ℕ} (hN : 0 < N) :
    ‖periodicTrapezoid (fun x : ℝ ↦ f x) N - ∫ x in (0 : ℝ)..2 * π, f x‖ ≤
      4 * π * M / (Real.exp (δ * N) - 1) := by
  have : NeZero N := ⟨hN.ne'⟩
  set c := AddCircle.fourierCoeffOn Real.two_pi_pos fun t : ℝ ↦ f t
  have hc := norm_fourierCoeffOn_le_of_strip hf hper hM hδ.le hδa
  have hexp (k : ℤ) : Real.exp (-(|(k : ℝ)| * δ)) = Real.exp (-δ) ^ k.natAbs := by
    rw [← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs, mul_neg]
  have hr0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ)
  have hs : Summable fun n ↦ ‖c n‖ :=
    ((summable_pow_natAbs hr0 hr1).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ (hc n).trans_eq (by rw [hexp])
  have hcont : ContinuousOn (fun t : ℝ ↦ f t) (Icc 0 (2 * π)) :=
    hf.continuousOn.comp continuous_ofReal.continuousOn fun t _ ↦ by
      simpa using hδ.trans hδa
  -- The rule minus `2π c₀` is `2π` times the sum of the aliases `c_{lN}`, `l ≠ 0`.
  have herr :=
    hasSum_ite_sub_hasSum (hasSum_sampleDFT_and_norm_sub_le (N := N) _ hcont hs 0).1 0
  set ρ := Real.exp (-δ) ^ N with hρ
  have hρ0 : 0 < ρ := pow_pos (Real.exp_pos _) N
  have hρ1 : ρ < 1 := pow_lt_one₀ hr0 hr1 hN.ne'
  have hg := (hasSum_ite_sub_hasSum (summable_pow_natAbs hρ0.le hρ1).hasSum 0).summable.hasSum
  have hbound := herr.norm_le_of_bounded (hg.mul_left M) fun l ↦ by
    split_ifs with hl
    · simp
    · refine (hc _).trans_eq ?_
      rw [hexp, zero_add, Int.natAbs_mul, Int.natAbs_natCast, pow_mul']
  rw [trapezoid_sub_integral_eq, norm_mul]
  simp only [zero_mul, add_zero, tsum_ite_eq_zero_pow_natAbs hρ0.le hρ1] at hbound
  calc _ ≤ ‖(2 * π : ℂ)‖ * (M * (2 * (ρ * (1 - ρ)⁻¹))) := by gcongr
    _ = 4 * π * M / (Real.exp (δ * N) - 1) := by
      have hE : Real.exp (δ * N) = ρ⁻¹ := by
        rw [hρ, ← Real.exp_natCast_mul, ← Real.exp_neg, mul_neg, neg_neg, mul_comm]
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        hE, ← one_div ρ, div_sub_one hρ0.ne', div_div_eq_mul_div]
      ring

/-- **The trapezoidal rule for analytic periodic integrands.** If `f : ℂ → ℂ` is holomorphic and
bounded by `M` on the strip `|Im z| < a`, `a > 0`, and `2π`-periodic on `ℝ`, then for `N ≥ 1` the
`N`-point trapezoidal rule `(2π/N) ∑_{j<N} f(2πj/N)` approximates `∫_0^{2π} f` with error at most
`4πM/(e^{aN} - 1)`. -/
theorem norm_trapezoid_sub_integral_le_of_strip {f : ℂ → ℂ} {a M : ℝ} (ha : 0 < a)
    (hf : DifferentiableOn ℂ f {z | |z.im| < a}) (hper : ∀ x : ℝ, f (x + 2 * π) = f x)
    (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) {N : ℕ} (hN : 0 < N) :
    ‖periodicTrapezoid (fun x : ℝ ↦ f x) N - ∫ x in (0 : ℝ)..2 * π, f x‖ ≤
      4 * π * M / (Real.exp (a * N) - 1) := by
  -- By the identity theorem, `f` is `2π`-periodic on the whole strip.
  have hper' (z : ℂ) (hz : |z.im| < a) : f (z + 2 * π) = f z := by
    exact_mod_cast hf.apply_add_eq_of_ofReal_add_eq (T := 2 * π) (isOpen_setOf_abs_im_lt a)
      (convex_setOf_abs_im_lt a).isPreconnected (fun w hw ↦ by simpa using hw) (t₀ := 0)
      (by simpa using ha) (by exact_mod_cast hper) hz
  -- The bound holds with `δ ∈ (0, a)` in place of `a`, and it is continuous in `δ` at `a`.
  have hne : Real.exp (a * N) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))).ne'
  have hden : ContinuousAt (fun δ : ℝ ↦ Real.exp (δ * N) - 1) a := by fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ 4 * π * M / (Real.exp (δ * N) - 1)) (𝓝[<] a)
      (𝓝 (4 * π * M / (Real.exp (a * N) - 1))) :=
    ((continuousAt_const.div hden hne).tendsto).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT ha) fun δ hδ ↦
    norm_trapezoid_sub_integral_le_of_lt hf hper' hM hδ.1 hδ.2 hN)

/-- For each `N ≥ 1`, the least constant `c` bounding the error of the `N`-node periodic
trapezoidal rule on `[0, 2π]` by `c M / (exp (a N) - 1)` is `4π`. The bound ranges over
all `a > 0` and functions holomorphic and bounded by `M` on `|Im z| < a` that are
`2π`-periodic on the real axis. -/
theorem isLeast_trapezoid_strip_constant {N : ℕ} (hN : 0 < N) :
    IsLeast {c : ℝ | ∀ {f : ℂ → ℂ} {a M : ℝ}, 0 < a →
      DifferentiableOn ℂ f {z | |z.im| < a} → (∀ x : ℝ, f (x + 2 * π) = f x) →
      (∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) →
      ‖periodicTrapezoid (fun x : ℝ ↦ f x) N - ∫ x in (0 : ℝ)..2 * π, f x‖ ≤
        c * M / (Real.exp (a * N) - 1)}
      (4 * π) := by
  constructor
  · intro f a M ha hf hp hM
    exact norm_trapezoid_sub_integral_le_of_strip ha hf hp hM hN
  intro c h
  rw [mem_ofPred_eq] at h
  -- For the cosine mode the proposed bound tends to c, while the error is always 4π.
  have ht : Tendsto (fun a : ℝ ↦ a * N) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  have hc := (Real.tendsto_two_mul_cosh_div_exp_sub_one_atTop.comp ht).const_mul c
  rw [mul_one] at hc
  refine ge_of_tendsto hc ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hsup : IsLUB ((fun z : ℂ ↦ ‖2 * Complex.cos (N * z)‖) '' {z | |z.im| < a})
      (2 * Real.cosh (a * N)) := by
    simpa only [image_image, norm_mul, Complex.norm_two, ofReal_natCast] using
      (Real.isLUB_norm_cos_mul_strip N ha).mul_left zero_le_two
  have hb := h (f := fun z ↦ 2 * Complex.cos (N * z)) ha (by fun_prop)
    (fun x ↦ by rw [mul_add, Complex.cos_add_nat_mul_two_pi])
    (fun z hz ↦ hsup.1 (mem_image_of_mem _ hz))
  have hint := integral_zero_two_pi_complex_cos_int_mul (Nat.cast_ne_zero.mpr hN.ne' : (N : ℤ) ≠ 0)
  rw [Int.cast_natCast] at hint
  have hrule := (LinearMap.mulLeft ℝ (2 : ℂ)).periodicTrapezoid_comp_comm
    (fun x : ℝ ↦ Complex.cos (N * x)) N
  simp only [LinearMap.mulLeft_apply, periodicTrapezoid_cos_natCast_mul hN] at hrule
  rw [hrule, intervalIntegral.integral_const_mul, hint, mul_zero, sub_zero, ← mul_assoc, norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le, show ‖(2 * 2 : ℂ)‖ = 4 by norm_num] at hb
  simpa only [Function.comp_apply, ← mul_div_assoc] using hb

/-- For `a > 0` with `cosh a < ‖c‖` and `N ≥ 1`, the `N`-node periodic trapezoidal rule
approximates `∫_0^{2π} 1 / (c - cos x) dx` with error at most
`4π / ((‖c‖ - cosh a) (exp (a N) - 1))`. -/
theorem norm_trapezoid_sub_integral_one_div_sub_cos_le {c : ℂ} {a : ℝ} (ha : 0 < a)
    (hc : Real.cosh a < ‖c‖) {N : ℕ} (hN : 0 < N) :
    ‖periodicTrapezoid (fun x : ℝ ↦ 1 / (c - Complex.cos x)) N -
      ∫ x in (0 : ℝ)..2 * π, 1 / (c - Complex.cos x)‖ ≤
      4 * π * (1 / (‖c‖ - Real.cosh a)) / (Real.exp (a * N) - 1) :=
  norm_trapezoid_sub_integral_le_of_strip ha
    ((Complex.differentiableOn_one_div_sub_cos hc).mono fun z (hz : |z.im| < a) ↦ hz.le)
    (by simp [Complex.cos_add_two_pi])
    (fun _ hz ↦ Complex.norm_one_div_sub_cos_le hc hz.le) hN

end TauCeti
