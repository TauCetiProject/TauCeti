/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Basic.Complex.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Integrability, interval and half-line integrals with a complex exponential kernel

This file collects general integrability, interval-integral and half-line-integral identities for
functions weighted by the complex exponential kernel `t ↦ Complex.exp (-s * t)`.

## Main results

* `LipschitzOnWith.integrableOn_cexp_smul`: a Lipschitz function on `(0, ∞)` becomes integrable
  after damping at a rate of positive real part.
* `TauCeti.integrable_cexp_neg_mul_smul_of_re_le`: for a measure supported on `[0, ∞)`,
  integrability of `t ↦ exp (-s₀ * t) • f t` implies integrability of `t ↦ exp (-s * t) • f t`
  whenever `s₀.re ≤ s.re`.
* `TauCeti.norm_cexp_neg_mul_smul_le_mul_exp`: a pointwise exponential bound on the integrand.
* `TauCeti.integrable_cexp_neg_mul_smul_of_norm_le_mul_exp`: the integrand is integrable on
  `(c, ∞)` when `f` is a.e. strongly measurable there, `‖f(t)‖ ≤ M e^{σt}` a.e. there, and
  `σ < Re s`.
* `TauCeti.norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp`: the exponential bound and
  `σ < Re s` give the bound `M e^{-(Re s - σ)c} / (Re s - σ)` on the integral over `(c, ∞)`.
* `TauCeti.integrableOn_cexp_neg_mul_smul_of_isBigO_exp`: the integrand is integrable on
  `[a, ∞)` when `f` is locally integrable there, `f(t) = O(e^{ct})` at infinity, and `c < Re s`.
* `TauCeti.intervalIntegrable_cexp_neg_mul_smul_iff`: multiplying by `t ↦ exp (-s * t)` preserves
  `IntervalIntegrable` for vector-valued functions and arbitrary measures.
* `TauCeti.intervalIntegrable_of_integrableOn_cexp_neg_mul_smul_Ioi`: integrability of
  `t ↦ exp (-s * t) • g t` on `(a, ∞)` implies `IntervalIntegrable g μ a b` for all `b ≥ a`.
* `TauCeti.intervalIntegral_const_mul_cexp_neg_mul`:
  `∫ r in a..b, s * exp (-s * r) = exp (-s * a) - exp (-s * b)` for all `s : ℂ`, including `s = 0`.
* `TauCeti.intervalIntegral_ofReal_cpow_neg_sub_one`: substitution `x = exp t` identifying
  `∫ x in u..v, x ^ (-z - 1)` with `∫ t in log u..log v, exp (-z * t)` for `0 < u, v`.
* `TauCeti.re_integral_weighted_exp_pos`: positivity of the real part of a weighted Laplace
  integral with denominator `t² + 1`.
* `TauCeti.inv_ofReal_sub_ofReal_mul_I_eq_integral`:
  `1 / (x - iε) = 2πi ∫_{ξ < 0} e^{2π (ε + i x) ξ} dξ` for `ε > 0` and real `x`.

The exponential-growth bounds are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/AlgebraicAnalytic/Transforms/Laplace.lean`
(`norm_laplaceTransform_le`).
-/

public section

open MeasureTheory Set
open scoped Interval NNReal

/-- A function Lipschitz on the positive ray is integrable there after exponential damping
at any complex rate with positive real part. -/
theorem LipschitzOnWith.integrableOn_cexp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {K : ℝ≥0} {f : ℝ → E} {s : ℂ}
    (hf : LipschitzOnWith K f (Ioi 0)) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • f t) (Ioi 0) := by
  -- Take the anchor at `1`, as the function need not be Lipschitz at `0`.
  have hconst := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul (‖f 1‖ + K)
  have hlin := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hs).const_mul (K : ℝ)
  refine (hconst.add hlin).mono' ?_ ?_
  · have he : Continuous (fun t : ℝ ↦ Complex.exp (-s * t)) := by fun_prop
    exact (he.continuousOn.smul hf.continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
    have hnorm : ‖f t‖ ≤ ‖f 1‖ + (K : ℝ) * (t + 1) := calc
      ‖f t‖ ≤ ‖f 1‖ + ‖f t - f 1‖ := norm_le_norm_add_norm_sub' ..
      _ ≤ ‖f 1‖ + (K : ℝ) * ‖t - 1‖ := add_le_add_right (hf.norm_sub_le ht one_pos) _
      _ ≤ _ := by
        gcongr
        simpa [Real.norm_of_nonneg ht₀] using _root_.norm_sub_le t (1 : ℝ)
    simp only [Pi.add_apply, norm_smul, neg_mul, Complex.norm_exp_neg_mul_ofReal, pow_one]
    calc
      _ ≤ Real.exp (-(s.re * t)) * (‖f 1‖ + (K : ℝ) * (t + 1)) := by gcongr
      _ = _ := by ring

namespace TauCeti

/-- If `t ↦ exp (-s₀ * t) • f t` is integrable with respect to a measure `μ` supported on
`[0, ∞)` (i.e. `0 ≤ t` `μ`-a.e.), then `t ↦ exp (-s * t) • f t` is also `μ`-integrable for
every `s` with `s₀.re ≤ s.re`. -/
theorem integrable_cexp_neg_mul_smul_of_re_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s₀ s : ℂ} {μ : Measure ℝ}
    (hf : Integrable (fun t : ℝ ↦ Complex.exp (-s₀ * t) • f t) μ)
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (hs : s₀.re ≤ s.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) • f t) μ := by
  have heq : (fun t : ℝ ↦ Complex.exp (-s * t) • f t) =
      fun t : ℝ ↦ Complex.exp (-(s - s₀) * t) • (Complex.exp (-s₀ * t) • f t) := by
    ext t
    rw [smul_smul, ← Complex.exp_add]
    congr 2
    ring
  rw [heq]
  refine hf.bdd_smul 1 (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hμ] with t ht
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.sub_re]
  simpa using exp_neg_sub_mul_le_of_le hs ht

section ExponentialGrowth

open Complex

/-- At a point `t` with `‖f(t)‖ ≤ M e^{σt}`, the Laplace integrand has
`‖e^{-st} f(t)‖ ≤ M e^{-(Re s - σ)t}`. -/
theorem norm_cexp_neg_mul_smul_le_mul_exp {E : Type*} [Norm E] [SMul ℂ E]
    [NormSMulClass ℂ E] {f : ℝ → E} {s : ℂ} {σ M t : ℝ}
    (h : ‖f t‖ ≤ M * Real.exp (σ * t)) :
    ‖cexp (-s * t) • f t‖ ≤ M * Real.exp (-(s.re - σ) * t) := by
  rw [norm_smul, Complex.norm_exp, re_mul_ofReal, neg_re]
  calc Real.exp (-s.re * t) * ‖f t‖ ≤ Real.exp (-s.re * t) * (M * Real.exp (σ * t)) := by
        gcongr
    _ = M * Real.exp (-(s.re - σ) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `f` is a.e. strongly measurable on `(c, ∞)` with `‖f(t)‖ ≤ M e^{σt}` for almost every
`t > c` and `σ < Re s`, then the Laplace integrand `t ↦ e^{-st} f(t)` is integrable on `(c, ∞)`. -/
theorem integrable_cexp_neg_mul_smul_of_norm_le_mul_exp {f : ℝ → E} {s : ℂ} {σ M c : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi c)))
    (hb : ∀ᵐ t ∂volume.restrict (Ioi c), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    Integrable (fun t : ℝ => cexp (-s * t) • f t) (volume.restrict (Ioi c)) :=
  Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith) c).const_mul M)
    ((by fun_prop : Continuous fun t : ℝ => cexp (-s * t)).aestronglyMeasurable.smul hf)
    (hb.mono fun _ ht => norm_cexp_neg_mul_smul_le_mul_exp ht)

/-- If `‖f(t)‖ ≤ M e^{σt}` for almost every `t > c` and `σ < Re s`, then the Laplace integral of
`f` over `(c, ∞)` at `s` has norm at most `M e^{-(Re s - σ)c} / (Re s - σ)`. -/
theorem norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp {f : ℝ → E} {s : ℂ} {σ M c : ℝ}
    (hb : ∀ᵐ t ∂volume.restrict (Ioi c), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    ‖∫ t in Ioi c, cexp (-s * t) • f t‖ ≤ M * Real.exp (-(s.re - σ) * c) / (s.re - σ) := by
  have hσs : -(s.re - σ) < 0 := by linarith
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hσs c).const_mul M)
    (hb.mono fun _ ht => norm_cexp_neg_mul_smul_le_mul_exp ht)).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi hσs, neg_div_neg_eq, mul_div_assoc]

/-- If `f` is locally integrable on `[a, ∞)` and `f(t) = O(e^{ct})` as `t → ∞`, then the Laplace
integrand `t ↦ e^{-st} f(t)` is integrable on `[a, ∞)` for every `s` with `c < Re s`. This is the
complex-rate form of Mathlib's `integrableOn_exp_neg_smul_of_isBigO_exp`. -/
theorem integrableOn_cexp_neg_mul_smul_of_isBigO_exp {f : ℝ → E} {a c : ℝ}
    (hf : LocallyIntegrableOn f (Ici a))
    (ho : f =O[Filter.atTop] fun t ↦ Real.exp (c * t)) {s : ℂ} (hs : c < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ici a) := by
  refine (integrableOn_exp_neg_smul_of_isBigO_exp hf ho hs).norm.mono'
    ((by fun_prop : Continuous fun t : ℝ ↦ cexp (-s * t)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
  rw [norm_smul, norm_smul, Complex.norm_exp, re_mul_ofReal, neg_re,
    Real.norm_of_nonneg (Real.exp_pos _).le]

end ExponentialGrowth

/-- Multiplying by the scalar exponential `t ↦ exp (-s * t)` preserves `IntervalIntegrable` for
vector-valued functions with respect to any measure `μ`. -/
theorem intervalIntegrable_cexp_neg_mul_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {a b : ℝ} {μ : Measure ℝ} (s : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * t) • g t) μ a b ↔
      IntervalIntegrable g μ a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuousOn_smul (by fun_prop)⟩
  have h' := h.continuousOn_smul (f := fun t : ℝ ↦ Complex.exp (s * t)) (by fun_prop)
  simpa only [smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
    using h'

/-- If `t ↦ exp (-s * t) • g t` is integrable on `(a, ∞)` with respect to `μ`, then `g` is
interval-integrable on `[a, b]` for every `b ≥ a`. -/
theorem intervalIntegrable_of_integrableOn_cexp_neg_mul_smul_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E} {s : ℂ} {a b : ℝ} {μ : Measure ℝ}
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • g t) (Ioi a) μ) (hab : a ≤ b) :
    IntervalIntegrable g μ a b :=
  (intervalIntegrable_cexp_neg_mul_smul_iff s).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hg.mono_set Ioc_subset_Ioi_self))

/-- For every `s : ℂ` and `a b : ℝ`,
`∫ r in a..b, s * exp (-s * r) = exp (-s * a) - exp (-s * b)`. -/
theorem intervalIntegral_const_mul_cexp_neg_mul (s : ℂ) (a b : ℝ) :
    ∫ r in a..b, s * Complex.exp (-s * r) =
      Complex.exp (-s * a) - Complex.exp (-s * b) := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.mpr hs)]
    field_simp [hs]
    ring

/-- **Substitution `x = exp t`.** For `0 < u` and `0 < v`, the integral of `x ^ (-z - 1)` over
`[u, v]` is the truncated Laplace transform `∫ t in log u..log v, exp (-z t)` of the constant
function `1`. -/
theorem intervalIntegral_ofReal_cpow_neg_sub_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (z : ℂ) :
    ∫ x in u..v, (x : ℂ) ^ (-z - 1) =
      ∫ t in Real.log u..Real.log v, Complex.exp (-z * t) := by
  have hg : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-z - 1))
      (Real.exp '' [[Real.log u, Real.log v]]) := by
    rintro _ ⟨t, -, rfl⟩
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (Real.exp_pos t).ne')).continuousWithinAt
  have h := intervalIntegral.integral_deriv_smul_comp' (fun t _ ↦ Real.hasDerivAt_exp t)
    Real.continuous_exp.continuousOn hg
  rw [Real.exp_log hu, Real.exp_log hv] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Function.comp_apply, Complex.real_smul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'), ← Complex.ofReal_log (Real.exp_pos t).le,
    Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  ring_nf

section HalfLine

open Complex
open scoped Real

/-- The Laplace kernel with weight `1/(t² + 1)` is dominated by that weight for `Re z ≥ 0`. -/
theorem norm_exp_neg_mul_div_sq_add_one_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(z * t)) / (t ^ 2 + 1)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_div, norm_ofReal_sq_add_one, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity)
    (by simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hz ht)

/-- The Laplace kernel with weight `1/(t² + 1)` is continuous on the real line. -/
theorem continuous_exp_neg_mul_div_sq_add_one (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1) :=
  Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ (add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)

/-- `t ↦ e^{−zt}/(t² + 1)` is integrable on `(0, ∞)` for `Re z ≥ 0`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono'
    (continuous_exp_neg_mul_div_sq_add_one z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      norm_exp_neg_mul_div_sq_add_one_le hz (le_of_lt ht))

/-- `t ↦ t e^{−zt}/(t² + 1)` is integrable on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) := by
  have h := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  simpa only [IntegrableOn, div_mul_eq_mul_div, neg_mul, add_comm (1 : ℂ)] using
    integrable_div_one_add_sq_mul h.integrable

/-- For real `x` and a weight `a` positive on `(0, ∞)`, the integral of
`a(t) exp(-xt) / (t² + 1)` over that half-line has positive real part whenever integrable. -/
theorem re_integral_weighted_exp_pos {x : ℝ} (a : ℝ → ℝ)
    (ha : ∀ t, 0 < t → 0 < a t)
    (hint : IntegrableOn (fun t : ℝ ↦ a t * cexp (-(x * t)) / (t ^ 2 + 1)) (Ioi 0)) :
    0 < (∫ t in Ioi (0 : ℝ), a t * cexp (-(x * t)) / (t ^ 2 + 1)).re := by
  rw [← reCLM_apply, ← reCLM.integral_comp_comm hint]
  refine setIntegral_pos_of_ae_pos (by simp) (reCLM.integrable_comp hint) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : 0 < a t * Real.exp (-(x * t)) / (t ^ 2 + 1) :=
    div_pos (mul_pos (ha t ht) (Real.exp_pos _)) (by positivity)
  rw [← Complex.ofReal_re (a t * Real.exp (-(x * t)) / (t ^ 2 + 1))] at h
  push_cast at h
  exact h

/-- **`1 / (x - iε)` as a half-line exponential integral.** For `ε > 0` and real `x`,
`1 / (x - iε) = 2πi ∫_{ξ < 0} e^{2π (ε + i x) ξ} dξ`. -/
theorem inv_ofReal_sub_ofReal_mul_I_eq_integral {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ((x : ℂ) - ε * I)⁻¹ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), cexp (2 * π * (ε + x * I) * ξ) := by
  have hre : 0 < (2 * π * (ε + x * I) : ℂ).re := by
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    positivity
  have hne : (x : ℂ) - ε * I ≠ 0 := fun h ↦ by
    have := congrArg im h
    simp at this
    linarith
  rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic hre]
  have hfac : (2 * π * (ε + x * I) : ℂ) = 2 * π * I * ((x : ℂ) - ε * I) := by
    linear_combination (2 * π * ε : ℂ) * I_sq
  rw [hfac, ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne, Real.pi_ne_zero, I_ne_zero]

end HalfLine

end TauCeti
