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
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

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
* `AEMeasurable.integrable_prod_cexp_neg_sub_mul_smul`: product integrability for a.e. measurable
  exponential rates with real parts uniformly below `Re s` a.e. and an integrable density.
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

/-- The double integrand for the Laplace transform of a superposition of the exponentials
`t ↦ e^{t u(θ)}` is integrable if `u` is a.e. measurable, `Re u(θ) ≤ a` almost everywhere,
`a < Re s` and the density `G` is integrable with respect to the parameter measure `ν`. -/
theorem _root_.AEMeasurable.integrable_prod_cexp_neg_sub_mul_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → ℂ} {G : α → E}
    {a : ℝ} {s : ℂ} (hu : AEMeasurable u ν) (hua : ∀ᵐ θ ∂ν, (u θ).re ≤ a) (hs : a < s.re)
    (hG : Integrable G ν) :
    Integrable (fun p : ℝ × α ↦ cexp (-(s - u p.2) * p.1) • G p.2)
      ((volume.restrict (Ioi 0)).prod ν) := by
  by_cases hν : SFinite ν
  case neg => simp [Measure.prod_eq_zero_of_not_sfinite hν]
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re - a) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hexp.mul_prod hG.norm).mono' ?_ ?_
  · exact (((aemeasurable_const.sub hu.comp_snd).neg.mul
      measurable_fst.aemeasurable.complex_ofReal).cexp.aestronglyMeasurable.smul
        hG.aestronglyMeasurable.comp_snd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae hua] with p (hp : 0 < p.1) hle
  rw [norm_smul, norm_exp, re_mul_ofReal, neg_re, sub_re]
  gcongr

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

/-- The step at `a` multiplied by `e^(w (t - a))` is the step plus `w` times the primitive of
that product starting at any `b ≤ a`. -/
theorem indicator_Ici_cexp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {b a : ℝ} (ha : b ≤ a) (w : ℂ) (j : E) (t : ℝ) :
    (Ici a).indicator (fun t ↦ Complex.exp (w * (t - a : ℝ)) • j) t =
      (Ici a).indicator (fun _ ↦ j) t +
        ∫ u in b..t, w • (Ici a).indicator (fun t ↦ Complex.exp (w * (t - a : ℝ)) • j) u := by
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_indicator_Ici_of_le (μ := volume) ha (measure_singleton _) t]
  by_cases hat : t ∈ Ici a
  · have hexp : w * ∫ u in a..t, Complex.exp (w * (u - a : ℝ)) =
        Complex.exp (w * (t - a : ℝ)) - 1 := by
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ Complex.exp (w * u)),
        ← intervalIntegral.integral_const_mul]
      simpa [neg_eq_iff_eq_neg] using intervalIntegral_const_mul_cexp_neg_mul (-w) (a - a) (t - a)
    simp only [indicator_of_mem hat, intervalIntegral.integral_smul_const, smul_smul, hexp]
    module
  · simp [indicator_of_notMem hat]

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

open Complex in
/-- A real phase continuous on `(0, b)` gives an integrable oscillatory exponential on
every subinterval of `[0, b]`, regardless of the endpoint values. -/
theorem intervalIntegrable_cexp_phase {φ : ℝ → ℝ} {b : ℝ}
    (hφ : ContinuousOn φ (Ioo 0 b)) (t : ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ b) :
    IntervalIntegrable (fun x ↦ cexp (t * φ x * I)) volume A B := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hAB]
  have hsub : Ioo A B ⊆ Ioo 0 b := Ioo_subset_Ioo hA hB
  refine Integrable.of_bound (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) 1
    (.of_forall fun x ↦ ?_)
  · have := hφ.mono hsub
    fun_prop
  · rw [← ofReal_mul, norm_exp_ofReal_mul_I]

section HalfLine

open Complex
open scoped Real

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
