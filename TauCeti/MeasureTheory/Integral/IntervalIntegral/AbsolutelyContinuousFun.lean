/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Calculus along absolutely continuous curves

Mathlib's `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` is the fundamental theorem of
calculus for an absolutely continuous real function. This file composes it with a `C¹` function:
if `γ : ℝ → F` is an absolutely continuous curve in a normed space with derivative `V t` at almost
every time and `φ : F → ℝ` is `C¹`, then `∫_a^b φ'(γ t) (V t) dt = φ (γ b) - φ (γ a)`.
It also extends Mathlib's real-valued derivative integrability and fundamental-theorem results to
curves: in real Banach spaces for a supplied almost-everywhere derivative, and in finite dimension,
where this derivative always exists, for the canonical one.

## Main results

* `AbsolutelyContinuousOnInterval.integral_fderiv_apply_eq_sub`: the fundamental theorem of
  calculus for the composition of a `C¹` function with an absolutely continuous curve.
* `AbsolutelyContinuousOnInterval.intervalIntegrable_of_ae_hasDerivAt`: the almost-everywhere
  derivative of an absolutely continuous curve in a real Banach space is interval integrable.
* `AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt`: the fundamental theorem for
  the almost-everywhere derivative of an absolutely continuous curve in a real Banach space.
* `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional` and
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional`: integrability and
  the fundamental theorem for the canonical derivative of such a curve in finite dimension.
* `AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_deriv`: the increment
  `‖γ b - γ a‖` of such a curve is at most `∫_a^b ‖γ'‖`;
  `AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_deriv_of_mem` bounds the difference of
  any two of its values on `[a, b]` in the same way.
* `AbsolutelyContinuousOnInterval.abs_sq_sub_sq_le_integral`: the oscillation of the square of an
  absolutely continuous real function `f` with square integrable derivative on `[a, b]` is at most
  `∫_a^b (ε⁻¹ f² + ε f'²)`.
* `AbsolutelyContinuousOnInterval.norm_integral_sub_smul_le`: the rectangle rule with an
  arbitrary node `c ∈ [a, b]`, `‖∫_a^b γ - (b - a) γ c‖ ≤ (b - a) ∫_a^b ‖γ'‖`.
* `AbsolutelyContinuousOnInterval.eNorm_sub_le_lintegral_deriv`: the increment of such a curve is
  at most the lower integral of the norm of its derivative;
  `TauCeti.eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT` and
  `TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop` are its limits for a curve tending to
  `0` at the left end of `(c, x]` or at `∞`.
* `TauCeti.integral_Ioi_eq_zero_of_ae_hasDerivAt_of_integrableOn_inv_smul`:
  if `g` is absolutely continuous on every
  compact subinterval of `(0, ∞)`, with derivative `g' x` at almost every `x > 0`, and `x⁻¹ • g x`
  is integrable on `(0, ∞)`, then `∫ x in Ioi 0, g' x = 0` (by convention if `g'` is not
  integrable on `(0, ∞)`).
* `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt`:
  integration by parts with supplied almost-everywhere derivatives.
* `TauCeti.intervalIntegral_eq_rpow_neg_smul_sub_add`: integration by parts against a real
  power on an interval with positive endpoints.
* `TauCeti.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt_of_integrable`: global integration by
  parts on `ℝ` for locally absolutely continuous functions valued in a real normed algebra with
  supplied almost-everywhere derivatives whose product and product-derivative terms are integrable.
* `AbsolutelyContinuousOnInterval.integral_div_eq_log_sub_log`: the fundamental theorem for the
  logarithmic derivative of a nonvanishing absolutely continuous real function.
* `TauCeti.Probability.survival_eq_exp_integral_hazard`: a positive absolutely continuous
  survival function is reconstructed from its hazard rate.
* `ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable`: a continuous curve
  with an integrable derivative off a countable set is absolutely continuous.
* `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'`: indefinite integrals
  with base point in the integrability interval are absolutely continuous in any real normed space;
  `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral_left` and
  `IntervalIntegrable.ae_hasDerivAt_intervalIntegral_left` treat a variable lower limit, and
  `IntervalIntegrable.comp_intervalIntegral_left_eq_add_integral` is the resulting chain rule for
  `φ (∫ r in s..c, k r)`.
* `IntervalIntegrable.integral_fderiv_apply_eq_sub_of_eq_add_integral`: the fundamental theorem of
  calculus for the composition of a `C¹` function with a primitive, on every subinterval.
* `MeasureTheory.LocallyIntegrableOn.locallyAbsolutelyContinuousOn_intervalIntegral`: primitives of
  functions that are locally integrable on an interval are locally absolutely continuous there.
* `AbsolutelyContinuousOnInterval.clm_apply_eq_add_intervalIntegral`: the fundamental theorem
  of calculus for `Φ v`, with `v` absolutely continuous and `Φ` a `C¹` path of operators from a
  real normed space to a real Banach space: `Φ t (v t) = Φ a (v a) + ∫ s in a..t, Φ' v + Φ v'`.
* `IntervalIntegrable.integral_mul_pow_integral`, `IntervalIntegrable.integral_mul_rpow_integral`:
  for a real `g` with primitive `G` based at `c`,
  `∫ s in c..d, g s * G s ^ k = G d ^ (k + 1) / (k + 1)`, also for real exponents `k ≥ 0`;
  `IntervalIntegrable.abs_integral_mul_abs_pow_integral` is its form with `|G|` for nonnegative `g`.
* `TauCeti.abs_integral_norm_mul_abs_pow`: with `Λ s = ∫ r in t₀..s, ‖M r‖`,
  `|∫ s in t₀..t, ‖M s‖ * |Λ s| ^ n| = |Λ t| ^ (n + 1) / (n + 1)`, and
  `TauCeti.norm_integral_le_abs_integral_norm_pow_div_factorial_mul`, the resulting inductive step
  of factorial bounds on iterated integrals.
* `TauCeti.intervalIntegral.intervalIntegrable_mul_add_integral` and
  `TauCeti.intervalIntegral.sq_add_integral_sub_sq`: integrability and integration by parts for
  the square of a primitive `c + ∫_{t₀}^· f` valued in a normed ring / finite-dimensional
  commutative real normed algebra.
* `TauCeti.intervalIntegral.sub_eq_add_integral_sub_of_eq_add_integral`,
  `TauCeti.intervalIntegral.intervalIntegrable_sub_mul_sub_of_eq_add_integral`,
  `TauCeti.intervalIntegral.sub_sq_sub_sub_sq_eq_of_eq_add_integral`,
  `TauCeti.intervalIntegral.sum_sub_sq_eq_of_eq_add_integral`, and
  `TauCeti.intervalIntegral.sum_sub_sq_le_of_eq_add_integral`: shared-noise cancellation,
  integrability, sum-of-squares energy identities, and real `ℓ²`-dissipation bound for two integral
  equations sharing an additive driving term.
-/

public section

open MeasureTheory Set

namespace AbsolutelyContinuousOnInterval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ V : ℝ → F} {a b : ℝ}

/-- *Fundamental theorem of calculus* along an absolutely continuous curve: if `γ` is absolutely
continuous on `uIcc a b` with derivative `V t` at almost every `t ∈ uIoc a b` and `φ` is `C¹`, then
`∫ t in a..b, fderiv ℝ φ (γ t) (V t) = φ (γ b) - φ (γ a)`. The composition `φ ∘ γ` is absolutely
continuous because `φ` is Lipschitz on the compact image `γ '' uIcc a b`. -/
theorem integral_fderiv_apply_eq_sub (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (V t) t) {φ : F → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ t in a..b, fderiv ℝ φ (γ t) (V t) = φ (γ b) - φ (γ a) := by
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_)
    (hγ.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt).integral_deriv_eq_sub
  filter_upwards [hV] with t ht hmem
  exact (HasFDerivAt.comp_hasDerivAt t (hφ.differentiable one_ne_zero (γ t)).hasFDerivAt
    (ht hmem)).deriv.symm

/-- The derivative of an absolutely continuous curve in a finite-dimensional real normed space
is interval integrable. This is a case of
`BoundedVariationOn.intervalIntegrable_deriv_of_completeSpace`, which holds in every real Banach
space. -/
theorem intervalIntegrable_deriv_of_finiteDimensional [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (deriv γ) volume a b :=
  have := FiniteDimensional.completeSpace ℝ F
  hγ.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace

/-- The almost-everywhere derivative `V` of a curve `γ` which is absolutely continuous on
`uIcc a b` in a real Banach space is interval integrable on `a..b`. -/
theorem intervalIntegrable_of_ae_hasDerivAt [CompleteSpace F]
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (V t) t) :
    IntervalIntegrable V volume a b := by
  refine hγ.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hV] with t ht hmem using (ht hmem).deriv

/-- The fundamental theorem of calculus for the almost-everywhere derivative of an absolutely
continuous curve in a real Banach space. -/
theorem integral_eq_sub_of_ae_hasDerivAt [CompleteSpace F]
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (V t) t) :
    ∫ t in a..b, V t = γ b - γ a := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
  rw [← g.intervalIntegral_comp_comm (hγ.intervalIntegrable_of_ae_hasDerivAt hV), map_sub]
  simpa [g.fderiv] using hγ.integral_fderiv_apply_eq_sub hV g.contDiff

/-- The fundamental theorem of calculus for an absolutely continuous curve in a
finite-dimensional real normed space. -/
theorem integral_deriv_eq_sub_of_finiteDimensional [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∫ t in a..b, deriv γ t = γ b - γ a := by
  have := FiniteDimensional.completeSpace ℝ F
  apply hγ.integral_eq_sub_of_ae_hasDerivAt
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt

/-- The increment of an absolutely continuous curve in a finite-dimensional real normed space is
bounded by the lower integral of the norm of its derivative: `‖γ b - γ a‖ₑ ≤ ∫⁻_{[[a, b]]} ‖γ'‖ₑ`,
for endpoints in either order. This is the absolutely continuous analogue of
`eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc`. -/
theorem eNorm_sub_le_lintegral_deriv [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ‖γ b - γ a‖ₑ ≤ ∫⁻ t in uIcc a b, ‖deriv γ t‖ₑ := by
  wlog hab : a ≤ b generalizing a b
  · rw [← eNorm_neg, neg_sub, uIcc_comm]
    exact this hγ.symm (le_of_not_ge hab)
  rw [← hγ.integral_deriv_eq_sub_of_finiteDimensional, intervalIntegral.integral_of_le hab,
    restrict_Ioc_eq_restrict_Icc, uIcc_of_le hab]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The increment of an absolutely continuous curve in a finite-dimensional real normed space is
at most the integral of the norm of its derivative. -/
theorem norm_sub_le_integral_norm_deriv [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  rw [← hγ.integral_deriv_eq_sub_of_finiteDimensional]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Any two values on `[a, b]` of an absolutely continuous curve in a finite-dimensional real
normed space differ by at most the integral of the norm of its derivative over `[a, b]`. -/
theorem norm_sub_le_integral_norm_deriv_of_mem [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ‖γ v - γ u‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  wlog huv : u ≤ v generalizing u v
  · rw [norm_sub_rev]
    exact this hv hu (le_of_not_ge huv)
  have hγ' := hγ.mono (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))
  exact (hγ'.norm_sub_le_integral_norm_deriv huv).trans
    (intervalIntegral.integral_mono_interval hu.1 huv hv.2
      (.of_forall fun _ ↦ norm_nonneg _)
      hγ.intervalIntegrable_deriv_of_finiteDimensional.norm)

/-- The oscillation of the square of an absolutely continuous real function `f` on `[a, b]` whose
derivative is square integrable: by `(f²)' = 2 f f'` and Young's inequality, it is at most
`∫_a^b (ε⁻¹ f² + ε f'²)` for every `ε > 0`. -/
theorem abs_sq_sub_sq_le_integral {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hf' : IntervalIntegrable (fun t ↦ deriv f t ^ 2) volume a b) {ε : ℝ} (hε : 0 < ε) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |f v ^ 2 - f u ^ 2| ≤ ∫ t in a..b, (ε⁻¹ * f t ^ 2 + ε * deriv f t ^ 2) := by
  have hab : a ≤ b := hu.1.trans hu.2
  have hff : AbsolutelyContinuousOnInterval (fun t ↦ f t ^ 2) a b := by
    simpa only [sq] using hf.fun_mul hf
  have hint : IntervalIntegrable (fun t ↦ ε⁻¹ * f t ^ 2 + ε * deriv f t ^ 2) volume a b :=
    (((hf.continuousOn.pow 2).const_smul ε⁻¹).intervalIntegrable).add (hf'.const_mul ε)
  refine (hff.norm_sub_le_integral_norm_deriv_of_mem hu hv).trans <|
    intervalIntegral.integral_mono_ae_restrict hab
      hff.intervalIntegrable_deriv_of_finiteDimensional.norm hint ?_
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt, ae_restrict_mem measurableSet_Icc]
    with t ht hmem
  have hd := ((ht (Icc_subset_uIcc hmem)).hasDerivAt.fun_pow 2).deriv
  have h := two_mul_le_add_mul_sq (a := |deriv f t|) (b := |f t|) hε
  rw [sq_abs, sq_abs] at h
  rw [hd, Real.norm_eq_abs, abs_mul, abs_mul]
  norm_num
  linarith

/-- **The rectangle rule for an absolutely continuous curve.** Replacing an absolutely continuous
curve in a finite-dimensional real normed space by its value at any point `c` of `[a, b]` changes
its integral over `[a, b]` by at most `(b - a) ∫_a^b ‖γ'‖`. -/
theorem norm_integral_sub_smul_le [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) {c : ℝ} (hc : c ∈ Icc a b) :
    ‖(∫ t in a..b, γ t) - (b - a) • γ c‖ ≤ (b - a) * ∫ t in a..b, ‖deriv γ t‖ := by
  have hab : a ≤ b := hc.1.trans hc.2
  have h : (∫ t in a..b, γ t) - (b - a) • γ c = ∫ t in a..b, (γ t - γ c) := by
    rw [intervalIntegral.integral_sub hγ.continuousOn.intervalIntegrable
      intervalIntegrable_const, intervalIntegral.integral_const]
  rw [h, ← abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  rw [uIoc_of_le hab] at ht
  exact hγ.norm_sub_le_integral_norm_deriv_of_mem hc (Ioc_subset_Icc_self ht)

/-- For two absolutely continuous curves with the same left endpoint, their pointwise distance
is bounded by the `L¹` difference of their velocities over the whole interval. -/
theorem norm_sub_le_integral_norm_deriv_sub [FiniteDimensional ℝ F] {p : ℝ → F}
    (hp : AbsolutelyContinuousOnInterval p a b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (ha : p a = γ a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖p t - γ t‖ ≤ ∫ v in a..b, ‖deriv p v - deriv γ v‖ := by
  have hpI := hp.intervalIntegrable_deriv_of_finiteDimensional
  have hγI := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc
    ((uIcc_of_le (ht.1.trans ht.2)).symm ▸ ht)
  have heq : ∫ v in a..t, deriv p v - deriv γ v = p t - γ t := by
    rw [intervalIntegral.integral_sub (hpI.mono_set hsub) (hγI.mono_set hsub),
      (hp.mono hsub).integral_deriv_eq_sub_of_finiteDimensional,
      (hγ.mono hsub).integral_deriv_eq_sub_of_finiteDimensional, ha]
    abel
  rw [← heq]
  exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hpI.sub hγI).norm)

/-- The derivative of a finite-dimensional AC curve is integrable on the ordered half-open
parameter interval. -/
theorem integrableOn_deriv_Ioc [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntegrableOn (deriv γ) (Ioc a b) :=
  hγ.intervalIntegrable_deriv_of_finiteDimensional.1

/-- If an interval-integrable function `s` approximates the velocity of `γ` in `L¹` on `(a, b]`
to within `ε`, then the endpoint defect `γ b - γ a - ∫ s` has norm at most `ε`. For `a < b`, this
says that the average correction `(γ b - γ a - ∫ s) / (b - a)` to `s` has norm at most
`ε / (b - a)`. -/
theorem norm_sub_integral_le [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) {s : ℝ → F}
    (hsi : IntervalIntegrable s volume a b) {ε : ℝ}
    (hg : (∫ t in Ioc a b, ‖s t - deriv γ t‖) ≤ ε) :
    ‖γ b - γ a - ∫ t in a..b, s t‖ ≤ ε := by
  have hγi := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hEq : γ b - γ a - ∫ t in a..b, s t = ∫ t in a..b, deriv γ t - s t := by
    rw [intervalIntegral.integral_sub hγi hsi, hγ.integral_deriv_eq_sub_of_finiteDimensional]
  rw [hEq]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  simpa only [intervalIntegral.integral_of_le hab, norm_sub_rev] using hg

end AbsolutelyContinuousOnInterval

namespace TauCeti

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {γ : ℝ → F}

/-- A curve in a finite-dimensional real normed space which is absolutely continuous on `[a, x]`
for every `a ∈ (c, x)` and tends to `0` at `c⁺` satisfies `‖γ x‖ₑ ≤ ∫⁻_{(c, x]} ‖γ'‖ₑ`. -/
theorem eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT {c x : ℝ} (hcx : c < x)
    (hγ : ∀ a ∈ Ioo c x, AbsolutelyContinuousOnInterval γ a x)
    (hγ0 : Tendsto γ (𝓝[>] c) (𝓝 0)) :
    ‖γ x‖ₑ ≤ ∫⁻ t in Ioc c x, ‖deriv γ t‖ₑ := by
  have hlim : Tendsto (fun a ↦ ‖γ x - γ a‖ₑ) (𝓝[>] c) (𝓝 ‖γ x‖ₑ) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hγ0).eNorm
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hcx] with a ha
  exact (hγ a ha).eNorm_sub_le_lintegral_deriv.trans (lintegral_mono_set
    ((uIcc_of_le ha.2.le).trans_subset (Icc_subset_Ioc_iff ha.2.le |>.2 ⟨ha.1, le_rfl⟩)))

/-- A curve in a finite-dimensional real normed space which is absolutely continuous on `[x, b]`
for every `b ≥ x` and tends to `0` at `∞` satisfies `‖γ x‖ₑ ≤ ∫⁻_{[x, ∞)} ‖γ'‖ₑ`. -/
theorem eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop {x : ℝ}
    (hγ : ∀ b, x ≤ b → AbsolutelyContinuousOnInterval γ x b) (hγ0 : Tendsto γ atTop (𝓝 0)) :
    ‖γ x‖ₑ ≤ ∫⁻ t in Ici x, ‖deriv γ t‖ₑ := by
  have hlim : Tendsto (fun b ↦ ‖γ b - γ x‖ₑ) atTop (𝓝 ‖γ x‖ₑ) := by
    simpa only [zero_sub, eNorm_neg] using (hγ0.sub tendsto_const_nhds).eNorm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop x] with b hb
  exact (hγ b hb).eNorm_sub_le_lintegral_deriv.trans
    (lintegral_mono_set ((uIcc_of_le hb).trans_subset Icc_subset_Ici_self))

end TauCeti

namespace TauCeti

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` is absolutely continuous on the compact subintervals of `(0, ∞)`, with derivative `g' x`
at almost every `x > 0`, and `x⁻¹ • g x` is integrable on `(0, ∞)`, then the integral of `g'` over
`(0, ∞)` is `0` (by convention if `g'` is not integrable). -/
theorem integral_Ioi_eq_zero_of_ae_hasDerivAt_of_integrableOn_inv_smul {g g' : ℝ → E}
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ x, 0 < x → HasDerivAt g (g' x) x)
    (hg : IntegrableOn (fun x ↦ x⁻¹ • g x) (Ioi 0)) :
    ∫ x in Ioi 0, g' x = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hg' : IntegrableOn g' (Ioi 0)
  swap
  · exact integral_undef hg'
  have hftc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∫ x in a..b, g' x = g b - g a := by
    apply (hac a b ha hab).integral_eq_sub_of_ae_hasDerivAt
    filter_upwards [hd] with x hx hmem
    rw [uIoc_of_le hab] at hmem
    exact hx (ha.trans hmem.1)
  -- `g` has limits at `∞` and at `0⁺`, which vanish since `x⁻¹` is not integrable there
  have h₁ : IntegrableOn g' (Ioi 1) := hg'.mono_set (Ioi_subset_Ioi zero_le_one)
  have htop : Tendsto g atTop (𝓝 (g 1 + ∫ x in Ioi 1, g' x)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 1 h₁ tendsto_id).const_add (g 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [id, hftc one_pos hx, add_sub_cancel]
  have hbot : Tendsto g (𝓝[>] 0) (𝓝 (g 1 - ∫ x in (0 : ℝ)..1, g' x)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (f := g') (μ := volume)
      (a := 0) (b := 1) (by
        rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
        exact hg'.mono_set fun x hx ↦ hx.1)
    have hc₀ := (hc 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_mono 0
      (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Ioc_subset_Icc_self))
    rw [nhdsWithin_Ioc_eq_nhdsGT one_pos] at hc₀
    refine (hc₀.const_sub (g 1)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
    rw [hftc hx.1 hx.2, sub_sub_cancel]
  have hi : Integrable g multHaar := integrable_multHaar_iff.2 hg
  have h0 := (hi.integrableAtFilter _).eq_zero_of_tendsto (by
    intro s hs
    obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
    exact measure_mono_top hsub (multHaar_Ioo_zero hr)) hbot
  have hinf := (hi.integrableAtFilter _).eq_zero_of_tendsto (by
    intro s hs
    obtain ⟨r, hr⟩ := mem_atTop_sets.1 hs
    exact measure_mono_top (fun _ hx ↦ hr _ (le_of_lt hx)) (multHaar_Ioi r)) htop
  rw [← intervalIntegral.integral_interval_add_Ioi hg' h₁, ← sub_eq_zero.1 h0, hinf]

end TauCeti

namespace AbsolutelyContinuousOnInterval

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {f f' g g' : ℝ → A} {a b : ℝ}

/-- **Integration by parts** for absolutely continuous functions valued in a finite-dimensional
real normed ring. The derivatives may be supplied only almost everywhere. -/
theorem integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) :
    ∫ t in a..b, f t * g' t = f b * g b - f a * g a - ∫ t in a..b, f' t * g t := by
  have hprod : AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b := hf.fun_mul' hg
  have hder : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun t ↦ f t * g t) (f' t * g t + f t * g' t) t := by
    filter_upwards [hff', hgg'] with t ht hu hmem
    exact (ht hmem).mul (hu hmem)
  have h := hprod.integral_eq_sub_of_ae_hasDerivAt hder
  rw [intervalIntegral.integral_add
    ((hf.intervalIntegrable_of_ae_hasDerivAt hff').mul_continuousOn hg.continuousOn)
    ((hg.intervalIntegrable_of_ae_hasDerivAt hgg').continuousOn_mul hf.continuousOn)] at h
  exact eq_sub_of_add_eq' h

/-- Integration by parts for an absolutely continuous scalar weight and a Banach-valued
absolutely continuous function, with derivatives supplied almost everywhere. -/
theorem integral_smul_deriv_eq_deriv_smul_of_ae_hasDerivAt
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {f f' : ℝ → 𝕜} {g g' : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) :
    ∫ t in a..b, f t • g' t = f b • g b - f a • g a - ∫ t in a..b, f' t • g t := by
  have hder : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun t ↦ f t • g t) (f t • g' t + f' t • g t) t := by
    filter_upwards [hff', hgg'] with t ht hu hmem
    exact (ht hmem).fun_smul (hu hmem)
  have h := (hf.fun_smul hg).integral_eq_sub_of_ae_hasDerivAt hder
  rw [intervalIntegral.integral_add
    ((hg.intervalIntegrable_of_ae_hasDerivAt hgg').continuousOn_smul hf.continuousOn)
    ((hf.intervalIntegrable_of_ae_hasDerivAt hff').smul_continuousOn hg.continuousOn)] at h
  exact eq_sub_of_add_eq h

end AbsolutelyContinuousOnInterval

namespace TauCeti

open Filter Topology

/-- **Integration by parts on `ℝ` for locally absolutely continuous functions.** If `f` and `g` are
valued in a real normed algebra, are absolutely continuous on every compact interval, have
derivatives `f'` and `g'` almost everywhere, and `f * g`, `f * g'`, and `f' * g` are integrable on
`ℝ`, then `∫ x, f x * g' x = -∫ x, f' x * g x`. -/
theorem integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt_of_integrable {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {f f' g g' : ℝ → A}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ a b, AbsolutelyContinuousOnInterval g a b)
    (hff' : ∀ᵐ t, HasDerivAt f (f' t) t)
    (hgg' : ∀ᵐ t, HasDerivAt g (g' t) t)
    (hfg : Integrable (fun x ↦ f x * g x))
    (hfg' : Integrable (fun x ↦ f x * g' x))
    (hf'g : Integrable (fun x ↦ f' x * g x)) :
    ∫ x, f x * g' x = -∫ x, f' x * g x := by
  by_cases hA : CompleteSpace A
  swap
  · simp [integral_of_not_completeSpace hA]
  have hsum : Integrable (fun x ↦ f' x * g x + f x * g' x) := hf'g.add hfg'
  have hsub (a b : ℝ) : f b * g b - f a * g a =
      ∫ x in a..b, (f' x * g x + f x * g' x) :=
    (((hf a b).fun_mul' (hg a b)).integral_eq_sub_of_ae_hasDerivAt <|
      (hff'.and hgg').mono fun _ ⟨ht, hu⟩ _ ↦ ht.mul hu).symm
  have htop : Tendsto (fun b ↦ f b * g b) atTop
      (𝓝 (f 0 * g 0 + ∫ x in Ioi 0, (f' x * g x + f x * g' x))) := by
    have h := (intervalIntegral_tendsto_integral_Ioi 0 hsum.integrableOn tendsto_id).const_add
      (f 0 * g 0)
    exact h.congr fun b ↦ by simp only [id_eq]; rw [← hsub 0 b, add_sub_cancel]
  have hbot : Tendsto (fun a ↦ f a * g a) atBot
      (𝓝 (f 0 * g 0 - ∫ x in Iic 0, (f' x * g x + f x * g' x))) := by
    have h := (intervalIntegral_tendsto_integral_Iic 0 hsum.integrableOn tendsto_id).const_sub
      (f 0 * g 0)
    exact h.congr fun a ↦ by simp only [id_eq]; rw [← hsub a 0, sub_sub_cancel]
  have htop0 : f 0 * g 0 + ∫ x in Ioi 0, (f' x * g x + f x * g' x) = 0 :=
    IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi 0, Ioi_mem_atTop 0, hfg.integrableOn⟩
      (fun _ ↦ volume_eq_top_of_mem_atTop) htop
  have hbot0 : f 0 * g 0 - ∫ x in Iic 0, (f' x * g x + f x * g' x) = 0 :=
    IntegrableAtFilter.eq_zero_of_tendsto ⟨Iic 0, Iic_mem_atBot 0, hfg.integrableOn⟩
      (fun _ ↦ volume_eq_top_of_mem_atBot) hbot
  have htot : ∫ x, (f' x * g x + f x * g' x) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hsum.integrableOn hsum.integrableOn,
      (sub_eq_zero.1 hbot0).symm, eq_neg_of_add_eq_zero_right htop0, add_neg_cancel]
  rw [integral_add hf'g hfg'] at htot
  exact eq_neg_of_add_eq_zero_right htot

end TauCeti

namespace AbsolutelyContinuousOnInterval

variable {f V : ℝ → ℝ} {a b : ℝ}

private theorem ae_hasDerivAt_log (h0 : ∀ t ∈ uIcc a b, f t ≠ 0)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (V t) t) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun t ↦ Real.log (f t)) (V t / f t) t := by
  filter_upwards [hV] with t ht hmem
  exact (ht hmem).log (h0 t (uIoc_subset_uIcc hmem))

/-- The logarithmic derivative `V / f` of an absolutely continuous real function `f` that does not
vanish on the interval is interval integrable, where `V` is the derivative of `f` at almost every
point. -/
theorem intervalIntegrable_div_of_ae_hasDerivAt (hf : AbsolutelyContinuousOnInterval f a b)
    (h0 : ∀ t ∈ uIcc a b, f t ≠ 0) (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (V t) t) :
    IntervalIntegrable (fun t ↦ V t / f t) volume a b :=
  (hf.log h0).intervalIntegrable_of_ae_hasDerivAt (ae_hasDerivAt_log h0 hV)

/-- The fundamental theorem of calculus for the logarithmic derivative: if `f` is absolutely
continuous and nonvanishing on the interval, with derivative `V` at almost every point, then
`∫ t in a..b, V t / f t = log (f b) - log (f a)`. -/
theorem integral_div_eq_log_sub_log (hf : AbsolutelyContinuousOnInterval f a b)
    (h0 : ∀ t ∈ uIcc a b, f t ≠ 0) (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (V t) t) :
    ∫ t in a..b, V t / f t = Real.log (f b) - Real.log (f a) :=
  (hf.log h0).integral_eq_sub_of_ae_hasDerivAt (ae_hasDerivAt_log h0 hV)

end AbsolutelyContinuousOnInterval

namespace TauCeti.Probability

variable {f : ℝ → ℝ} {a x : ℝ}

/-- **Survival reconstruction from the hazard rate.** If `S` is absolutely continuous on the
interval between `a` and `x`, is positive there, and has derivative `-f` almost everywhere, then
the hazard rate `f / S` is interval integrable and
`S x = S a * exp (-∫ t in a..x, f t / S t)`. -/
theorem survival_eq_exp_integral_hazard {S : ℝ → ℝ}
    (hS : AbsolutelyContinuousOnInterval S a x) (hpos : ∀ t ∈ uIcc a x, 0 < S t)
    (hderiv : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt S (-f t) t) :
    IntervalIntegrable (fun t => f t / S t) volume a x ∧
      S x = S a * Real.exp (-∫ t in a..x, f t / S t) := by
  have hne : ∀ t ∈ uIcc a x, S t ≠ 0 := fun t ht => (hpos t ht).ne'
  have hint : IntervalIntegrable (fun t => f t / S t) volume a x := by
    have h : (fun t => f t / S t) = -fun t => -f t / S t := by
      ext t
      simp [neg_div]
    rw [h]
    exact (hS.intervalIntegrable_div_of_ae_hasDerivAt hne hderiv).neg
  refine ⟨hint, ?_⟩
  have h := hS.integral_div_eq_log_sub_log hne hderiv
  simp only [neg_div, intervalIntegral.integral_neg] at h
  have ha : 0 < S a := hpos a left_mem_uIcc
  have hx : 0 < S x := hpos x right_mem_uIcc
  rw [h, Real.exp_sub, Real.exp_log hx, Real.exp_log ha]
  field_simp

end TauCeti.Probability

/-- An indefinite interval integral in a real normed space is absolutely continuous on its
integrability interval, provided its base point belongs to that interval. -/
theorem IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ v in c..t, f v) a b := by
  have hn := hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ hn
  have he : ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    Filter.eventually_inf_principal.mpr (by simp)
  filter_upwards [he] with E hE
  apply Finset.sum_le_sum
  intro i hi
  have hx := hf.mono_set (uIcc_subset_uIcc hc (hE.1 i hi).1)
  have hy := hf.mono_set (uIcc_subset_uIcc hc (hE.1 i hi).2)
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left hx hy,
    Real.dist_eq, intervalIntegral.integral_interval_sub_left hx.norm hy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The primitive, based at a point of an interval `s`, of a function that is locally integrable on
`s` is locally absolutely continuous on `s`. -/
theorem MeasureTheory.LocallyIntegrableOn.locallyAbsolutelyContinuousOn_intervalIntegral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {s : Set ℝ} {t₀ : ℝ}
    (hf : LocallyIntegrableOn f s) (hs : s.OrdConnected) (ht₀ : t₀ ∈ s) :
    TauCeti.LocallyAbsolutelyContinuousOn (fun x ↦ ∫ r in t₀..x, f r) s := by
  refine hs.locallyAbsolutelyContinuousOn_iff.2 fun a ha b hb hab ↦ ?_
  -- The primitive is absolutely continuous on the hull of `a`, `b` and `t₀`.
  have hmin : min a t₀ ∈ s := min_rec' (· ∈ s) ha ht₀
  have hmax : max b t₀ ∈ s := max_rec' (· ∈ s) hb ht₀
  have hle : min a t₀ ≤ max b t₀ := (min_le_right _ _).trans (le_max_right _ _)
  refine ((hf.intervalIntegrable
    (hs.uIcc_subset hmin hmax)).absolutelyContinuousOnInterval_intervalIntegral' (c := t₀) ?_).mono
    ?_
  · rw [uIcc_of_le hle]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rw [uIcc_of_le hle, uIcc_of_le hab]
    exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)

namespace TauCeti

open Real

/-- **Integration by parts against `u ^ (-β)`.** Let `0 < a, 0 < T`, let `a` lie between `c` and
`T`, and let `u ^ β f(u)` be integrable between `c` and `T`. With `G(s) = ∫_c^s u ^ β f(u) du`,
`∫ₐ^T f = T ^ (-β) G(T) - a ^ (-β) G(a) + β ∫ₐ^T s ^ (-β - 1) G(s) ds`. -/
theorem intervalIntegral_eq_rpow_neg_smul_sub_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {β a c T : ℝ} (ha : 0 < a)
    (hT : 0 < T) (hac : a ∈ uIcc c T)
    (hf : IntervalIntegrable (fun u ↦ u ^ β • f u) volume c T) :
    ∫ u in a..T, f u = T ^ (-β) • (∫ u in c..T, u ^ β • f u) -
      a ^ (-β) • (∫ u in c..a, u ^ β • f u) +
      β • ∫ s in a..T, s ^ (-β - 1) • ∫ u in c..s, u ^ β • f u := by
  by_cases hE : CompleteSpace E
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hE]
  have hpos (x : ℝ) (hx : x ∈ uIcc a T) : 0 < x := (lt_min ha hT).trans_le hx.1
  have hsub : uIcc a T ⊆ uIcc c T := uIcc_subset_uIcc hac right_mem_uIcc
  have hφ : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x ^ (-β)) a T :=
    ContDiffOn.absolutelyContinuousOnInterval fun x hx ↦
      (contDiffAt_rpow_const_of_ne (hpos x hx).ne').contDiffWithinAt
  let G := fun s ↦ ∫ u in c..s, u ^ β • f u
  have hG : AbsolutelyContinuousOnInterval G a T :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono hsub
  have h := hφ.integral_smul_deriv_eq_deriv_smul_of_ae_hasDerivAt hG
    (f' := fun x ↦ -β * x ^ (-β - 1)) (g' := fun x ↦ x ^ β • f x)
    (ae_of_all _ fun x hx ↦ hasDerivAt_rpow_const (.inl (hpos x (uIoc_subset_uIcc hx)).ne'))
    (hf.ae_hasDerivAt_integral.mono fun _ hx hxI ↦
      hx (hsub (uIoc_subset_uIcc hxI)) c left_mem_uIcc)
  simp_rw [mul_smul, intervalIntegral.integral_smul, neg_smul, sub_neg_eq_add] at h
  refine Eq.trans (intervalIntegral.integral_congr ?_) h
  intro x hx
  simp only [rpow_neg (hpos x hx).le, inv_smul_smul₀ (rpow_pos_of_pos (hpos x hx) β).ne']

end TauCeti

/-- An interval integral with variable lower limit is absolutely continuous on the integrability
interval, provided its fixed upper limit belongs to that interval. -/
theorem IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral_left
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ v in t..c, f v) a b := by
  simpa only [intervalIntegral.integral_symm c, Pi.neg_def] using
    (hf.absolutelyContinuousOnInterval_intervalIntegral' hc).neg

/-- An interval integral with variable lower limit has derivative `-f t` at almost every `t` of
the integrability interval, provided its fixed upper limit belongs to that interval. -/
theorem IntervalIntegrable.ae_hasDerivAt_intervalIntegral_left
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F} {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t ↦ ∫ v in t..c, f v) (-f t) t := by
  filter_upwards [hf.ae_hasDerivAt_integral] with t ht hmem
  simpa only [intervalIntegral.integral_symm c, Pi.neg_def] using (ht hmem c hc).neg

/-- **The chain rule for an interval integral with variable lower limit.** If `k` is interval
integrable on `a..b`, `c, s ∈ uIcc a b`, and `φ` is `C¹` with derivative `φ'`, then
`φ (∫ r in s..c, k r) = φ 0 + ∫ r in s..c, k r * φ' (∫ u in r..c, k u)`. -/
theorem IntervalIntegrable.comp_intervalIntegral_left_eq_add_integral {k : ℝ → ℝ} {a b c : ℝ}
    (hk : IntervalIntegrable k volume a b) (hc : c ∈ uIcc a b) {φ φ' : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ' : ∀ x, HasDerivAt φ (φ' x) x) {s : ℝ} (hs : s ∈ uIcc a b) :
    φ (∫ r in s..c, k r) = φ 0 + ∫ r in s..c, k r * φ' (∫ u in r..c, k u) := by
  have hsub : uIcc s c ⊆ uIcc a b := uIcc_subset_uIcc hs hc
  have hac : AbsolutelyContinuousOnInterval (φ ∘ fun s ↦ ∫ r in s..c, k r) s c :=
    ((hk.absolutelyContinuousOnInterval_intervalIntegral_left hc).mono hsub).comp_of_contDiffAt
      fun x _ ↦ hφ.contDiffAt
  have hint := hac.integral_eq_sub_of_ae_hasDerivAt
    (V := fun r ↦ φ' (∫ u in r..c, k u) * -k r) ?_
  · simp only [Function.comp_apply, intervalIntegral.integral_same] at hint
    rw [← sub_eq_iff_eq_add', ← neg_sub, ← hint, ← intervalIntegral.integral_neg]
    congr 1
    ext r
    ring
  · filter_upwards [hk.ae_hasDerivAt_intervalIntegral_left hc] with r hr hmem
    exact (hφ' _).comp r (hr (hsub (uIoc_subset_uIcc hmem)))

namespace AbsolutelyContinuousOnInterval

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {Φ : ℝ → F →L[ℝ] G} {v v' : ℝ → F} {a b : ℝ}

/-- **The fundamental theorem of calculus for `Φ v`**, for an absolutely continuous curve `v`
with derivative `v'` almost everywhere and a factor `Φ` that is `C¹` on `[a, b]`: on `[a, b]`,
`Φ t (v t) = Φ a (v a) + ∫ s in a..t, Φ' s (v s) + Φ s (v' s)`. -/
theorem clm_apply_eq_add_intervalIntegral
    (hv : AbsolutelyContinuousOnInterval v a b) (hab : a ≤ b)
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hvd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt v (v' t) t) :
    ∀ t ∈ Icc a b, Φ t (v t) = Φ a (v a) + ∫ s in a..t, (deriv Φ s (v s) + Φ s (v' s)) := by
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab])
  have hwac : AbsolutelyContinuousOnInterval (fun t ↦ Φ t (v t)) a b :=
    (ContDiffOn.absolutelyContinuousOnInterval (uIcc_of_le hab ▸ hΦ)).clm_apply hv
  rw [(hwac.mono hsub).integral_eq_sub_of_ae_hasDerivAt ?_, add_sub_cancel]
  filter_upwards [hvd, volume.ae_ne b] with s hvs hsb hs
  rw [uIoc_of_le ht.1] at hs
  have hsI : s ∈ Ioo a b := ⟨hs.1, lt_of_le_of_ne (hs.2.trans ht.2) hsb⟩
  exact ((hΦ.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hsI)).differentiableAt
    (Icc_mem_nhds hsI.1 hsI.2)).hasDerivAt.clm_apply
    (hvs (uIoc_of_le hab ▸ Ioo_subset_Ioc_self hsI))

end AbsolutelyContinuousOnInterval

/-- **The fundamental theorem of calculus along a primitive.** Let `γ` be a primitive of an interval
integrable function `V` between `a` and `b`, with values in a real Banach space, and let `φ` be of
class `C¹`. Then `∫ x in s..t, fderiv ℝ φ (γ x) (V x) = φ (γ t) - φ (γ s)` for all `s` and `t`
between `a` and `b`, in either order. -/
theorem IntervalIntegrable.integral_fderiv_apply_eq_sub_of_eq_add_integral {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {γ V : ℝ → F} {a b s t : ℝ}
    (hV : IntervalIntegrable V volume a b) (hγ : ∀ x ∈ uIcc a b, γ x = γ a + ∫ u in a..x, V u)
    {φ : F → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    ∫ x in s..t, fderiv ℝ φ (γ x) (V x) = φ (γ t) - φ (γ s) := by
  have hsub : uIcc s t ⊆ uIcc a b := uIcc_subset_uIcc hs ht
  have hac := (hV.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono hsub
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ γ a) s t :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have h := (hconst.fun_add hac).integral_fderiv_apply_eq_sub (V := V) (by
    filter_upwards [hV.ae_hasDerivAt_integral] with x hx hmem
    exact (hx (hsub (uIoc_subset_uIcc hmem)) a left_mem_uIcc).const_add (γ a)) hφ
  rw [← hγ t ht, ← hγ s hs] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun x hx ↦ by simp only [← hγ x (hsub hx)]

/-- For `g` interval integrable on `c..d`, with primitive `G s = ∫ u in c..s, g u`, and a real
exponent `q ≥ 0`, the integral of `g * G ^ q` over `c..d` is `G d ^ (q + 1) / (q + 1)`, whatever
the order of `c` and `d`. This is the real-exponent form of
`IntervalIntegrable.integral_mul_pow_integral`. -/
theorem IntervalIntegrable.integral_mul_rpow_integral {g : ℝ → ℝ} {c d : ℝ}
    (hg : IntervalIntegrable g volume c d) {q : ℝ} (hq : 0 ≤ q) :
    ∫ s in c..d, g s * (∫ u in c..s, g u) ^ q = (∫ u in c..d, g u) ^ (q + 1) / (q + 1) := by
  -- The chain-rule FTC for `x ↦ x ^ (q + 1)`, which is `C¹` as `q + 1 ≥ 1`, along the primitive.
  have hq1 : (1 : ℝ) ≤ q + 1 := by linarith
  have hV : ∀ᵐ s, s ∈ uIoc c d → HasDerivAt (fun s ↦ ∫ u in c..s, g u) (g s) s := by
    filter_upwards [hg.ae_hasDerivAt_integral] with s hs hsI
    exact hs (uIoc_subset_uIcc hsI) c left_mem_uIcc
  have h := (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    ).integral_fderiv_apply_eq_sub hV (Real.contDiff_rpow_const_of_le (n := 1)
      (by exact_mod_cast hq1))
  simp only [fderiv_eq_smul_deriv, Real.deriv_rpow_const, add_sub_cancel_right, smul_eq_mul,
    mul_left_comm _ (q + 1), intervalIntegral.integral_const_mul, intervalIntegral.integral_same,
    Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero] at h
  rw [← h]
  field_simp

/-- For `g` interval integrable on `c..d`, with primitive `G s = ∫ u in c..s, g u`, the integral
of `g * G ^ k` over `c..d` is `G d ^ (k + 1) / (k + 1)`, whatever the order of `c` and `d`. This
is the finite-interval form of `MeasureTheory.IntegrableOn.integral_Ioi_mul_pow_integral_Ioi`;
it gives the factorial decay of the Picard iterates of linear equations with integrable
coefficients. -/
theorem IntervalIntegrable.integral_mul_pow_integral {g : ℝ → ℝ} {c d : ℝ}
    (hg : IntervalIntegrable g volume c d) (k : ℕ) :
    ∫ s in c..d, g s * (∫ u in c..s, g u) ^ k = (∫ u in c..d, g u) ^ (k + 1) / (k + 1) := by
  have h := hg.integral_mul_rpow_integral k.cast_nonneg
  rw [← Nat.cast_one, ← Nat.cast_add] at h
  simp only [Real.rpow_natCast] at h
  rwa [Nat.cast_add, Nat.cast_one] at h

/-- Integrating the primitive of `‖f‖` against `‖f‖` gives half the square of the integral
of `‖f‖`, expressed using lower integrals on `(a, b]`. -/
theorem IntervalIntegrable.lintegral_ofReal_integral_norm_mul_eNorm
    {G : Type*} [SeminormedAddGroup G] {f : ℝ → G} {a b : ℝ}
    (hf : IntervalIntegrable (fun t ↦ ‖f t‖) volume a b) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (∫ t in a..x, ‖f t‖) * ‖f x‖ₑ =
      (∫⁻ x in Ioc a b, ‖f x‖ₑ) ^ 2 / 2 := by
  rcases lt_or_ge b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab.le)]
  have hHi : IntervalIntegrable (fun x ↦ ‖f x‖ * ∫ t in a..x, ‖f t‖) volume a b :=
    hf.mul_continuousOn (hf.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).continuousOn
  have hH0 (x : ℝ) (hx : a ≤ x) : 0 ≤ ∫ t in a..x, ‖f t‖ :=
    intervalIntegral.integral_nonneg hx fun t _ ↦ norm_nonneg _
  have hD : ∫⁻ x in Ioc a b, ‖f x‖ₑ = ENNReal.ofReal (∫ t in a..b, ‖f t‖) := by
    rw [intervalIntegral.integral_of_le hab]
    rw [ofReal_integral_eq_lintegral_ofReal hf.1 (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simp only [ofReal_norm]
  have hHH := hf.integral_mul_pow_integral 1
  norm_num only [pow_one] at hHH
  rw [hD, ← ENNReal.ofReal_pow (hH0 b hab), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos two_pos, ← hHH, intervalIntegral.integral_of_le hab]
  simpa only [mul_comm] using
    (TauCeti.MeasureTheory.ofReal_integral_norm_mul_eq_lintegral_eNorm_mul
      (f := f) (g := fun x ↦ ∫ t in a..x, ‖f t‖) hHi.1
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hH0 x hx.1.le)).symm

/-- For `g` interval integrable and almost everywhere nonnegative between `c` and `d`, with
primitive `G s = ∫ u in c..s, g u`, the integral of `g * |G| ^ k` over `c..d` has absolute value
`|G d| ^ (k + 1) / (k + 1)`, whatever the order of `c` and `d`. -/
theorem IntervalIntegrable.abs_integral_mul_abs_pow_integral {g : ℝ → ℝ} {c d : ℝ}
    (hg : IntervalIntegrable g volume c d) (hg₀ : ∀ᵐ s ∂volume.restrict (uIcc c d), 0 ≤ g s)
    (k : ℕ) :
    |∫ s in c..d, g s * |∫ u in c..s, g u| ^ k| = |∫ u in c..d, g u| ^ (k + 1) / (k + 1) := by
  set G : ℝ → ℝ := fun s ↦ ∫ u in c..s, g u
  -- `G` has a constant sign `σ` between `c` and `d`.
  obtain ⟨σ, hσ, hG⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ s ∈ uIcc c d, |G s| = σ * G s := by
    rcases le_total c d with h | h
    · rw [uIcc_of_le h] at hg₀
      refine ⟨1, abs_one, fun s hs ↦ ?_⟩
      rw [uIcc_of_le h] at hs
      rw [one_mul, abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hs.1
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hg₀))]
    · rw [uIcc_of_ge h] at hg₀
      refine ⟨-1, by simp, fun s hs ↦ ?_⟩
      rw [uIcc_of_ge h] at hs
      rw [neg_one_mul, abs_of_nonpos]
      simp only [G]
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg_of_ae_restrict hs.2
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hg₀)
  have h : ∫ s in c..d, g s * |G s| ^ k = σ ^ k * ∫ s in c..d, g s * G s ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp only [hG s hs, mul_pow]
    ring
  rw [h, hg.integral_mul_pow_integral]
  simp [abs_mul, abs_div, abs_pow, hσ, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]

namespace TauCeti

open _root_.intervalIntegral
open scoped Nat

/-- With `Λ s = ∫ r in t₀..s, ‖M r‖` for a function `M` into a normed group, the integral of
`‖M‖ |Λ| ^ n` from `t₀` to `t` is `|Λ t| ^ (n + 1) / (n + 1)`, in either order of `t₀` and `t`. -/
theorem abs_integral_norm_mul_abs_pow {G : Type*} [NormedAddCommGroup G] {M : ℝ → G} {t₀ t : ℝ}
    (hM : IntervalIntegrable (fun s ↦ ‖M s‖) volume t₀ t) (n : ℕ) :
    |∫ s in t₀..t, ‖M s‖ * |∫ r in t₀..s, ‖M r‖| ^ n| =
      |∫ s in t₀..t, ‖M s‖| ^ (n + 1) / (n + 1) :=
  hM.abs_integral_mul_abs_pow_integral (.of_forall fun _ ↦ norm_nonneg _) n

/-- **The inductive step of a factorial bound.** With `Λ r = ∫ u in t₀..r, ‖M u‖` for a function
`M` into a normed group, if `‖f r‖ ≤ ‖M r‖ * (|Λ r| ^ n / n! * K)` for almost every `r` between
`t₀` and `t`, with `0 ≤ K`, then `‖∫ r in t₀..t, f r‖ ≤ |Λ t| ^ (n + 1) / (n + 1)! * K`. -/
theorem norm_integral_le_abs_integral_norm_pow_div_factorial_mul {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] {f : ℝ → F} {M : ℝ → G}
    {t₀ t K : ℝ} (hK : 0 ≤ K) (hM : IntervalIntegrable (fun s ↦ ‖M s‖) volume t₀ t) {n : ℕ}
    (hf : ∀ᵐ r ∂volume.restrict (uIoc t₀ t),
      ‖f r‖ ≤ ‖M r‖ * (|∫ u in t₀..r, ‖M u‖| ^ n / n ! * K)) :
    ‖∫ r in t₀..t, f r‖ ≤ |∫ r in t₀..t, ‖M r‖| ^ (n + 1) / (n + 1)! * K := by
  refine (norm_integral_le_abs_of_norm_le hf (hM.mul_continuousOn
    ((((continuousOn_primitive_interval' hM left_mem_uIcc).abs.pow n).div_const _).mul
      continuousOn_const))).trans_eq ?_
  have : (fun s ↦ ‖M s‖ * (|∫ r in t₀..s, ‖M r‖| ^ n / n ! * K)) =
      fun s ↦ K / n ! * (‖M s‖ * |∫ r in t₀..s, ‖M r‖| ^ n) := by
    ext s
    ring
  rw [this, intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_integral_norm_mul_abs_pow hM, Nat.factorial_succ]
  push_cast
  field_simp

end TauCeti

/-- A continuous curve with an integrable derivative outside a countable exceptional set is
absolutely continuous on its parameter interval. -/
theorem ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {a b : ℝ} {s : Set ℝ} (hf : ContinuousOn f (uIcc a b))
    (hs : s.Countable)
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume a b) : AbsolutelyContinuousOnInterval f a b := by
  -- Embed `F` isometrically in its completion, where the fundamental theorem of calculus holds.
  let L : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hL : Isometry L := (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := F)).isometry
  rw [← hL.absolutelyContinuousOnInterval_comp_iff]
  have hf : ContinuousOn (L ∘ f) (uIcc a b) := L.continuous.comp_continuousOn hf
  have hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, HasDerivAt (L ∘ f) (L (f' t)) t :=
    fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hi : IntervalIntegrable (L ∘ f') volume a b := by
    rw [intervalIntegrable_iff] at hi ⊢
    exact L.integrable_comp hi
  have hbase : min a b ∈ uIcc a b := ⟨le_rfl, min_le_max⟩
  have hI := hi.absolutelyContinuousOnInterval_intervalIntegral' hbase
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ L (f (min a b))) a b :=
    (LipschitzWith.const (L (f (min a b)))).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.add hI).congr
  intro t ht
  have hsub : uIcc (min a b) t ⊆ uIcc a b := uIcc_subset_uIcc hbase ht
  have hFTC := integral_eq_of_hasDerivAt_off_countable (L ∘ f) (L ∘ f') hs (hf.mono hsub)
    (fun u hu ↦ hd u ⟨⟨by simpa only [min_eq_left ht.1] using hu.1.1,
      (by simpa only [max_eq_right ht.1] using hu.1.2 : u < t).trans_le ht.2⟩, hu.2⟩)
    (hi.mono_set hsub)
  simp only [Pi.add_apply, Function.comp_apply] at hFTC ⊢
  rw [hFTC]
  abel

namespace TauCeti.intervalIntegral

/-! ### Square of a primitive and sum-of-squares energy identities -/

/-- If `f : ℝ → A` is interval integrable on `t₀..a` and `t₀..b`, then
`s ↦ f s * (c + ∫ u in t₀..s, f u ∂μ)` is interval integrable on `a..b`. -/
theorem intervalIntegrable_mul_add_integral {A : Type*} [NormedRing A] [NormedSpace ℝ A]
    {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → A} (c : A) {t₀ a b : ℝ}
    (hfa : IntervalIntegrable f μ t₀ a) (hfb : IntervalIntegrable f μ t₀ b) :
    IntervalIntegrable (fun s ↦ f s * (c + ∫ u in t₀..s, f u ∂μ)) μ a b := by
  have hfab : IntervalIntegrable f μ a b := hfa.symm.trans hfb
  have hcont : ContinuousOn (fun s ↦ c + ∫ u in t₀..s, f u ∂μ) (uIcc a b) := by
    refine ((continuousOn_const (c := c + ∫ u in t₀..a, f u ∂μ)).add
      (_root_.intervalIntegral.continuousOn_primitive_interval'
        (a := a) hfab left_mem_uIcc)).congr fun s hs ↦ ?_
    rw [Pi.add_apply, add_assoc, _root_.intervalIntegral.integral_add_adjacent_intervals hfa
      (hfab.mono_set (uIcc_subset_uIcc_left hs))]
  exact hfab.mul_continuousOn hcont

/-- **Integration by parts for the square of an indefinite integral.** If `f : ℝ → A` is interval
integrable on `t₀..a` and `t₀..b` with values in a finite-dimensional commutative real normed
algebra `A`, then
`(c + ∫ s in t₀..b, f s) ^ 2 - (c + ∫ s in t₀..a, f s) ^ 2 =
  2 * ∫ s in a..b, f s * (c + ∫ u in t₀..s, f u)`. -/
theorem sq_add_integral_sub_sq {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {f : ℝ → A} (c : A) {t₀ a b : ℝ}
    (hfa : IntervalIntegrable f volume t₀ a) (hfb : IntervalIntegrable f volume t₀ b) :
    (c + ∫ s in t₀..b, f s) ^ 2 - (c + ∫ s in t₀..a, f s) ^ 2 =
      2 * ∫ s in a..b, f s * (c + ∫ u in t₀..s, f u) := by
  -- Re-center the primitive at `a` using additivity so all derivatives live on `uIcc a b`.
  have hfab : IntervalIntegrable f volume a b := hfa.symm.trans hfb
  let c' : A := c + ∫ u in t₀..a, f u
  let g : ℝ → A := fun u ↦ c' + ∫ s in a..u, f s
  have hsplit : ∀ s ∈ uIcc a b, g s = c + ∫ u in t₀..s, f u := fun s hs ↦ by
    simp only [g, c', add_assoc, _root_.intervalIntegral.integral_add_adjacent_intervals hfa
      (hfab.mono_set (uIcc_subset_uIcc_left hs))]
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    (LipschitzWith.const c').lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hfab.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hg_deriv : ∀ᵐ u, u ∈ uIoc a b → HasDerivAt g (f u) u := by
    filter_upwards [hfab.ae_hasDerivAt_integral] with u hu hmem
    exact (hu (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add c'
  have hibp := hg_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hg_deriv hg_deriv
  have hcomm : (∫ s in a..b, g s * f s) = ∫ s in a..b, f s * g s :=
    _root_.intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  have hcongr : (∫ s in a..b, f s * g s) = ∫ s in a..b, f s * (c + ∫ u in t₀..s, f u) :=
    _root_.intervalIntegral.integral_congr fun s hs ↦ by rw [hsplit s hs]
  rw [← hsplit b right_mem_uIcc, ← hsplit a left_mem_uIcc, ← hcongr, pow_two, pow_two, two_mul]
  rw [hcomm] at hibp
  exact (eq_sub_iff_add_eq.1 hibp).symm

/-- If `X = x + w + ∫ u in t₀..t, F u ∂μ` and `Y = y + w + ∫ u in t₀..t, G u ∂μ` with `F` and `G`
interval integrable on `t₀..t`, then the shared additive term `w` cancels:
`X - Y = (x - y) + ∫ u in t₀..t, (F u - G u) ∂μ`. -/
theorem sub_eq_add_integral_sub_of_eq_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {x y w X Y : E} {F G : ℝ → E} {t₀ t : ℝ}
    (hF : IntervalIntegrable F μ t₀ t) (hG : IntervalIntegrable G μ t₀ t)
    (hX : X = x + w + ∫ u in t₀..t, F u ∂μ) (hY : Y = y + w + ∫ u in t₀..t, G u ∂μ) :
    X - Y = (x - y) + ∫ u in t₀..t, (F u - G u) ∂μ := by
  rw [_root_.intervalIntegral.integral_sub hF hG, hX, hY]
  abel

/-- On `uIoc t₁ t₂`, if `X` and `Y` satisfy two integral equations sharing an additive driving
term `w`, then `u ↦ (F u - G u) * (X u - Y u)` is interval integrable on `t₁..t₂` because `w`
cancels and `X - Y` agrees with the continuous indefinite integral of `F - G`. -/
theorem intervalIntegrable_sub_mul_sub_of_eq_add_integral {A : Type*} [NormedRing A]
    [NormedSpace ℝ A] {μ : Measure ℝ} [NullSingletonClass μ] {x y : A} {w X Y F G : ℝ → A}
    {t₀ t₁ t₂ : ℝ}
    (hF₁ : IntervalIntegrable F μ t₀ t₁) (hF₂ : IntervalIntegrable F μ t₀ t₂)
    (hG₁ : IntervalIntegrable G μ t₀ t₁) (hG₂ : IntervalIntegrable G μ t₀ t₂)
    (hX : ∀ t ∈ uIoc t₁ t₂, X t = x + w t + ∫ u in t₀..t, F u ∂μ)
    (hY : ∀ t ∈ uIoc t₁ t₂, Y t = y + w t + ∫ u in t₀..t, G u ∂μ) :
    IntervalIntegrable (fun u ↦ (F u - G u) * (X u - Y u)) μ t₁ t₂ := by
  refine (intervalIntegrable_mul_add_integral (x - y) (hF₁.sub hG₁) (hF₂.sub hG₂)).congr
    fun t ht ↦ ?_
  have hsub : uIcc t₁ t ⊆ uIcc t₁ t₂ := uIcc_subset_uIcc_left (uIoc_subset_uIcc ht)
  rw [← sub_eq_add_integral_sub_of_eq_add_integral
    (hF₁.trans ((hF₁.symm.trans hF₂).mono_set hsub))
    (hG₁.trans ((hG₁.symm.trans hG₂).mono_set hsub)) (hX t ht) (hY t ht)]

/-- **Square-difference identity for two integral equations sharing an additive driving term.**
If `X` and `Y` take values in a finite-dimensional commutative real normed algebra `A` and satisfy
`X t = x + w t + ∫ u in t₀..t, F u` and `Y t = y + w t + ∫ u in t₀..t, G u` for all
`t ∈ uIcc t₁ t₂`, with `F` and `G` interval integrable on `t₀..t₁` and `t₀..t₂`, then
`(X t₂ - Y t₂) ^ 2 - (X t₁ - Y t₁) ^ 2 = 2 * ∫ u in t₁..t₂, (F u - G u) * (X u - Y u)`. -/
theorem sub_sq_sub_sub_sq_eq_of_eq_add_integral {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {x y : A} {w X Y F G : ℝ → A} {t₀ t₁ t₂ : ℝ}
    (hF₁ : IntervalIntegrable F volume t₀ t₁) (hF₂ : IntervalIntegrable F volume t₀ t₂)
    (hG₁ : IntervalIntegrable G volume t₀ t₁) (hG₂ : IntervalIntegrable G volume t₀ t₂)
    (hX : ∀ t ∈ uIcc t₁ t₂, X t = x + w t + ∫ u in t₀..t, F u)
    (hY : ∀ t ∈ uIcc t₁ t₂, Y t = y + w t + ∫ u in t₀..t, G u) :
    (X t₂ - Y t₂) ^ 2 - (X t₁ - Y t₁) ^ 2 =
      2 * ∫ u in t₁..t₂, (F u - G u) * (X u - Y u) := by
  have hsub (t : ℝ) (ht : t ∈ uIcc t₁ t₂) : X t - Y t = (x - y) + ∫ u in t₀..t, (F u - G u) :=
    sub_eq_add_integral_sub_of_eq_add_integral
      (hF₁.trans ((hF₁.symm.trans hF₂).mono_set (uIcc_subset_uIcc_left ht)))
      (hG₁.trans ((hG₁.symm.trans hG₂).mono_set (uIcc_subset_uIcc_left ht)))
      (hX t ht) (hY t ht)
  rw [hsub t₂ right_mem_uIcc, hsub t₁ left_mem_uIcc,
    sq_add_integral_sub_sq (x - y) (hF₁.sub hG₁) (hF₂.sub hG₂)]
  congr 1
  exact _root_.intervalIntegral.integral_congr fun u hu ↦ by rw [← hsub u hu]

/-- **Sum-of-squares energy identity for two integral equations sharing an additive driving term.**
If `X` and `Y` take values in `ι → A` for a finite-dimensional commutative real normed algebra `A`
and satisfy `X t i = x i + w t i + ∫ u in t₀..t, F u i` and
`Y t i = y i + w t i + ∫ u in t₀..t, G u i` for all `t ∈ uIcc t₁ t₂` and `i ∈ s`, with `F · i`
and `G · i` interval integrable on `t₀..t₁` and `t₀..t₂`, then the change in
`∑ i ∈ s, (X t i - Y t i) ^ 2` from `t₁` to `t₂` equals twice the integrated drift-difference
pairing `∫ u in t₁..t₂, ∑ i ∈ s, (F u i - G u i) * (X u i - Y u i)`.
No continuity assumption on `X`, `Y`, or `w` is needed because the shared `w` cancels.
For `A = ℝ`, this is the `ℓ²`-energy identity. -/
theorem sum_sub_sq_eq_of_eq_add_integral {ι A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] (s : Finset ι) {x y : ι → A} {w X Y F G : ℝ → ι → A} {t₀ t₁ t₂ : ℝ}
    (hF₁ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ F u i) volume t₀ t₁)
    (hF₂ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ F u i) volume t₀ t₂)
    (hG₁ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ G u i) volume t₀ t₁)
    (hG₂ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ G u i) volume t₀ t₂)
    (hX : ∀ t ∈ uIcc t₁ t₂, ∀ i ∈ s, X t i = x i + w t i + ∫ u in t₀..t, F u i)
    (hY : ∀ t ∈ uIcc t₁ t₂, ∀ i ∈ s, Y t i = y i + w t i + ∫ u in t₀..t, G u i) :
    ∑ i ∈ s, (X t₂ i - Y t₂ i) ^ 2 - ∑ i ∈ s, (X t₁ i - Y t₁ i) ^ 2 =
      2 * ∫ u in t₁..t₂, ∑ i ∈ s, (F u i - G u i) * (X u i - Y u i) := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i hi ↦ sub_sq_sub_sub_sq_eq_of_eq_add_integral
      (hF₁ i hi) (hF₂ i hi) (hG₁ i hi) (hG₂ i hi)
      (fun t ht ↦ hX t ht i hi) (fun t ht ↦ hY t ht i hi),
    ← Finset.mul_sum,
    ← _root_.intervalIntegral.integral_finsetSum fun i hi ↦
      intervalIntegrable_sub_mul_sub_of_eq_add_integral (hF₁ i hi) (hF₂ i hi) (hG₁ i hi) (hG₂ i hi)
        (fun t ht ↦ hX t (uIoc_subset_uIcc ht) i hi)
        (fun t ht ↦ hY t (uIoc_subset_uIcc ht) i hi)]

/-- **`ℓ²`-dissipation for two integral equations sharing an additive driving term.**
Under the hypotheses of `sum_sub_sq_eq_of_eq_add_integral` with `t₁ ≤ t₂`, if the drift-difference
pairing is nonpositive on `(t₁, t₂)`, then
`∑ i ∈ s, (X t₂ i - Y t₂ i) ^ 2 ≤ ∑ i ∈ s, (X t₁ i - Y t₁ i) ^ 2`. -/
theorem sum_sub_sq_le_of_eq_add_integral {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    {w X Y F G : ℝ → ι → ℝ} {t₀ t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hF₁ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ F u i) volume t₀ t₁)
    (hF₂ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ F u i) volume t₀ t₂)
    (hG₁ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ G u i) volume t₀ t₁)
    (hG₂ : ∀ i ∈ s, IntervalIntegrable (fun u ↦ G u i) volume t₀ t₂)
    (hX : ∀ t ∈ uIcc t₁ t₂, ∀ i ∈ s, X t i = x i + w t i + ∫ u in t₀..t, F u i)
    (hY : ∀ t ∈ uIcc t₁ t₂, ∀ i ∈ s, Y t i = y i + w t i + ∫ u in t₀..t, G u i)
    (hnonpos : ∀ u ∈ Ioo t₁ t₂, ∑ i ∈ s, (F u i - G u i) * (X u i - Y u i) ≤ 0) :
    ∑ i ∈ s, (X t₂ i - Y t₂ i) ^ 2 ≤ ∑ i ∈ s, (X t₁ i - Y t₁ i) ^ 2 := by
  have hid := sum_sub_sq_eq_of_eq_add_integral s hF₁ hF₂ hG₁ hG₂ hX hY
  have hint : IntervalIntegrable
      (fun u ↦ ∑ i ∈ s, (F u i - G u i) * (X u i - Y u i)) volume t₁ t₂ :=
    (IntervalIntegrable.sum s fun i hi ↦
      intervalIntegrable_sub_mul_sub_of_eq_add_integral (hF₁ i hi) (hF₂ i hi) (hG₁ i hi) (hG₂ i hi)
        (fun t ht ↦ hX t (uIoc_subset_uIcc ht) i hi)
        (fun t ht ↦ hY t (uIoc_subset_uIcc ht) i hi)).congr
      fun u _ ↦ Finset.sum_apply u s _
  have hint_nonpos :
      ∫ u in t₁..t₂, ∑ i ∈ s, (F u i - G u i) * (X u i - Y u i) ≤ 0 := by
    rw [← _root_.intervalIntegral.integral_zero (a := t₁) (b := t₂)]
    exact _root_.intervalIntegral.integral_mono_on_of_le_Ioo ht hint intervalIntegrable_const
      hnonpos
  exact sub_nonpos.mp (hid ▸ mul_nonpos_of_nonneg_of_nonpos zero_le_two hint_nonpos)

end TauCeti.intervalIntegral
