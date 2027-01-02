/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.StrictMono
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Basic facts about moments and moment-generating functions

This file supplements Mathlib's basic API for moments and moment-generating functions.

## Main results

* `AEMeasurable.mgf_le_tilt`: comparison of three exponential tilts for a finite measure.

* `TauCeti.mgf_zero_eq_one_iff`: the moment-generating function of any real-valued statistic
  equals `1` at zero if and only if the measure is a probability measure.
* `TauCeti.zero_mem_integrableExpSet_iff`: a measure has an exponential moment at `0` if and only
  if it is finite.
* `ProbabilityTheory.HasLaw.mgf_eq`: a moment-generating function can be computed on the law of a
  random variable.
* `ProbabilityTheory.HasLaw.cgf_eq`: a cumulant-generating function can be computed on the law of a
  random variable.
* `ProbabilityTheory.HasLaw.mgf_comp` and `ProbabilityTheory.HasLaw.cgf_comp`: the same for a
  real observable of a random variable with values in any measurable space.
* `ProbabilityTheory.HasLaw.variance_comp`: the variance of a real observable of a random variable
  can be computed on the law of the variable.
* `TauCeti.centralMoment_eq_integral_sub_pow`: the central moment of a variable with known mean
  `m` is the integral of `(X - m) ^ n`.
* `TauCeti.integral_sub_pow_eq_sum_moment`: the binomial expansion of `∫ (X - c) ^ n` into the
  moments of `X`.
* `MeasureTheory.Measure.integral_pow_map_const_mul`: the moments of a dilation of a measure on
  `ℝ`: `∫ xⁿ d(μ ∘ (c ·)⁻¹) = cⁿ ∫ xⁿ dμ`.
* `TauCeti.integral_add_mul_sq`: the second moment of an affine function of a square-integrable
  random variable, `E (a + b X)² = a² + 2 a b E X + b² E X²`.
* `TauCeti.mgf_lt_measureReal_univ_of_nonneg_of_neg`: under a finite measure, the
  moment-generating function of a nonnegative random variable that is not almost surely zero is
  strictly less than its value `μ.real Set.univ` at zero at every negative argument.
* `TauCeti.mgf_id_conv`: the moment-generating function of a convolution of two s-finite measures
  on `ℝ` is the product of their moment-generating functions.  This is the transform side of
  `MeasureTheory.Measure.conv`, the companion of `MeasureTheory.charFun_conv`.
* `TauCeti.ofReal_mgf_eq_lintegral`, `TauCeti.mgf_eq_toReal_lintegral`: the moment-generating
  function as the extended integral `∫⁻ ω, ENNReal.ofReal (exp (t X ω)) ∂μ`.
* `TauCeti.sum_integral_sq_eq_zero_iff`: the second moments of finitely many random variables with
  integrable squares sum to zero if and only if the variables all vanish almost surely.
* `ProbabilityTheory.measureReal_abs_ge_le_exp_mul_mgf_add_mgf_neg`: the two-sided Chernoff bound
  `μ {ε ≤ |X|} ≤ exp (-t ε) (E exp (t X) + E exp (-t X))` at a rate `t ≥ 0`.
* `ProbabilityTheory.iIndepFun.mgf_sum_of_aemeasurable`: the moment-generating function of a finite
  sum of independent variables is the product of the factors, needing a.e. measurability only on
  the summation set.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_fun_sum`: the exponential of a finite sum of
  independent variables is integrable when each factor is, with no measurability hypothesis.
* `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_sum`: exponential MGF bound for a finite sum of
  independent variables from coordinatewise exponential bounds.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum_sub_const` and
  `ProbabilityTheory.iIndepFun.mgf_sum_sub_const_le_exp_sum`: exponential integrability and
  MGF bound for a finite shifted sum of independent variables.
* `TauCeti.ofReal_mgf_sub_integral_le_lintegral`: symmetrization by Jensen's inequality, the
  moment-generating function of `f - 𝔼 f` is at most `∫∫ exp (t (f x - f y)) dμ(x) dμ(y)`.
* `TauCeti.memLp_exp_iff_integrable_exp_mul`: for `p > 0`, `exp Z` lies in `Lᵖ` if and only if
  `exp (p Z)` is integrable.
* `TauCeti.integrable_exp_mul_sum_of_integrable_exp_mul`: by Hölder's inequality,
  `exp (t ∑ i ∈ s, X i)` is integrable when each `exp (p i t X i)` is, for exponents with
  `∑ i ∈ s, (p i)⁻¹ = 1`, without independence.
* `TauCeti.integrable_exp_mul_add_of_integrable_exp_two_mul`: `exp (θ (X + Y))` is integrable
  when `exp (2θX)` and `exp (2θY)` are, without independence.
* `TauCeti.mgf_add_le_sqrt_mgf_two_mul_mul`: by the Cauchy-Schwarz inequality,
  `mgf (X + Y) μ θ ≤ √(mgf X μ (2θ) * mgf Y μ (2θ))` without independence.
* `TauCeti.mgf_add_le_of_mgf_two_mul_le`, `TauCeti.mgf_add_le_exp_half_add`: its AM-GM and
  exponential consequences.
* `TauCeti.integrable_exp_mul_and_mgf_add_le_of_condExp_exp_mul_le`: let `S` be almost everywhere
  strongly measurable for a sub-σ-algebra `m`, and let the exponentials of `t S` and `t X` be
  integrable. If the conditional exponential moment of `X` given `m` at the rate `t` is at most `K`,
  then `exp (t (S + X))` is integrable and its integral is at most `K` times that of `exp (t S)`.
* `ProbabilityTheory.integrable_exp_mul_sub_const_iff`: shifting a variable by a constant preserves
  integrability of `exp (t * X)`.
* `ProbabilityTheory.mgf_sub_const`: `mgf (fun ω ↦ X ω - c) μ t = exp (-(t * c)) * mgf X μ t`.
* `ProbabilityTheory.IndepFun.mgf_sub`: for independent `X` and `Y`,
  `mgf (fun ω ↦ X ω - Y ω) μ t = mgf X μ t * mgf Y μ (-t)`.
* `AEMeasurable.lintegral_ofReal_exp_mul_sub_sub_one_le_add_tsum`: Lebesgue-integral exponential
  remainder series bound for `0 ≤ t`.
* `TauCeti.mgf_sub_integral_le_exp_integral_exp_mul_sub_sub_one`: centred MGF bound by
  `exp (E (exp (t * Y) - t * Y - 1))`.
* `TauCeti.exp_mul_integral_le_mgf`: Jensen's inequality `exp (t E X) ≤ E exp (t X)` under a
  probability measure.
* `TauCeti.ofReal_exp_integral_le_lintegral_ofReal_exp`: its lower-integral form
  `exp (E X) ≤ ∫⁻ exp X`, with no integrability assumption on `exp X`.
* `TauCeti.tendsto_mgf_sub_one_div_nhdsGT_zero` and `TauCeti.tendsto_cgf_div_nhdsGT_zero`: the
  right derivatives of the moment and cumulant generating functions at `0` are the mean, when
  `exp (t₀ X)` is integrable for some `t₀ > 0`, with no exponential moment at negative arguments.
* `MeasureTheory.MemLp.tendsto_mgf_sub_sub_div_sq_nhdsGT_zero`: the second-order expansion
  `mgf X μ t = μ(Ω) + t E X + t² E X² / 2 + o(t²)` as `t → 0⁺`, under the same condition for a
  square-integrable `X`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- A random variable with a given law has the same moment-generating function as that law. -/
theorem _root_.ProbabilityTheory.HasLaw.mgf_eq {ν : Measure ℝ} (hX : HasLaw X ν μ) (t : ℝ) :
    mgf X μ t = mgf id ν t := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq]

/-- A random variable with a given law has the same cumulant-generating function as that law. -/
theorem _root_.ProbabilityTheory.HasLaw.cgf_eq {ν : Measure ℝ} (hX : HasLaw X ν μ) (t : ℝ) :
    cgf X μ t = cgf id ν t := by
  rw [cgf, cgf, hX.mgf_eq]

/-- The moment-generating function of a real observable of a random variable can be computed on
the law of the variable. -/
@[to_fun mgf_fun_comp]
theorem _root_.ProbabilityTheory.HasLaw.mgf_comp {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure 𝒳} {Y : Ω → 𝒳} (hY : HasLaw Y ν μ) {f : 𝒳 → ℝ} (hf : AEMeasurable f ν)
    (t : ℝ) : mgf (f ∘ Y) μ t = mgf f ν t := by
  rw [← mgf_map hY.aemeasurable (hY.map_eq ▸ (hf.const_mul t).exp.aestronglyMeasurable),
    hY.map_eq]

/-- The cumulant-generating function of a real observable of a random variable can be computed on
the law of the variable. -/
@[to_fun cgf_fun_comp]
theorem _root_.ProbabilityTheory.HasLaw.cgf_comp {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure 𝒳} {Y : Ω → 𝒳} (hY : HasLaw Y ν μ) {f : 𝒳 → ℝ} (hf : AEMeasurable f ν)
    (t : ℝ) : cgf (f ∘ Y) μ t = cgf f ν t := by
  rw [cgf, cgf, hY.mgf_comp hf]

/-- The variance of a real observable of a random variable can be computed on the law of the
variable. -/
@[to_fun variance_fun_comp]
theorem _root_.ProbabilityTheory.HasLaw.variance_comp {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure 𝒳} {Y : Ω → 𝒳} (hY : HasLaw Y ν μ) {f : 𝒳 → ℝ} (hf : AEMeasurable f ν) :
    Var[f ∘ Y; μ] = Var[f; ν] := by
  rw [← variance_map (hY.map_eq ▸ hf) hY.aemeasurable, hY.map_eq]

/-- The moment-generating function of any real-valued statistic equals `1` at zero if and only if
the measure is a probability measure. -/
theorem mgf_zero_eq_one_iff : mgf X μ 0 = 1 ↔ IsProbabilityMeasure μ := by
  rw [mgf_zero', isProbabilityMeasure_iff, measureReal_def, ENNReal.toReal_eq_one_iff]

/-- A measure admits an exponential moment at rate `0` if and only if it is finite: at rate `0` the
integrand is the constant `1`, whose integrability is finiteness of the measure. -/
theorem zero_mem_integrableExpSet_iff : (0 : ℝ) ∈ integrableExpSet X μ ↔ IsFiniteMeasure μ := by
  simp [integrableExpSet, integrable_const_iff_isFiniteMeasure]

/-- The `n`th central moment of `X` is the integral of `(X - m) ^ n` when `X` has mean `m`. -/
theorem centralMoment_eq_integral_sub_pow {m : ℝ} (hmean : ∫ ω, X ω ∂μ = m) (n : ℕ) :
    centralMoment X n μ = ∫ ω, (X ω - m) ^ n ∂μ := by
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, hmean]

/-- **Binomial expansion of a shifted moment.** If `X ^ k` is integrable for every `k ≤ n`, the
integral of `(X - c) ^ n` is `∑ₖ (n choose k) (-c) ^ (n - k)` times the moment of order `k`. -/
theorem integral_sub_pow_eq_sum_moment {n : ℕ}
    (h : ∀ k ≤ n, Integrable (fun ω ↦ X ω ^ k) μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ n ∂μ =
      ∑ k ∈ Finset.range (n + 1), moment X k μ * (-c) ^ (n - k) * (n.choose k : ℝ) := by
  simp_rw [sub_eq_add_neg, add_pow]
  rw [integral_finsetSum _ fun k hk ↦
    ((h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).mul_const _).mul_const _]
  simp_rw [integral_mul_const, moment_def, Pi.pow_apply]

/-- **Moments of a dilation.** The `n`-th moment of the image of a measure `μ` on `ℝ` under
`x ↦ c x` is `cⁿ` times the `n`-th moment of `μ`. -/
theorem _root_.MeasureTheory.Measure.integral_pow_map_const_mul (μ : Measure ℝ) (c : ℝ) (n : ℕ) :
    ∫ x, x ^ n ∂(μ.map (c * ·)) = c ^ n * ∫ x, x ^ n ∂μ := by
  rw [integral_map (measurable_const_mul c).aemeasurable (by fun_prop)]
  simp [mul_pow, integral_const_mul]

/-- **The second moment of an affine function** of a square-integrable random variable:
`E (a + b X)² = a² + 2 a b E X + b² E X²`. -/
theorem integral_add_mul_sq [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (a b : ℝ) :
    ∫ ω, (a + b * X ω) ^ 2 ∂μ = a ^ 2 + 2 * a * b * ∫ ω, X ω ∂μ + b ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h1 : Integrable X μ := hX.integrable one_le_two
  have h2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hexp (ω : Ω) : (a + b * X ω) ^ 2 = a ^ 2 + (2 * a * b * X ω + b ^ 2 * X ω ^ 2) := by ring
  have hi : Integrable (fun ω ↦ 2 * a * b * X ω + b ^ 2 * X ω ^ 2) μ :=
    (h1.const_mul _).add (h2.const_mul _)
  simp only [hexp, integral_add (integrable_const _) hi,
    integral_add (h1.const_mul _) (h2.const_mul _), integral_const, integral_const_mul,
    probReal_univ, smul_eq_mul, one_mul, add_assoc]

/-- Under a finite measure, the moment-generating function of an almost surely nonnegative random
variable that is positive on a set of positive measure is, at every negative argument, strictly
less than its value `μ.real Set.univ` at zero. -/
theorem mgf_lt_measureReal_univ_of_nonneg_of_neg [IsFiniteMeasure μ] (hX0 : 0 ≤ᵐ[μ] X)
    (hpos : μ {ω | 0 < X ω} ≠ 0) {t : ℝ} (ht : t < 0) : mgf X μ t < μ.real Set.univ := by
  by_cases hint : Integrable (fun ω ↦ Real.exp (t * X ω)) μ
  swap
  · -- A divergent `mgf` is `0`, below the positive total mass.
    rw [mgf, integral_undef hint, measureReal_def]
    exact ENNReal.toReal_pos (fun h ↦ hpos (measure_mono_null (Set.subset_univ _) h))
      (measure_ne_top _ _)
  have hle : ∀ᵐ ω ∂μ, Real.exp (t * X ω) ≤ 1 := by
    filter_upwards [hX0] with ω hω
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht.le hω)
  -- The bound is strict where `X` is positive.
  have hlt : ∃ᵐ ω ∂μ, Real.exp (t * X ω) < 1 := (frequently_ae_iff.2 hpos).mono fun ω hω ↦
    Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos ht hω)
  simpa [mgf] using
    integral_strict_mono_of_ae_le_of_frequently_ae_lt hint (integrable_const 1) hle hlt

/-- **The moment-generating function of a convolution is the product of the two
moment-generating functions.** This is the transform companion of `MeasureTheory.charFun_conv`.
No integrability hypothesis is needed, even though Mathlib totalizes a divergent `mgf` to `0`. -/
@[simp]
theorem mgf_id_conv {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] :
    mgf id (μ ∗ ν) = mgf id μ * mgf id ν := by
  ext t
  rw [Measure.conv, mgf_id_map (by fun_prop), mgf]
  simp only [mul_add, Real.exp_add]
  exact integral_prod_mul (L := ℝ) (fun x ↦ Real.exp (t * x)) fun y ↦ Real.exp (t * y)

/-- **The moment-generating function as an extended integral.** When `exp (t X)` is integrable,
`ENNReal.ofReal (mgf X μ t) = ∫⁻ ω, ENNReal.ofReal (exp (t X ω)) ∂μ`. -/
theorem ofReal_mgf_eq_lintegral {t : ℝ} (h : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) :
    ENNReal.ofReal (mgf X μ t) = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- The moment-generating function of an almost everywhere measurable statistic is the extended
integral `∫⁻ ω, ENNReal.ofReal (exp (t X ω)) ∂μ` converted to a real number. No integrability
hypothesis is needed: both sides take the value `0` when the integral diverges. -/
theorem mgf_eq_toReal_lintegral (hX : AEMeasurable X μ) (t : ℝ) :
    mgf X μ t = (∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop)

/-- Random variables with integrable squares have vanishing total second moment if and only if they
all vanish almost surely. -/
theorem sum_integral_sq_eq_zero_iff {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (fun ω ↦ X i ω ^ 2) μ) :
    ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0 ↔ ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _,
    Filter.eventually_all_finset]
  refine forall₂_congr fun i hi ↦ ?_
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X i ω)) (hX i hi)]
  simp [Filter.EventuallyEq]

section Symmetrization

open Real

variable {f : Ω → ℝ}

/-- **Symmetrization by Jensen's inequality.** For a probability measure `μ`, the moment
generating function of `f - 𝔼 f` at `t` is at most `∫∫ exp (t (f x - f y)) dμ(x) dμ(y)`. -/
theorem ofReal_mgf_sub_integral_le_lintegral [IsProbabilityMeasure μ]
    (hfi : Integrable f μ) {t : ℝ} (hint : Integrable (fun x ↦ exp (t * (f x - ∫ y, f y ∂μ))) μ)
    (hneg : Integrable (fun x ↦ exp (-t * f x)) μ) :
    ENNReal.ofReal (mgf (fun x ↦ f x - ∫ y, f y ∂μ) μ t) ≤
      ∫⁻ p, .ofReal (exp (t * (f p.1 - f p.2))) ∂μ.prod μ := by
  set m := ∫ y, f y ∂μ
  have hexp (x y : Ω) : exp (t * (f x - f y)) = exp (t * f x) * exp (-t * f y) := by
    rw [← exp_add]
    congr 1
    ring
  have hexpi (x : Ω) : Integrable (fun y ↦ exp (t * (f x - f y))) μ := by
    simp_rw [hexp]
    exact hneg.const_mul _
  -- Jensen's inequality in `y`, for each fixed `x`.
  have hjensen (x : Ω) : exp (t * (f x - m)) ≤ ∫ y, exp (t * (f x - f y)) ∂μ := by
    have hmean : ∫ y, t * (f x - f y) ∂μ = t * (f x - m) := by
      rw [integral_const_mul, integral_sub (integrable_const _) hfi]
      simp [m]
    rw [← hmean]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (by simp)
      (((integrable_const _).sub hfi).const_mul t) (hexpi x)
  have hF : AEMeasurable (fun p : Ω × Ω ↦ ENNReal.ofReal (exp (t * (f p.1 - f p.2)))) (μ.prod μ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (by fun_prop)
  rw [mgf]
  calc ENNReal.ofReal (∫ x, exp (t * (f x - m)) ∂μ)
      = ∫⁻ x, .ofReal (exp (t * (f x - m))) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (exp_pos _).le)
    _ ≤ ∫⁻ x, .ofReal (∫ y, exp (t * (f x - f y)) ∂μ) ∂μ :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hjensen x)
    _ = ∫⁻ p, .ofReal (exp (t * (f p.1 - f p.2))) ∂μ.prod μ := by
        rw [lintegral_prod _ hF]
        refine lintegral_congr fun x ↦ ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hexpi x) (.of_forall fun _ ↦ (exp_pos _).le)]

end Symmetrization

section AddBounds

open Real

/-- For `p > 0`, `exp Z` lies in `Lᵖ` if and only if `exp (p Z)` is integrable. The measure need
not be finite. -/
theorem memLp_exp_iff_integrable_exp_mul {Z : Ω → ℝ} {p : ℝ} (hp : 0 < p) :
    MemLp (fun ω ↦ exp (Z ω)) (ENNReal.ofReal p) μ ↔ Integrable (fun ω ↦ exp (p * Z ω)) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hnorm : (fun ω ↦ ‖exp (Z ω)‖ ^ (ENNReal.ofReal p).toReal) = fun ω ↦ exp (p * Z ω) := by
    ext ω
    rw [norm_of_nonneg (exp_pos _).le, ENNReal.toReal_ofReal hp.le, ← exp_mul, mul_comm]
  refine ⟨fun h ↦ hnorm ▸ h.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top, fun hZ ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ exp (Z ω)) μ :=
    (aemeasurable_of_aemeasurable_exp_mul hp.ne' hZ.1.aemeasurable).exp.aestronglyMeasurable
  rwa [← integrable_norm_rpow_iff hmeas hp0 ENNReal.ofReal_ne_top, hnorm]

/-- **Exponential integrability of a finite sum** without independence, by Hölder's inequality:
if `∑ i ∈ s, (p i)⁻¹ = 1` with every `p i > 0`, and `exp (p i * t * X i)` is integrable for each
`i ∈ s`, then `exp (t * ∑ i ∈ s, X i)` is integrable. Taking every `p i` equal to the cardinality
of `s` shows that variables with exponential moments of every order have a sum with exponential
moments of every order. -/
theorem integrable_exp_mul_sum_of_integrable_exp_mul {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    {p : ι → ℝ} {t : ℝ} (hp : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, (p i)⁻¹ = 1)
    (hX : ∀ i ∈ s, Integrable (fun ω ↦ exp (p i * t * X i ω)) μ) :
    Integrable (fun ω ↦ exp (t * ∑ i ∈ s, X i ω)) μ := by
  have hexp : ∑ i ∈ s, (ENNReal.ofReal (p i))⁻¹ = 1 := by
    rw [← Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_inv_of_pos (hp i hi),
      ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ (inv_pos.2 (hp i hi)).le, hp_sum,
      ENNReal.ofReal_one]
  simpa only [Finset.mul_sum, exp_sum] using integrable_fun_prod_of_memLp (fun i hi ↦
    (memLp_exp_iff_integrable_exp_mul (Z := fun ω ↦ t * X i ω) (hp i hi)).2
      (by simpa only [mul_assoc] using hX i hi)) hexp

/-- **Exponential integrability of a sum** without independence: if `exp (2θX)` and `exp (2θY)`
are integrable, then so is `exp (θ (X + Y))`, their pointwise geometric mean. -/
theorem integrable_exp_mul_add_of_integrable_exp_two_mul {Y : Ω → ℝ} {θ : ℝ}
    (hX_int : Integrable (fun ω ↦ exp (2 * θ * X ω)) μ)
    (hY_int : Integrable (fun ω ↦ exp (2 * θ * Y ω)) μ) :
    Integrable (fun ω ↦ exp (θ * (X ω + Y ω))) μ := by
  simpa [Fin.sum_univ_two] using integrable_exp_mul_sum_of_integrable_exp_mul
    (X := ![X, Y]) (s := Finset.univ) (p := fun _ ↦ 2) (t := θ) (fun _ _ ↦ two_pos)
    (by norm_num) (by simp [Fin.forall_fin_two, hX_int, hY_int])

/-- **Cauchy-Schwarz bound for the moment-generating function of a sum** without independence:
if `exp (2θX)` and `exp (2θY)` are integrable, then `mgf (X + Y) μ θ` is at most the geometric
mean `√(mgf X μ (2θ) * mgf Y μ (2θ))`. The measure need not be finite. -/
theorem mgf_add_le_sqrt_mgf_two_mul_mul {Y : Ω → ℝ} {θ : ℝ}
    (hX_int : Integrable (fun ω ↦ exp (2 * θ * X ω)) μ)
    (hY_int : Integrable (fun ω ↦ exp (2 * θ * Y ω)) μ) :
    mgf (fun ω ↦ X ω + Y ω) μ θ ≤ √(mgf X μ (2 * θ) * mgf Y μ (2 * θ)) := by
  have hLX := (memLp_exp_iff_integrable_exp_mul (Z := fun ω ↦ θ * X ω) two_pos).2
    (by simpa only [mul_assoc] using hX_int)
  have hLY := (memLp_exp_iff_integrable_exp_mul (Z := fun ω ↦ θ * Y ω) two_pos).2
    (by simpa only [mul_assoc] using hY_int)
  have hsq (Z : Ω → ℝ) : ∫ ω, exp (θ * Z ω) ^ (2 : ℝ) ∂μ = mgf Z μ (2 * θ) := by
    simp only [mgf, rpow_two, ← exp_natCast_mul 2, Nat.cast_ofNat, mul_assoc]
  calc mgf (fun ω ↦ X ω + Y ω) μ θ = ∫ ω, exp (θ * X ω) * exp (θ * Y ω) ∂μ := by
        simp only [mgf, mul_add, exp_add]
    _ ≤ (∫ ω, exp (θ * X ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ ω, exp (θ * Y ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg HolderConjugate.two_two
          (.of_forall fun _ ↦ (exp_pos _).le) (.of_forall fun _ ↦ (exp_pos _).le) hLX hLY
    _ = √(mgf X μ (2 * θ) * mgf Y μ (2 * θ)) := by
        rw [hsq, hsq, sqrt_mul mgf_nonneg, sqrt_eq_rpow, sqrt_eq_rpow]

/-- **AM-GM bound for the moment-generating function of a sum** without independence: if
`mgf X μ (2θ) ≤ M₁` and `mgf Y μ (2θ) ≤ M₂`, then `mgf (X + Y) μ θ ≤ (M₁ + M₂) / 2`. It follows
from `mgf_add_le_sqrt_mgf_two_mul_mul` and the AM-GM inequality. -/
theorem mgf_add_le_of_mgf_two_mul_le {Y : Ω → ℝ} {θ M₁ M₂ : ℝ}
    (hX_int : Integrable (fun ω ↦ exp (2 * θ * X ω)) μ)
    (hY_int : Integrable (fun ω ↦ exp (2 * θ * Y ω)) μ)
    (hX_le : mgf X μ (2 * θ) ≤ M₁) (hY_le : mgf Y μ (2 * θ) ≤ M₂) :
    Integrable (fun ω ↦ exp (θ * (X ω + Y ω))) μ ∧
      mgf (fun ω ↦ X ω + Y ω) μ θ ≤ (M₁ + M₂) / 2 := by
  refine ⟨integrable_exp_mul_add_of_integrable_exp_two_mul hX_int hY_int,
    (mgf_add_le_sqrt_mgf_two_mul_mul hX_int hY_int).trans ?_⟩
  have hX0 : 0 ≤ mgf X μ (2 * θ) := mgf_nonneg
  have hY0 : 0 ≤ mgf Y μ (2 * θ) := mgf_nonneg
  rw [sqrt_mul hX0]
  nlinarith [two_mul_le_add_sq √(mgf X μ (2 * θ)) √(mgf Y μ (2 * θ)), sq_sqrt hX0, sq_sqrt hY0]

/-- **Geometric-mean bound for the moment-generating function of a sum** without independence:
if `mgf X μ (2θ) ≤ exp a` and `mgf Y μ (2θ) ≤ exp b`, then `mgf (X + Y) μ θ ≤ exp ((a + b) / 2)`.
It follows from `mgf_add_le_sqrt_mgf_two_mul_mul`. -/
theorem mgf_add_le_exp_half_add {Y : Ω → ℝ} {θ a b : ℝ}
    (hX_int : Integrable (fun ω ↦ exp (2 * θ * X ω)) μ)
    (hY_int : Integrable (fun ω ↦ exp (2 * θ * Y ω)) μ)
    (hX_le : mgf X μ (2 * θ) ≤ exp a) (hY_le : mgf Y μ (2 * θ) ≤ exp b) :
    Integrable (fun ω ↦ exp (θ * (X ω + Y ω))) μ ∧
      mgf (fun ω ↦ X ω + Y ω) μ θ ≤ exp ((a + b) / 2) := by
  refine ⟨integrable_exp_mul_add_of_integrable_exp_two_mul hX_int hY_int,
    (mgf_add_le_sqrt_mgf_two_mul_mul hX_int hY_int).trans ?_⟩
  rw [exp_half, exp_add]
  exact sqrt_le_sqrt (mul_le_mul hX_le hY_le mgf_nonneg (exp_pos _).le)

/-- **Adding a variable with a bounded conditional exponential moment.** Let `S` be almost
everywhere strongly measurable for a sub-σ-algebra `m`, and let `exp (t S)` and `exp (t X)` be
integrable. If the conditional exponential moment of `X` given `m` at the rate `t` is at most `K`,
then `exp (t (S + X))` is integrable, and the moment-generating function of `S + X` at `t` is at
most `K` times that of `S`. Only the rate `t` is involved, and the measure need not be finite. -/
theorem integrable_exp_mul_and_mgf_add_le_of_condExp_exp_mul_le {m : MeasurableSpace Ω}
    {S X : Ω → ℝ} {t K : ℝ} (hm : m ≤ mΩ) (hSm : AEStronglyMeasurable[m] S μ)
    (hS : Integrable (fun ω ↦ exp (t * S ω)) μ) (hX : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hXm : μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ K) :
    Integrable (fun ω ↦ exp (t * (S ω + X ω))) μ ∧
      mgf (fun ω ↦ S ω + X ω) μ t ≤ K * mgf S μ t := by
  obtain ⟨S', hS'm, hS'⟩ := hSm
  have hexp : StronglyMeasurable[m] fun ω ↦ exp (t * S' ω) :=
    continuous_exp.comp_stronglyMeasurable (hS'm.const_mul t)
  have hSS' : (fun ω ↦ exp (t * S ω)) =ᵐ[μ] fun ω ↦ exp (t * S' ω) :=
    hS'.mono fun ω h ↦ by simp only [h]
  -- `μ` is σ-finite on `m`, because it integrates the exponential of an `m`-measurable function.
  have : SigmaFinite (μ.trim hm) := @Measure.sigmaFinite_of_integrable_exp _ m _ _ <|
    (hS.congr hSS').trim hm hexp
  have hint : Integrable (fun ω ↦ exp (t * S ω) * exp (t * X ω)) μ :=
    (MeasureTheory.integrable_mul_of_condExp_le hm hexp (hS.congr hSS')
      (.of_forall fun ω ↦ (exp_pos (t * X ω)).le) hX hXm).congr
        (hSS'.symm.mul (.refl _ fun ω ↦ exp (t * X ω)))
  simp only [mgf, mul_add, exp_add]
  refine ⟨hint, MeasureTheory.integral_mul_le_of_condExp_le hm ⟨_, hexp, hSS'⟩ hS hX hint ?_⟩
  filter_upwards [hXm] with ω hω
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left hω (exp_pos _).le

end AddBounds

end TauCeti

namespace ProbabilityTheory

/-- Shifting a real random variable by a constant preserves integrability of `exp (t * X)`. -/
theorem integrable_exp_mul_sub_const_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {t c : ℝ} :
    Integrable (fun ω ↦ Real.exp (t * (X ω - c))) μ ↔
      Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  have heq : (fun ω ↦ Real.exp (t * (X ω - c))) =
      fun ω ↦ Real.exp (t * X ω) * Real.exp (-(t * c)) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact integrable_mul_const_iff (Real.exp_pos (-(t * c))).ne'.isUnit _

/-- The moment-generating function of a shifted variable `X - c` is
`exp (-(t * c)) * mgf X μ t`. -/
theorem mgf_sub_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}
    (c : ℝ) : mgf (fun ω ↦ X ω - c) μ t = Real.exp (-(t * c)) * mgf X μ t := by
  have hsub : (fun ω ↦ X ω - c) = fun ω ↦ X ω + -c := funext fun ω ↦ sub_eq_add_neg _ _
  rw [hsub, mgf_add_const (-c), mul_comm, mul_neg]

/-- The moment-generating function of the difference of two independent variables factors as
`mgf X μ t * mgf Y μ (-t)`. -/
theorem IndepFun.mgf_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}
    {t : ℝ} (h : IndepFun X Y μ) (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) :
    mgf (fun ω ↦ X ω - Y ω) μ t = mgf X μ t * mgf Y μ (-t) := by
  have hsub : (fun ω ↦ X ω - Y ω) = X + -Y := funext fun ω ↦ sub_eq_add_neg _ _
  rw [hsub, h.neg_right.mgf_add' hX hY.neg, mgf_neg]

/-- **Two-sided Chernoff bound at a fixed rate.** If `exp (t X)` and `exp (-t X)` are integrable for
some `t ≥ 0`, then `|X| ≥ ε` has measure at most `exp (-t ε) (∫ exp (t X) + ∫ exp (-t X))`. The
measure is not assumed finite, but it is, because `exp (t X) + exp (-t X) ≥ 1`. -/
theorem measureReal_abs_ge_le_exp_mul_mgf_add_mgf_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hX : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hX' : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ) (ε : ℝ) :
    μ.real {ω | ε ≤ |X ω|} ≤ Real.exp (-t * ε) * (mgf X μ t + mgf X μ (-t)) := by
  have : IsFiniteMeasure μ :=
    TauCeti.isFiniteMeasure_of_integrable_exp_mul (.of_forall fun ω ↦ abs_nonneg (X ω)) ht
      (integrable_exp_mul_abs hX hX')
  have hneg : Integrable (fun ω ↦ Real.exp (t * (-X) ω)) μ := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hX'
  calc μ.real {ω | ε ≤ |X ω|} ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ (-X) ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-t * ε) * mgf X μ t + Real.exp (-t * ε) * mgf X μ (-t) :=
        add_le_add (measure_ge_le_exp_mul_mgf ε ht hX)
          ((measure_ge_le_exp_mul_mgf ε ht hneg).trans_eq (by rw [mgf_neg]))
    _ = _ := (mul_add _ _ _).symm

end ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

section ExpRemainder

open scoped Nat ENNReal

/-- Lebesgue-integral exponential remainder series bound for an almost everywhere measurable
random variable at any `0 ≤ t`. -/
theorem _root_.AEMeasurable.lintegral_ofReal_exp_mul_sub_sub_one_le_add_tsum
    (hX : AEMeasurable X μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω) - t * X ω - 1) ∂μ ≤
      ENNReal.ofReal (t ^ 2 / 2) * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ +
        ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
          ∫⁻ ω, ENNReal.ofReal (max (X ω) 0 ^ (k + 3)) ∂μ := by
  have hmeas_sq : AEMeasurable (fun ω ↦ ENNReal.ofReal (X ω ^ 2)) μ :=
    (hX.pow_const 2).ennreal_ofReal
  have hmeas_max : AEMeasurable (fun ω ↦ max (X ω) 0) μ :=
    ((continuous_id : Continuous fun x : ℝ ↦ x).max continuous_const).measurable.comp_aemeasurable
      hX
  have hmeas_pos (k : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
        ENNReal.ofReal (max (X ω) 0 ^ (k + 3))) μ :=
    ((hmeas_max.pow_const (k + 3)).ennreal_ofReal).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω) - t * X ω - 1) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (t ^ 2 / 2) * ENNReal.ofReal (X ω ^ 2) +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            ENNReal.ofReal (max (X ω) 0 ^ (k + 3)) ∂μ :=
          lintegral_mono fun ω ↦ TauCeti.ofReal_exp_mul_sub_sub_one_le_add_tsum ht
    _ = ENNReal.ofReal (t ^ 2 / 2) * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            ∫⁻ ω, ENNReal.ofReal (max (X ω) 0 ^ (k + 3)) ∂μ := by
        rw [lintegral_add_left' (hmeas_sq.const_mul _), lintegral_const_mul'' _ hmeas_sq,
          lintegral_tsum hmeas_pos]
        congr 1
        exact tsum_congr fun k ↦
          lintegral_const_mul'' _ (hmeas_max.pow_const (k + 3)).ennreal_ofReal

/-- For an integrable real variable `Y` on a measure space with `μ Set.univ ≤ 1`, the
moment-generating function of `Y - E Y` at `t` is bounded above by
`exp (E (exp (t * Y) - t * Y - 1))`. No exponential integrability of `Y` is assumed because `mgf`
defaults to `0 ≤ Real.exp (...)` when `exp (t * Y)` is not integrable. -/
theorem mgf_sub_integral_le_exp_integral_exp_mul_sub_sub_one (hμ : μ Set.univ ≤ 1)
    {Y : Ω → ℝ} {t : ℝ} (hY : Integrable Y μ) :
    mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) μ t ≤
      Real.exp (∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hreal : μ.real Set.univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  by_cases hexp : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ
  swap
  · rw [mgf, integral_undef (integrable_exp_mul_sub_const_iff.not.2 hexp)]
    exact (Real.exp_pos _).le
  set m := ∫ ω', Y ω' ∂μ
  set a := ∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ
  have ha : a = mgf Y μ t - t * m - μ.real Set.univ := by
    dsimp only [a]
    rw [integral_sub (f := fun ω ↦ Real.exp (t * Y ω) - t * Y ω) (g := fun _ ↦ (1 : ℝ))
        (hexp.sub (hY.const_mul t)) (integrable_const 1),
      integral_sub (f := fun ω ↦ Real.exp (t * Y ω)) (g := fun ω ↦ t * Y ω)
        hexp (hY.const_mul t)]
    rw [integral_const_mul, integral_const, smul_eq_mul, mul_one]
    rw [mgf]
  have h1 : mgf Y μ t ≤ Real.exp (t * m + a) := by linarith [Real.add_one_le_exp (t * m + a)]
  rw [mgf_sub_const m]
  calc Real.exp (-(t * m)) * mgf Y μ t
      ≤ Real.exp (-(t * m)) * Real.exp (t * m + a) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp a := by rw [← Real.exp_add, neg_add_cancel_left]

end ExpRemainder

section RightDerivative

open Real Filter Set
open scoped Topology

/-- **Jensen's inequality** for the moment generating function: under a probability measure,
`exp (t E X) ≤ E exp (t X)` for an integrable `X` with `exp (t X)` integrable. -/
theorem exp_mul_integral_le_mgf [IsProbabilityMeasure μ] (hX : Integrable X μ) {t : ℝ}
    (hexp : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    exp (t * ∫ ω, X ω ∂μ) ≤ mgf X μ t := by
  rw [← integral_const_mul, mgf]
  exact ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hX.const_mul t) hexp

/-- **Jensen's inequality for the exponential, as a lower integral**: under a probability
measure, `exp (E X) ≤ ∫⁻ exp X` for an integrable `X`, with no integrability assumption on
`exp X` (the right side may be infinite). -/
theorem ofReal_exp_integral_le_lintegral_ofReal_exp [IsProbabilityMeasure μ]
    (hX : Integrable X μ) :
    ENNReal.ofReal (exp (∫ ω, X ω ∂μ)) ≤ ∫⁻ ω, ENNReal.ofReal (exp (X ω)) ∂μ := by
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (exp (X ω)) ∂μ = ⊤
  · rw [htop]
    exact le_top
  have hexp : Integrable (fun ω ↦ exp (X ω)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (continuous_exp.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (.of_forall fun _ ↦ (exp_pos _).le)).mp htop
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (.of_forall fun _ ↦ (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [mgf, one_mul] using
    exp_mul_integral_le_mgf (t := 1) hX (by simpa only [one_mul] using hexp)

/-- The right derivative of the moment generating function at `0` is the mean:
`(E exp (t X) - 1) / t → E X` as `t → 0⁺`, under a probability measure, for an integrable `X`
with `exp (t₀ X)` integrable for some `t₀ > 0`. Nothing is assumed for `t < 0`, so `0` need not
lie in the interior of `integrableExpSet X μ`. -/
theorem tendsto_mgf_sub_one_div_nhdsGT_zero [IsProbabilityMeasure μ] (hX : Integrable X μ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun ω ↦ exp (t₀ * X ω)) μ) :
    Tendsto (fun t ↦ (mgf X μ t - 1) / t) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  have hint (t : ℝ) (ht : t ∈ Ioc 0 t₀) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2
  -- Write the difference quotient as the integral of `F t = (exp (t X) - 1) / t`.
  set F : ℝ → Ω → ℝ := fun t ω ↦ t⁻¹ * (exp (t * X ω) - 1) with hF
  have hquot : ∀ᶠ t in 𝓝[>] (0 : ℝ), (mgf X μ t - 1) / t = ∫ ω, F t ω ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    simp [hF, mgf, integral_sub (hint t ht) (integrable_const 1), integral_const_mul,
      div_eq_inv_mul]
  refine (tendsto_congr' hquot).2 <| tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ |X ω| + t₀⁻¹ * |exp (t₀ * X ω) - 1|) ?_ ?_
    (hX.abs.add ((hexp.sub (integrable_const 1)).abs.const_mul _)) ?_
  · exact Eventually.of_forall fun t ↦
      (((measurable_exp.comp_aemeasurable (hX.aemeasurable.const_mul t)).sub_const 1).const_mul
        t⁻¹).aestronglyMeasurable
  · -- For `t ∈ (0, t₀]`, `X ≤ F t ≤ F t₀` by convexity of `t ↦ exp (t X)`.
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    refine Eventually.of_forall fun ω ↦ ?_
    have hlow : X ω ≤ F t ω := by
      simp only [hF]
      rw [← div_eq_inv_mul, le_div_iff₀ ht.1]
      linarith [add_one_le_exp (t * X ω)]
    have hup : F t ω ≤ t₀⁻¹ * (exp (t₀ * X ω) - 1) := by
      -- Secant slopes from `0` of the convex function `s ↦ exp (s X ω)` increase.
      have h := (convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ (X ω))).secant_mono
        (a := 0) trivial trivial trivial ht.1.ne' ht₀.ne' ht.2
      simpa [hF, div_eq_inv_mul] using h
    have habs : t₀⁻¹ * (exp (t₀ * X ω) - 1) ≤ t₀⁻¹ * |exp (t₀ * X ω) - 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 ht₀.le)
    have hnn : 0 ≤ t₀⁻¹ * |exp (t₀ * X ω) - 1| :=
      mul_nonneg (inv_nonneg.2 ht₀.le) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (X ω), abs_nonneg (X ω)]
  · refine Eventually.of_forall fun ω ↦ ?_
    have hd : HasDerivAt (fun t ↦ exp (t * X ω)) (X ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X ω)).exp
    simpa [hF] using hd.tendsto_slope_zero_right

/-- The right derivative of the cumulant generating function at `0` is the mean:
`cgf X μ t / t → E X` as `t → 0⁺`, under a probability measure, for an integrable `X` with
`exp (t₀ X)` integrable for some `t₀ > 0`. -/
theorem tendsto_cgf_div_nhdsGT_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hexp : Integrable (fun ω ↦ exp (t₀ * X ω)) μ) :
    Tendsto (fun t ↦ cgf X μ t / t) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  have hint (t : ℝ) (ht : t ∈ Ioc 0 t₀) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2
  -- `t E X ≤ cgf X μ t ≤ mgf X μ t - 1`, by Jensen and `log x ≤ x - 1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mgf_sub_one_div_nhdsGT_zero hX ht₀ hexp) ?_ ?_ <;>
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
  · rw [le_div_iff₀ ht.1, cgf, mul_comm, ← log_exp (t * _)]
    exact log_le_log (exp_pos _) (exp_mul_integral_le_mgf hX (hint t ht))
  · exact div_le_div_of_nonneg_right (log_le_sub_one_of_pos (mgf_pos (hint t ht))) ht.1.le

/-- **Second-order expansion of the moment generating function at `0` from the right.** For a
square-integrable `X` with `exp (t₀ X)` integrable for some `t₀ > 0`,
`(mgf X μ t - μ(Ω) - t E X) / t² → E X² / 2` as `t → 0⁺`. Nothing is assumed for `t < 0`, so `0`
need not lie in the interior of `integrableExpSet X μ`. The hypotheses force `μ` to be finite. -/
theorem _root_.MeasureTheory.MemLp.tendsto_mgf_sub_sub_div_sq_nhdsGT_zero (hX : MemLp X 2 μ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun ω ↦ exp (t₀ * X ω)) μ) :
    Tendsto (fun t ↦ (mgf X μ t - μ.real univ - t * ∫ ω, X ω ∂μ) / t ^ 2) (𝓝[>] 0)
      (𝓝 ((∫ ω, X ω ^ 2 ∂μ) / 2)) := by
  -- The measure is finite, as `1 ≤ 2 exp y + y ^ 2` for every `y`.
  have : IsFiniteMeasure μ := by
    refine (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 <|
      ((hexp.const_mul 2).add (hX.const_mul t₀).integrable_sq).mono' (by fun_prop)
        (.of_forall fun ω ↦ ?_)
    simp only [norm_one, Pi.add_apply]
    nlinarith [add_one_le_exp (t₀ * X ω), sq_nonneg (1 + t₀ * X ω)]
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hint (t : ℝ) (ht : t ∈ Ioc 0 t₀) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2
  -- Write the quotient as the integral of `(exp (t X) - t X - 1) / t ^ 2`.
  have hquot : ∀ᶠ t in 𝓝[>] (0 : ℝ), (mgf X μ t - μ.real univ - t * ∫ ω, X ω ∂μ) / t ^ 2 =
      ∫ ω, (exp (t * X ω) - t * X ω - 1) / t ^ 2 ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    rw [integral_div, integral_sub (f := fun ω ↦ exp (t * X ω) - t * X ω)
      ((hint t ht).sub (hX1.const_mul t)) (integrable_const 1),
      integral_sub (hint t ht) (hX1.const_mul t), integral_const_mul]
    simp [mgf, sub_right_comm]
  rw [← integral_div]
  refine (tendsto_congr' hquot).2 <| tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ X ω ^ 2 / 2 + (exp (t₀ * X ω) - t₀ * X ω - 1) / t₀ ^ 2) ?_ ?_
    ((hX.integrable_sq.div_const 2).add
      (((hexp.sub (hX1.const_mul t₀)).sub (integrable_const 1)).div_const _)) ?_
  · have hXm := hX1.aemeasurable
    exact .of_forall fun t ↦ AEMeasurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    refine .of_forall fun ω ↦ ?_
    have hpos (s : ℝ) : 0 ≤ (exp (s * X ω) - s * X ω - 1) / s ^ 2 :=
      div_nonneg (by linarith [add_one_le_exp (s * X ω)]) (sq_nonneg _)
    rw [norm_of_nonneg (hpos t)]
    rcases le_or_gt (X ω) 0 with hω | hω
    · refine le_add_of_le_of_nonneg ((div_le_iff₀ (pow_pos ht.1 2)).2 ?_) (hpos t₀)
      linarith [exp_le_one_add_add_sq_div_two_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le hω), mul_pow t (X ω) 2]
    · -- For `x > 0` the quotient `(exp (t x) - t x - 1) / t ^ 2` increases with `t`.
      refine le_add_of_nonneg_of_le (by positivity) ((div_le_iff₀ (pow_pos ht.1 2)).2 ?_)
      have h := exp_sub_sub_one_le_div_sq_mul (mul_le_mul_of_nonneg_right ht.2 hω.le)
        (mul_pos ht₀ hω).ne'
      rw [mul_div_mul_right _ _ hω.ne'] at h
      exact h.trans_eq (by ring)
  · refine .of_forall fun ω ↦ ?_
    rcases eq_or_ne (X ω) 0 with hω | hω
    · simp [hω]
    have hmul : Tendsto (fun t ↦ t * X ω) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const (X ω)).tendsto' 0 0
        (zero_mul _)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero (mem_Ioi.1 ht).ne' hω
    convert (tendsto_exp_sub_sub_one_div_sq.comp hmul).mul_const (X ω ^ 2) using 2 with t
    · simp [mul_pow, div_mul_eq_mul_div, mul_div_mul_right, hω]
    · ring

end RightDerivative

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} {X : ι → Ω → ℝ}
  {t : ℝ}

/-- The moment-generating function of a finite sum of independent variables is the product of
their moment-generating functions, where only the members indexed by the sum need be a.e.
measurable. This weakens the measurability hypothesis of `ProbabilityTheory.iIndepFun.mgf_sum₀`. -/
theorem mgf_sum_of_aemeasurable (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ) :
    mgf (fun ω => ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t := by
  have h := (h_indep.precomp Subtype.val_injective).mgf_sum₀ (t := t)
    (fun i : s => h_meas i i.property) Finset.univ
  rw [Finset.prod_coe_sort s (fun i => mgf (X i) μ t)] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Finset.sum_apply]
  exact (Finset.sum_coe_sort s (fun i => X i ω)).symm

/-- A finite sum of independent variables with integrable exponentials has an integrable
exponential. This drops the measurability hypothesis of
`ProbabilityTheory.iIndepFun.integrable_exp_mul_sum`: for `t ≠ 0`, integrability of
`exp (t * X i)` already makes `X i` almost everywhere measurable. -/
theorem integrable_exp_mul_fun_sum (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * X i ω)) μ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i ω))) μ := by
  have := h_indep.isProbabilityMeasure
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [← mgf_pos_iff, h_indep.mgf_sum_of_aemeasurable fun i hi ↦
    Real.aemeasurable_of_aemeasurable_exp_mul ht (h_int i hi).1.aemeasurable]
  exact Finset.prod_pos fun i hi => mgf_pos (h_int i hi)

/-- Exponential MGF bound for a finite sum of independent random variables from coordinatewise
exponential MGF bounds. -/
theorem mgf_sum_le_exp_sum (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ) {b : ι → ℝ}
    (hb : ∀ i ∈ s, mgf (X i) μ t ≤ Real.exp (b i)) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ Real.exp (∑ i ∈ s, b i) := by
  rw [h_indep.mgf_sum_of_aemeasurable h_meas, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) hb

/-- A finite shifted sum of independent variables with integrable exponentials has an integrable
exponential. -/
theorem integrable_exp_mul_sum_sub_const (h_indep : iIndepFun X μ) {s : Finset ι} {c : ι → ℝ}
    (h_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * X i ω)) μ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, (X i ω - c i)))) μ :=
  (h_indep.comp (fun i y ↦ y - c i) fun _ ↦ measurable_id.sub_const _).integrable_exp_mul_fun_sum
    fun i hi ↦ integrable_exp_mul_sub_const_iff.2 (h_int i hi)

/-- Exponential MGF bound for a finite shifted sum of independent random variables from
coordinatewise exponential MGF bounds on `Xᵢ - cᵢ`. -/
theorem mgf_sum_sub_const_le_exp_sum (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ) {c b : ι → ℝ}
    (hb : ∀ i ∈ s, mgf (fun ω ↦ X i ω - c i) μ t ≤ Real.exp (b i)) :
    mgf (fun ω ↦ ∑ i ∈ s, (X i ω - c i)) μ t ≤ Real.exp (∑ i ∈ s, b i) :=
  (h_indep.comp (fun i y ↦ y - c i)
    fun _ ↦ measurable_id.sub_const _).mgf_sum_le_exp_sum
    (fun i hi ↦ (h_meas i hi).sub_const _) hb

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory

open Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Comparison of three tilts for an almost everywhere measurable `S` under a finite measure.
Assume the exponentials at `b` and `c` are integrable. For `0 ≤ a` and `b ≤ a ≤ c`, splitting
`exp (a S)` according as `S ≤ x`, `x < S ≤ y` or `y < S` gives
`E exp (a S) ≤ exp ((a - b) x) E exp (b S) + exp (a y) P(x < S) + exp (-(c - a) y) E exp (c S)`. -/
theorem _root_.AEMeasurable.mgf_le_tilt [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : AEMeasurable S μ)
    {a b c x y : ℝ} (ha : 0 ≤ a) (hba : b ≤ a) (hac : a ≤ c)
    (hb : Integrable (fun ω ↦ exp (b * S ω)) μ) (hc : Integrable (fun ω ↦ exp (c * S ω)) μ) :
    mgf S μ a ≤ exp ((a - b) * x) * mgf S μ b + exp (a * y) * μ.real {ω | x < S ω} +
      exp (-((c - a) * y)) * mgf S μ c := by
  set E := {ω | x < S ω}
  have hE : NullMeasurableSet E μ := nullMeasurableSet_lt aemeasurable_const hS
  have hb' := hb.const_mul (exp ((a - b) * x))
  have hc' := hc.const_mul (exp (-((c - a) * y)))
  have hi : Integrable (E.indicator fun _ ↦ exp (a * y)) μ :=
    (integrable_const _).indicator₀ hE
  have hpt (ω : Ω) : exp (a * S ω) ≤ exp ((a - b) * x) * exp (b * S ω) +
      E.indicator (fun _ ↦ exp (a * y)) ω + exp (-((c - a) * y)) * exp (c * S ω) := by
    have h₁ := mul_nonneg (exp_pos ((a - b) * x)).le (exp_pos (b * S ω)).le
    have h₂ : 0 ≤ E.indicator (fun _ ↦ exp (a * y)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ (exp_pos _).le) ω
    have h₃ := mul_nonneg (exp_pos (-((c - a) * y))).le (exp_pos (c * S ω)).le
    rcases le_or_gt (S ω) x with hx | hx
    · rw [← exp_add]
      have : a * S ω ≤ (a - b) * x + b * S ω := by nlinarith
      linarith [exp_le_exp.2 this]
    rcases le_or_gt (S ω) y with hy | hy
    · have hω : ω ∈ E := by simpa only [E, Set.mem_ofPred_eq] using hx
      rw [Set.indicator_of_mem hω]
      linarith [exp_le_exp.2 (mul_le_mul_of_nonneg_left hy ha)]
    · rw [← exp_add (-((c - a) * y))]
      have : a * S ω ≤ -((c - a) * y) + c * S ω := by nlinarith
      linarith [exp_le_exp.2 this]
  have hindicator : ∫ ω, E.indicator (fun _ ↦ exp (a * y)) ω ∂μ =
      exp (a * y) * μ.real E := by
    rw [integral_indicator₀ hE, setIntegral_const, smul_eq_mul, mul_comm]
  calc mgf S μ a ≤ ∫ ω, (exp ((a - b) * x) * exp (b * S ω) +
        E.indicator (fun _ ↦ exp (a * y)) ω + exp (-((c - a) * y)) * exp (c * S ω)) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω ↦ (exp_pos _).le) ((hb'.add hi).add hc')
          (.of_forall hpt)
    _ = _ := by
        rw [integral_add (f := fun ω ↦ exp ((a - b) * x) * exp (b * S ω) +
          E.indicator (fun _ ↦ exp (a * y)) ω) (hb'.add hi) hc', integral_add hb' hi,
          integral_const_mul, integral_const_mul, hindicator]
        rfl

/-- Weighting by an almost everywhere nonnegative power shifts the moments by its exponent. -/
theorem moment_withDensity_pow {X : Ω → ℝ} {d : ℕ} (hX : AEMeasurable X μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ X ω ^ d) (k : ℕ) :
    moment X k (μ.withDensity fun ω ↦ ENNReal.ofReal (X ω ^ d)) = ∫ ω, X ω ^ (d + k) ∂μ := by
  simp only [moment_def, Pi.pow_apply]
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (ρ := fun ω ↦ X ω ^ d)
    (hX.pow_const d) hpos]
  simp only [smul_eq_mul, pow_add]

end ProbabilityTheory
