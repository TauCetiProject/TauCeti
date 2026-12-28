/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Determinacy
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# A finite measure on `ℝ≥0` is determined by its Laplace transform

## Main results

* `TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` — the sharp form: the transform's
  values at the natural numbers already determine the measure.
* `TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq` — the convenience form, hypothesis at
  every nonnegative real.
* `TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_sq_eq` — the same for the integrals of
  `e^{-n x²}`, the Laplace transform of the image under `x ↦ x²`.
* `TauCeti.Measure.ext_of_mgf_eqOn_Iio` — the same determinacy for finite measures on `ℝ` carried
  by `[0, ∞)`, from the moment-generating function on the open half-line `(-∞, 0)` alone: the
  total mass, the value at `0`, is not assumed equal.

## Implementation

The substitution `y = e^{-x}` converts the Laplace transform into a moment sequence: at a natural
argument `n`, `∫ e^{-n x} dμ = ∫ yⁿ d(μ.map (x ↦ e^{-x}))`. So matching Laplace transforms give
pushforwards with matching moments, and the pushforwards are moment-determinate because they are
carried by `(0, 1]` — bounded support makes the exponential-moment hypothesis of
`Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp` automatic. Finally `x ↦ e^{-x}` is
injective and measurable between standard Borel spaces, hence a measurable embedding by
Lusin–Souslin, and `MeasurableEmbedding.map_injective` recovers `μ = ν` from the equal pushforwards.

Only the transform's values at *natural* arguments are used, which is why the primary statement
quantifies over `ℕ`; the real-argument form is a one-line corollary for callers that have it.

The half-line form on `ℝ` instead continues the two complex moment-generating functions
analytically from `(-∞, 0)` to the open left half-plane (`TauCeti.eqOn_complexMGF_of_eqOn_mgf`),
passes to its closure by continuity (`TauCeti.continuousOn_complexMGF_of_nonneg`), and reads off the
characteristic functions on the imaginary axis.

This is the uniqueness half of Bernstein's theorem on completely monotone functions. The existence
half is a separate, independent development, and the two are combined in the
Hausdorff--Bernstein--Widder theorem
(`TauCeti.hausdorff_bernstein_widder_existsUnique` in
`Analysis/CompletelyMonotone/Bernstein/HausdorffBernsteinWidder.lean`).
Nothing here mentions complete monotonicity — the statement is about two arbitrary
finite measures — which is why it lives beside the other determinacy results rather than under
`Analysis/CompletelyMonotone/`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TauCeti

/-- The substitution `x ↦ e^{-x}`, which turns Laplace transforms into moments. -/
private def expNeg (x : ℝ≥0) : ℝ := Real.exp (-(x : ℝ))

@[simp]
private theorem expNeg_apply (x : ℝ≥0) : expNeg x = Real.exp (-(x : ℝ)) := rfl

private theorem measurable_expNeg : Measurable expNeg :=
  Real.continuous_exp.comp (NNReal.continuous_coe.neg) |>.measurable

private theorem injective_expNeg : Function.Injective expNeg := by
  intro x y hxy
  exact NNReal.coe_injective (neg_injective (Real.exp_injective hxy))

private theorem measurableEmbedding_expNeg : MeasurableEmbedding expNeg :=
  measurable_expNeg.measurableEmbedding injective_expNeg

private theorem abs_expNeg_le_one (x : ℝ≥0) : |expNeg x| ≤ 1 := by
  rw [expNeg_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  simp

/-- The pushforward under `x ↦ e^{-x}` has a finite exponential moment: it is carried by `(0, 1]`,
so `e^{|y|}` is bounded on it. This is the hypothesis
`Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp` consumes. -/
private theorem exists_integrable_exp_map_expNeg (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun y => Real.exp (a * |y|)) (μ.map expNeg) := by
  refine ⟨1, one_pos, ?_⟩
  have hmeas : AEStronglyMeasurable (fun y : ℝ => Real.exp (1 * |y|)) (μ.map expNeg) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  rw [integrable_map_measure hmeas measurable_expNeg.aemeasurable]
  refine Integrable.mono' (integrable_const (Real.exp 1))
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp
        (Real.continuous_exp.comp NNReal.continuous_coe.neg)))).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.mpr (abs_expNeg_le_one x)

/-- **A finite measure on `ℝ≥0` is determined by its Laplace transform at the natural numbers.**

Substituting `y = e^{-x}` turns the value at `n` into the `n`-th moment of the pushforward, which is
carried by `(0, 1]` and so is moment-determinate. -/
theorem Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ n : ℕ, ∫ x, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μ
      = ∫ x, Real.exp (-(n : ℝ) * (x : ℝ)) ∂ν) :
    μ = ν := by
  refine measurableEmbedding_expNeg.map_injective ?_
  refine Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    (exists_integrable_exp_map_expNeg μ) (exists_integrable_exp_map_expNeg ν) fun n => ?_
  have hpow : ∀ (ρ : Measure ℝ≥0), ∫ y, y ^ n ∂(ρ.map expNeg)
      = ∫ x, Real.exp (-(n : ℝ) * (x : ℝ)) ∂ρ := by
    intro ρ
    have hpowmeas : AEStronglyMeasurable (fun y : ℝ => y ^ n) (ρ.map expNeg) :=
      (continuous_pow n).aestronglyMeasurable
    rw [integral_map measurable_expNeg.aemeasurable hpowmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [expNeg_apply, ← Real.exp_natCast_mul]
    ring_nf
  rw [hpow, hpow]
  exact h n

/-- **A finite measure on `ℝ≥0` is determined by its Laplace transform.** The convenience form
taking the hypothesis at every nonnegative real; the proof needs only the natural numbers, so
`Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` is the sharper statement. -/
theorem Measure.ext_of_forall_integral_exp_neg_mul_eq {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ t : ℝ, 0 ≤ t →
      ∫ x, Real.exp (-t * (x : ℝ)) ∂μ = ∫ x, Real.exp (-t * (x : ℝ)) ∂ν) :
    μ = ν :=
  Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n => h n (Nat.cast_nonneg n)

/-- **A finite measure on `ℝ≥0` is determined by its integrals of `e^{-n x²}`** over the natural
numbers `n`, which are the values at `n` of the Laplace transform of its image under `x ↦ x²`. -/
theorem Measure.ext_of_forall_integral_exp_neg_natCast_mul_sq_eq {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, Real.exp (-(n : ℝ) * (x : ℝ) ^ 2) ∂μ
      = ∫ x, Real.exp (-(n : ℝ) * (x : ℝ) ^ 2) ∂ν) :
    μ = ν := by
  have hsq : Measurable fun x : ℝ≥0 ↦ x ^ 2 := by fun_prop
  refine (hsq.measurableEmbedding fun a b h ↦ by simpa using h).map_injective ?_
  refine Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
  rw [integral_map hsq.aemeasurable (by fun_prop), integral_map hsq.aemeasurable (by fun_prop)]
  simpa using h n

/-- **A finite measure on `ℝ` carried by `[0, ∞)` is determined by its moment-generating function
on `(-∞, 0)`**, that is, by its Laplace transform at positive arguments. The total masses are not
assumed equal: they are the common boundary value at `0`. -/
theorem Measure.ext_of_mgf_eqOn_Iio {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : EqOn (mgf id μ) (mgf id ν) (Iio 0)) :
    μ = ν := by
  have hsub (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      Iio (0 : ℝ) ⊆ integrableExpSet id ρ :=
    fun t ht ↦ integrable_exp_mul_of_ge t 0 (le_of_lt ht) aemeasurable_id hρ
  have hEq : EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re ∈ Iio 0} :=
    eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio 0) (hsub μ hμ)
      (analyticOnNhd_complexMGF.mono fun _ hz ↦ interior_maximal (hsub ν hν) isOpen_Iio hz)
      fun t ht ↦ by rw [complexMGF_ofReal, h ht]
  have hcl : EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re ≤ 0} := by
    refine hEq.of_subset_closure (continuousOn_complexMGF_of_nonneg aemeasurable_id hμ)
      (continuousOn_complexMGF_of_nonneg aemeasurable_id hν) (fun _ hz ↦ le_of_lt hz) ?_
    simp only [mem_Iio, Complex.closure_setOfPred_re_lt]
    exact Subset.rfl
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact hcl (by simp)

end TauCeti
