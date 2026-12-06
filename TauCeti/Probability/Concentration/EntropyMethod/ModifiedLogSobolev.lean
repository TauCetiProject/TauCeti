/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The modified logarithmic Sobolev inequality

On a finite product of probability spaces, the entropy of `exp (t f)` is bounded by a sum over
the coordinates of the mean of `exp (t f) φ (-t (f - gᵢ))`, where `φ u = exp u - u - 1` and each
`gᵢ` is any measurable function that does not depend on the `i`-th coordinate. This is the
entry point of the entropy method for functions of independent variables: bounds on the local
oscillations `f - gᵢ` turn into bounds on the entropy, and through Herbst's argument into
concentration inequalities.

## Main results

* `TauCeti.entropy_exp_le_sum_lintegral`: the modified logarithmic Sobolev inequality, with the
  right side a sum of lower integrals of nonnegative functions.
* `TauCeti.integrable_exp_mul_of_integrable_mul_exp`: under a finite measure, integrability of
  `X exp (t X)` implies that of `exp (t X)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.6.
-/

public section

open MeasureTheory MeasureTheory.Measure Real

open scoped ENNReal

namespace TauCeti

/-- Under a finite measure, integrability of `X exp (t X)` implies integrability of `exp (t X)`:
where `|X| ≥ 1` the second is dominated by the first, and where `|X| < 1` it is at most
`exp |t|`. -/
theorem integrable_exp_mul_of_integrable_mul_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {t : ℝ} (hX : AEMeasurable X μ)
    (h : Integrable (fun ω ↦ X ω * exp (t * X ω)) μ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ := by
  refine Integrable.mono' (h.norm.add (integrable_const (exp |t|)))
    ((hX.const_mul t).exp.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply, norm_mul,
    Real.norm_of_nonneg (exp_pos _).le]
  have he := exp_pos (t * X ω)
  rcases le_or_gt 1 ‖X ω‖ with h1 | h1
  · nlinarith [exp_pos |t|]
  · have hle : t * X ω ≤ |t| := by
      calc t * X ω ≤ |t * X ω| := le_abs_self _
        _ = |t| * ‖X ω‖ := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg t) h1.le
    nlinarith [exp_le_exp.2 hle, norm_nonneg (X ω)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **The modified logarithmic Sobolev inequality.** Let `f` be measurable on a finite product
of probability spaces with `f exp (t f)` integrable (so that `exp (t f)` is integrable too), and
let each `g i` be measurable and independent of the `i`-th coordinate. Then the entropy of
`exp (t f)` is at most `∑ i, E [exp (t f) φ (-t (f - g i))]` with `φ u = exp u - u - 1`. -/
theorem entropy_exp_le_sum_lintegral {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x) {t : ℝ}
    (hfexp : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P)) :
    ENNReal.ofReal (entropy (Measure.pi P) (fun x ↦ exp (t * f x))) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal (exp (t * f x) *
        (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1)) ∂(Measure.pi P) := by
  have hexp := integrable_exp_mul_of_integrable_mul_exp hf.aemeasurable hfexp
  have hlog : Integrable (fun x ↦ exp (t * f x) * log (exp (t * f x))) (Measure.pi P) :=
    (hfexp.const_mul t).congr (.of_forall fun x ↦ by simp only [log_exp]; ring)
  refine (entropy_pi_le P (.of_forall fun x ↦ (exp_pos _).le)
    (by fun_prop : Measurable fun x ↦ exp (t * f x)).aestronglyMeasurable hlog).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  -- the integrand on the right, as a function of the point
  set h : (∀ i, α i) → ℝ := fun x ↦
    exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1) with hh
  have hhm : Measurable h := by fun_prop
  have hh0 (x : ∀ i, α i) : 0 ≤ h x := by
    have := add_one_le_exp (-(t * (f x - g i x)))
    exact mul_nonneg (exp_pos _).le (by linarith)
  rw [← lintegral_pi_update P hhm.ennreal_ofReal i]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_memLp_pi_update P i (memLp_one_iff_integrable.2 hexp),
    ae_memLp_pi_update P i (memLp_one_iff_integrable.2 hlog)] with x h₁ h₂
  -- on the section through `x`, the variational formula with the constant `exp (t * g i x)`
  have hvar := entropy_le_integral_mul_log_sub (P i) (.of_forall fun y ↦ (exp_pos _).le)
    (memLp_one_iff_integrable.1 h₁) (memLp_one_iff_integrable.1 h₂) (exp_pos (t * g i x))
  have hsec : (fun y ↦ exp (t * f (Function.update x i y)) *
      (log (exp (t * f (Function.update x i y))) - log (exp (t * g i x))) -
      (exp (t * f (Function.update x i y)) - exp (t * g i x))) =
      fun y ↦ h (Function.update x i y) := by
    funext y
    have he : exp (t * f (Function.update x i y)) *
        exp (-(t * (f (Function.update x i y) - g i x))) = exp (t * g i x) := by
      rw [← exp_add]
      ring_nf
    simp only [hh, hgi, log_exp]
    linear_combination -he
  rw [hsec] at hvar
  rw [entropyAlong_def]
  refine (ENNReal.ofReal_le_ofReal hvar).trans ?_
  by_cases hint : Integrable (fun y ↦ h (Function.update x i y)) (P i)
  · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ hh0 _)]
  · simp [integral_undef hint]

end TauCeti
