/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Analytic
import TauCeti.Probability.Distributions.Gaussian.Decomposition
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Marcinkiewicz's theorem

Let `μ` be a probability measure on `ℝ` whose characteristic function is `exp ∘ Q` near `0` for a
complex polynomial `Q`. Then `Q` has degree at most two and `μ` is normal. A point mass counts as
normal, as in Mathlib, and no moment is assumed. The theorem turns functional equations for
logarithms of characteristic functions, whose solutions are polynomials, into characterizations of
the normal law, such as the Darmois–Skitovich theorem.

Since `exp ∘ Q` is entire, `μ` has exponential moments of every order and `exp (Q (-i z))` is its
complex moment-generating function on all of `ℂ`
(`TauCeti.eq_integral_cexp_of_charFun_eventuallyEq`). A complex moment-generating function `M`
satisfies `‖M z‖ ≤ M (Re z)`, an inequality on real parts of polynomials that forces degree at
most two (`TauCeti.natDegree_le_two_of_complexMGF_eq_cexp_eval`), and then `M` is that of a normal
law (`TauCeti.hasLaw_gaussianReal_of_complexMGF_eq_cexp_eval`).

## Main results

* `TauCeti.natDegree_le_two_of_charFun_eventuallyEq_cexp_eval`: the degree bound, for any finite
  measure.
* `TauCeti.eq_gaussianReal_of_charFun_eventuallyEq_cexp_eval`: `μ` is the normal law with mean
  `Im q₁` and variance `-2 Re q₂`, where `qₖ` are the coefficients of `Q`.
* `TauCeti.isGaussian_of_charFun_eventuallyEq_cexp_eval`: **Marcinkiewicz's theorem**, `μ` is
  normal.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995 (revised 2008), Theorem 2.5.3.
* J. Marcinkiewicz, *Sur une propriété de la loi de Gauß*, Math. Z. 44 (1939), 612–618.
-/

public section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory
open scoped Topology

namespace TauCeti

variable {μ : Measure ℝ} {Q : ℂ[X]}

/-- If the characteristic function of a finite measure is `exp ∘ Q` near `0`, then its complex
moment-generating function is `z ↦ exp (Q (-i z))` on all of `ℂ`. -/
private theorem complexMGF_id_eq_cexp_eval_comp [IsFiniteMeasure μ]
    (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (Q.eval (t : ℂ))) (z : ℂ) :
    complexMGF id μ z = cexp ((Q.comp (C (-I) * X)).eval z) := by
  have hQ : DifferentiableOn ℂ (fun w ↦ cexp (Q.eval w)) (Metric.ball 0 (‖z‖ + 1)) :=
    (Polynomial.differentiable Q).cexp.differentiableOn
  have hz := eq_integral_cexp_of_charFun_eventuallyEq h hQ (z := -I * z) (by simp)
  simp only [eval_comp, eval_mul, eval_C, eval_X, hz, complexMGF, id, ← mul_assoc, mul_neg,
    I_mul_I, neg_neg, one_mul]

/-- **Marcinkiewicz's theorem, degree bound.** If the characteristic function of a finite measure
`μ` on `ℝ` agrees near `0` with `exp ∘ Q` for a complex polynomial `Q`, then `Q` has degree at most
two. -/
theorem natDegree_le_two_of_charFun_eventuallyEq_cexp_eval [IsFiniteMeasure μ]
    (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (Q.eval (t : ℂ))) : Q.natDegree ≤ 2 := by
  have := natDegree_le_two_of_complexMGF_eq_cexp_eval (complexMGF_id_eq_cexp_eval_comp h)
  rwa [natDegree_comp, natDegree_C_mul_X _ (neg_ne_zero.2 I_ne_zero), mul_one] at this

/-- **Marcinkiewicz's theorem, identification of the law.** If the characteristic function of a
probability measure `μ` on `ℝ` agrees near `0` with `exp ∘ Q` for a complex polynomial `Q`, then
`μ` is the normal law with mean `Im q₁` and variance `-2 Re q₂`, where `qₖ` is the coefficient of
`Q` of degree `k`. -/
theorem eq_gaussianReal_of_charFun_eventuallyEq_cexp_eval [IsProbabilityMeasure μ]
    (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (Q.eval (t : ℂ))) :
    μ = gaussianReal (Q.coeff 1).im (-2 * (Q.coeff 2).re).toNNReal := by
  have := (hasLaw_gaussianReal_of_complexMGF_eq_cexp_eval
    (complexMGF_id_eq_cexp_eval_comp h)).map_eq
  simpa [-map_neg, neg_mul] using this

/-- **Marcinkiewicz's theorem.** If the characteristic function of a probability measure `μ` on
`ℝ` agrees near `0` with `exp ∘ Q` for a complex polynomial `Q`, then `μ` is normal. The variance
may be zero, and no moment is assumed. -/
theorem isGaussian_of_charFun_eventuallyEq_cexp_eval [IsProbabilityMeasure μ]
    (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (Q.eval (t : ℂ))) : IsGaussian μ := by
  rw [eq_gaussianReal_of_charFun_eventuallyEq_cexp_eval h]
  infer_instance

end TauCeti
