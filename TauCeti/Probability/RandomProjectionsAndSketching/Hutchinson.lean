/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.Integration

/-!
# Hutchinson's trace estimator

`integral_hutchinson` shows that the mean of the quadratic form for `A` is `A.trace`
when the probe has pairwise independent coordinates with law `rademacherMeasure`.
This unbiasedness identity is the starting point for variance and concentration estimates.
The proof specializes
`TauCeti.integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_indepFun`.

## References

* H. Avron and S. Toledo, *Randomized algorithms for estimating the trace of an implicit
  symmetric positive semi-definite matrix*, Lemma 1.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.Probability

/-- Hutchinson’s trace estimator is unbiased: if the coordinates of `z` have law
`rademacherMeasure` and are pairwise independent, the integral of the quadratic form for `A`
equals `A.trace` (Avron–Toledo, Lemma 1, stated there for symmetric matrices).
No symmetry of `A` is needed here. -/
theorem integral_hutchinson {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ}
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ z ω i) ⟂ᵢ[μ] (fun ω ↦ z ω j))
    (A : Matrix ι ι ℝ) : (∫ ω, z ω ⬝ᵥ (A *ᵥ z ω) ∂μ) = A.trace := by
  have hid (i : ι) : Integrable (fun ω ↦ z ω i) μ :=
    (hz i).integrable_comp (integrable_rademacherMeasure id)
  have hsq : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) rademacherMeasure :=
    integrable_rademacherMeasure _
  have hz_sq (i : ι) : Integrable (fun ω ↦ ‖z ω i‖ ^ 2) μ :=
    (hz i).integrable_comp hsq
  have hz_mean (i : ι) : (∫ ω, z ω i ∂μ) = 0 :=
    (hz i).integral_eq.trans integral_id_rademacherMeasure
  have hsecond (i : ι) : (∫ ω, ‖z ω i‖ ^ 2 ∂μ) = 1 := by
    calc
      _ = ∫ x : ℝ, ‖x‖ ^ 2 ∂rademacherMeasure := (hz i).integral_comp hsq.1
      _ = 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, ite_eq_left (by decide : Even (2 : ℕ))] using
          (integral_pow_rademacherMeasure 2)
  simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq, hsecond, mul_one, Matrix.trace,
    Matrix.diag_apply] using
    (TauCeti.integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_indepFun
      hindep hid hz_sq hz_mean A).2

end TauCeti.Probability
