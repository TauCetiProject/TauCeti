/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.Rademacher.CoordinateProducts

/-!
# Hutchinson's trace estimator

`integral_hutchinson` shows that the mean of the quadratic form for `A` is `A.trace`
when the probe has pairwise independent coordinates with law `rademacherMeasure`.
This unbiasedness identity is the starting point for variance and concentration estimates.
The coordinate-product lemmas are in
`TauCeti.Probability.Distributions.Rademacher.CoordinateProducts`.

## References

* H. Avron and S. Toledo, *Randomized algorithms for estimating the trace of an implicit
  symmetric positive semi-definite matrix*, Lemma 1.
-/

public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.HasLaw Matrix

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
  classical
  have hterm (i j : ι) : Integrable (fun ω ↦ A i j * (z ω i * z ω j)) μ :=
    ((hz i).integrable_mul_of_hasLaw_rademacherMeasure (hz j)).const_mul (A i j)
  calc
    _ = ∑ i, ∫ ω, ∑ j, A i j * (z ω i * z ω j) ∂μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm (z _ _) (A _ _)]
      exact integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm i j))
    _ = ∑ i, A i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ hterm i j)]
      simp only [integral_const_mul, integral_mul_of_hasLaw_rademacherMeasure hz hindep,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = A.trace := by simp only [Matrix.trace, Matrix.diag_apply]

end TauCeti.Probability
