/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Hutchinson's trace estimator

`TauCeti.Probability.integral_hutchinson` uses the moments of `rademacherMeasure` and
factorization of integrals for independent pairs to compute the mean of a quadratic form.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.Probability

open scoped Classical in
/-- Products of pairwise independent coordinates with law `rademacherMeasure` are integrable.
Their integral is one on the diagonal and zero off the diagonal. -/
theorem rademacher_coordinate_product {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z : Ω → ι → ℝ}
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ z ω i) ⟂ᵢ[μ] (fun ω ↦ z ω j))
    (i j : ι) : Integrable (fun ω ↦ z ω i * z ω j) μ ∧
      (∫ ω, z ω i * z ω j ∂μ) = if i = j then 1 else 0 := by
  have hcoord (i : ι) : Integrable (fun ω ↦ z ω i) μ ∧ (∫ ω, z ω i ∂μ) = 0 := by
    refine ⟨(hz i).integrable (integrable_rademacherMeasure id), ?_⟩
    exact (hz i).integral_eq.trans integral_id_rademacherMeasure
  by_cases hij : i = j
  · subst j
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) rademacherMeasure :=
      integrable_pow_rademacherMeasure 2
    have hone : (∫ x : ℝ, x ^ 2 ∂rademacherMeasure) = 1 := by
      rw [integral_pow_rademacherMeasure, ite_eq_left (by decide : Even (2 : ℕ))]
    refine ⟨by simpa only [Function.comp_def, pow_two] using (hz i).integrable_comp hsq, ?_⟩
    simpa only [Function.comp_def, pow_two, eq_self, ite_true] using
      ((hz i).integral_comp hsq.aestronglyMeasurable).trans hone
  · refine ⟨(hindep hij).integrable_mul (hcoord i).1 (hcoord j).1, ?_⟩
    rw [(hindep hij).integral_fun_mul_eq_mul_integral
      (hcoord i).1.aestronglyMeasurable (hcoord j).1.aestronglyMeasurable,
      (hcoord i).2, zero_mul, ite_eq_right hij]

/-- Hutchinson’s trace estimator is unbiased: if the coordinates of `z` have law
`rademacherMeasure` and are pairwise independent, the integral of the quadratic form for `A`
equals `A.trace`. No symmetry of `A` is needed (cf. Avron–Toledo, Lemma 1). -/
theorem integral_hutchinson {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ}
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ z ω i) ⟂ᵢ[μ] (fun ω ↦ z ω j))
    (A : Matrix ι ι ℝ) : (∫ ω, z ω ⬝ᵥ (A *ᵥ z ω) ∂μ) = A.trace := by
  classical
  have hterm (i j : ι) : Integrable (fun ω ↦ A i j * (z ω i * z ω j)) μ :=
    (rademacher_coordinate_product hz hindep i j).1.const_mul (A i j)
  calc
    _ = ∑ i, ∫ ω, ∑ j, A i j * (z ω i * z ω j) ∂μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm (z _ _) (A _ _)]
      exact integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm i j))
    _ = ∑ i, A i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ hterm i j)]
      simp only [integral_const_mul, (rademacher_coordinate_product hz hindep i _).2,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = A.trace := by simp only [Matrix.trace, Matrix.diag_apply]

end TauCeti.Probability
