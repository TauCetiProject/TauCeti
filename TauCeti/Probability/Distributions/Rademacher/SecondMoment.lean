/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Moments.CenteredFiniteVariance
import Mathlib.Probability.Independence.Integration

/-!
# The second moment of Rademacher sums

`TauCeti.Probability.integral_norm_sum_smul_sq_eq_sum_norm_sq` gives the exponent-two
Khintchine identity for signs with law `TauCeti.Probability.rademacherMeasure`. It provides
the base case for higher-moment bounds for weighted Rademacher sums.

`TauCeti.Probability.centeredFiniteVariance_rademacherMeasure` records that the fair sign law is
centered with a positive second moment, the standing hypothesis
`MeasureTheory.Measure.CenteredFiniteVariance` on the increments of a random walk conditioned to
stay positive.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The expected squared norm of a finite sum of pairwise independent Rademacher signs times fixed
vectors is the sum of the squared norms of the vectors. Only pairwise independence on the
summation set is required. The signs have law `rademacherMeasure`.
The real inner product formulation includes complex coefficients. -/
theorem integral_norm_sum_smul_sq_eq_sum_norm_sq
    {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ι → Ω → ℝ} {s : Finset ι}
    (hindep : Set.Pairwise (↑s : Set ι) (fun i j ↦ IndepFun (ε i) (ε j) μ))
    (hlaw : ∀ i ∈ s, HasLaw (ε i) rademacherMeasure μ) (z : ι → E) :
    (∫ ω, ‖∑ i ∈ s, ε i ω • z i‖ ^ 2 ∂μ) = ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have hLp (i : ι) (hi : i ∈ s) : MemLp (ε i) 2 μ :=
    (memLp_two_iff_integrable_sq (hlaw i hi).aemeasurable.aestronglyMeasurable).2
      ((hlaw i hi).integrable_comp_rademacherMeasure (fun x ↦ x ^ 2))
  have hinner (i j : ι) (ω : Ω) :
      ⟪ε i ω • z i, ε j ω • z j⟫ = (ε i ω * ε j ω) * ⟪z i, z j⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω ↦ ⟪ε i ω • z i, ε j ω • z j⟫) μ := by
    simp only [hinner]
    exact ((hLp i hi).integrable_mul (hLp j hj)).mul_const _
  have horth : Set.Pairwise ↑s fun i j ↦
      (∫ ω, ⟪ε i ω • z i, ε j ω • z j⟫ ∂μ) = 0 := by
    intro i hi j hj hij
    simp only [hinner, integral_mul_const]
    rw [(hindep hi hj hij).integral_fun_mul_eq_mul_integral
      (hLp i hi).aestronglyMeasurable (hLp j hj).aestronglyMeasurable,
      (hlaw i hi).integral_rademacherMeasure, zero_mul, zero_mul]
  rw [integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint horth]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_mul_const,
    (hlaw i hi).integral_pow_rademacherMeasure]
  norm_num

/-- The fair sign law, with increments `±1` of probability `1 / 2` each, is square integrable
and centered, with a positive second moment: it satisfies
`MeasureTheory.Measure.CenteredFiniteVariance`. -/
theorem centeredFiniteVariance_rademacherMeasure :
    rademacherMeasure.CenteredFiniteVariance where
  memLp := HasLaw.id.memLp_rademacherMeasure 2
  integral_eq_zero := integral_id_rademacherMeasure
  integral_sq_pos := by simp

end TauCeti.Probability
