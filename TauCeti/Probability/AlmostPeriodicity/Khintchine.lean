/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# The second moment of Rademacher sums

`TauCeti.Probability.integral_norm_sq_sum_rademacher_eq_sum_norm_sq` is the exponent-two
Khintchine identity. It uses `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`
to cancel the off-diagonal terms in the expansion of the squared norm.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The expected squared norm of a finite sum of pairwise independent Rademacher signs times fixed
vectors is the sum of the squared norms of the vectors. Only pairwise independence on the
summation set is required. A Rademacher sign has the fair Bernoulli law on `1` and `-1`.
The real inner product formulation includes complex coefficients. -/
theorem integral_norm_sq_sum_rademacher_eq_sum_norm_sq
    {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ι → Ω → ℝ} {s : Finset ι}
    (hindep : Set.Pairwise (↑s : Set ι) (fun i j ↦ IndepFun (ε i) (ε j) μ))
    (hlaw : ∀ i ∈ s, HasLaw (ε i) Ber(1, -1, ⟨1 / 2, by norm_num, by norm_num⟩) μ) (z : ι → E) :
    (∫ ω, ‖∑ i ∈ s, ε i ω • z i‖ ^ 2 ∂μ) = ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have hLp (i : ι) (hi : i ∈ s) : MemLp (ε i) 2 μ :=
    (memLp_two_iff_integrable_sq (hlaw i hi).aemeasurable.aestronglyMeasurable).2
      ((hlaw i hi).integrable_fun_comp (integrable_bernoulliMeasure _ _ _ (fun x ↦ x ^ 2)))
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
      (hlaw i hi).integral_eq, integral_bernoulliMeasure]
    norm_num only [smul_eq_mul, zero_mul]
  rw [integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint horth]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  refine ((hlaw i hi).integral_comp (f := fun x ↦ ‖x • z i‖ ^ 2) (by fun_prop)).trans ?_
  simp only [integral_bernoulliMeasure, one_smul, neg_smul, norm_neg, smul_eq_mul,
    ← add_mul, add_sub_cancel, one_mul]

end TauCeti.Probability
