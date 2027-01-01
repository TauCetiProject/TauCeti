/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# Almost sure convergence of row averages of an array

Let `X n i`, for `i` in a finite type `ι n`, be the `n`th row of an array of square-integrable
real random variables. If the variables of each row are pairwise uncorrelated, all variances are at
most `V`, and the reciprocals of the row lengths are summable, then the averages of the centred
rows tend to zero almost surely. Nothing is assumed about the joint law of different rows, so the
result applies to random matrices of growing size with an arbitrary coupling of the sizes.

## Main results

* `TauCeti.Probability.ae_tendsto_inv_card_mul_sum_sub_integral`: almost sure convergence of the
  centred row averages.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

/-- **A law of large numbers for arrays with an arbitrary coupling of the rows.** If the
square-integrable variables of each row of an array are pairwise uncorrelated, their variances are
at most `V` throughout, and the reciprocals of the row lengths are summable, then the averages of
the centred rows tend to zero almost surely. -/
theorem ae_tendsto_inv_card_mul_sum_sub_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {X : ∀ n, ι n → Ω → ℝ} {V : ℝ} (hX : ∀ n i, MemLp (X n i) 2 P)
    (hcov : ∀ n, Pairwise fun i j ↦ cov[X n i, X n j; P] = 0)
    (hvar : ∀ n i, Var[X n i; P] ≤ V)
    (hcard : Summable fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (X n i ω - ∫ ω', X n i ω' ∂P)) atTop (𝓝 0) := by
  have hmem (n : ℕ) : MemLp (fun ω ↦ ∑ i, (Fintype.card (ι n) : ℝ)⁻¹ * X n i ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hX n i).const_mul _
  have hbound (n : ℕ) : Var[fun ω ↦ ∑ i, (Fintype.card (ι n) : ℝ)⁻¹ * X n i ω; P] ≤
      (Fintype.card (ι n) : ℝ)⁻¹ * V := by
    rw [variance_weighted_coordinate_sum_of_covariance_eq_zero _ (fun i _ ↦ hX n i)
      ((hcov n).set_pairwise _), ← Finset.mul_sum]
    calc ((Fintype.card (ι n) : ℝ)⁻¹) ^ 2 * ∑ i, Var[X n i; P]
        ≤ ((Fintype.card (ι n) : ℝ)⁻¹) ^ 2 * (Fintype.card (ι n) * V) := by
          gcongr
          simpa using Finset.sum_le_card_nsmul Finset.univ _ V fun i _ ↦ hvar n i
      _ = (Fintype.card (ι n) : ℝ)⁻¹ * V := by
          simpa only [inv_inv, ← mul_assoc, ← sq] using
            congrArg (· * V) (mul_self_mul_inv (Fintype.card (ι n) : ℝ)⁻¹)
  filter_upwards [ae_tendsto_sub_integral_of_summable_variance hmem
    ((hcard.mul_right V).of_nonneg_of_le (fun n ↦ variance_nonneg _ _) hbound)] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ ((hX n i).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]

end TauCeti.Probability
