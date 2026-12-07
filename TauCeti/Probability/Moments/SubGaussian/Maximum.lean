/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The expected maximum of finitely many sub-Gaussian variables

If `Y_j`, for `j` in a nonempty finite set `s` of `N` indices, each have a sub-Gaussian moment
generating function with variance proxy `c`, then, with no independence assumed,

`𝔼 max_{j ∈ s} Y_j ≤ √(2 c log N)`

(`TauCeti.integral_sup'_le_of_hasSubgaussianMGF`), and the two-sided form
`𝔼 max_{j ∈ s} |Y_j| ≤ √(2 c log (2N))` (`TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF`).
These are the finite maximal inequalities behind chaining bounds: Dudley's entropy bound for the
supremum of a Gaussian or sub-Gaussian process applies them at each scale of a chain of nets.

The proof bounds the moment generating function of the maximum by the sum of those of the `Y_j`,
`𝔼 exp (t max_j Y_j) ≤ N exp (c t² / 2)` (`TauCeti.mgf_sup'_le_of_hasSubgaussianMGF`), which holds
for every real `t` because the maximum is one of the `Y_j` pointwise. Jensen's inequality then
gives `t 𝔼 max_j Y_j ≤ log N + c t² / 2` for `t > 0`, and the infimum of the right side divided by
`t` over `t > 0` is `√(2 c log N)`.

The bounds are stated for a zero or probability measure. For the zero measure both sides of each
are trivial; for a measure of total mass strictly between `0` and `1` the first bound can fail:
`Y = 1` under `μ = δ₀ / 2` has a sub-Gaussian moment generating function with proxy `2`, and
`𝔼 Y = 1 / 2 > 0 = √(2 · 2 · log 1)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Theorem 2.5.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*,
  Lemma 2.2.2.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {s : Finset ι}
  {Y : ι → Ω → ℝ} {c : ℝ≥0}

/-- The moment generating function of the maximum of finitely many random variables with
sub-Gaussian moment generating functions of variance proxy `c` is at most `N exp (c t² / 2)`, for
`N` the number of variables and every real `t`. No independence is assumed. -/
theorem mgf_sup'_le_of_hasSubgaussianMGF (hs : s.Nonempty)
    (hY : ∀ j ∈ s, HasSubgaussianMGF (Y j) c μ) (t : ℝ) :
    mgf (fun ω ↦ s.sup' hs fun j ↦ Y j ω) μ t ≤ s.card * exp (c * t ^ 2 / 2) := by
  have hpoint (ω : Ω) :
      exp (t * s.sup' hs fun j ↦ Y j ω) ≤ ∑ j ∈ s, exp (t * Y j ω) := by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hs fun j ↦ Y j ω
    rw [hjeq]
    exact Finset.single_le_sum (f := fun i ↦ exp (t * Y i ω)) (fun i _ ↦ (exp_pos _).le) hj
  have hsum : Integrable (fun ω ↦ ∑ j ∈ s, exp (t * Y j ω)) μ :=
    integrable_finsetSum _ fun j hj ↦ (hY j hj).integrable_exp_mul t
  calc mgf (fun ω ↦ s.sup' hs fun j ↦ Y j ω) μ t
      ≤ ∫ ω, ∑ j ∈ s, exp (t * Y j ω) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ (exp_pos _).le) hsum (.of_forall hpoint)
    _ = ∑ j ∈ s, mgf (Y j) μ t := integral_finsetSum _ fun j hj ↦
        (hY j hj).integrable_exp_mul t
    _ ≤ ∑ _j ∈ s, exp (c * t ^ 2 / 2) := Finset.sum_le_sum fun j hj ↦ (hY j hj).mgf_le t
    _ = s.card * exp (c * t ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Maximal inequality** for finitely many sub-Gaussian variables: if `Y_j` has a sub-Gaussian
moment generating function with variance proxy `c` for each `j` in a nonempty finite set `s` of
`N` indices, then `𝔼 max_{j ∈ s} Y_j ≤ √(2 c log N)`. No independence is assumed. -/
theorem integral_sup'_le_of_hasSubgaussianMGF [IsZeroOrProbabilityMeasure μ] (hs : s.Nonempty)
    (hY : ∀ j ∈ s, HasSubgaussianMGF (Y j) c μ) :
    ∫ ω, (s.sup' hs fun j ↦ Y j ω) ∂μ ≤ √(2 * c * Real.log s.card) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · rw [integral_zero_measure]
    exact sqrt_nonneg _
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hM : Integrable (fun ω ↦ s.sup' hs fun j ↦ Y j ω) μ :=
    integrable_finset_sup' hs fun j hj ↦ (hY j hj).integrable
  have hbound (t : ℝ) (ht : 0 < t) : ∫ ω, (s.sup' hs fun j ↦ Y j ω) ∂μ ≤
      Real.log s.card / t + c / 2 * t := by
    have hexp : Integrable (fun ω ↦ exp (t * s.sup' hs fun j ↦ Y j ω)) μ := by
      refine (integrable_finsetSum s fun j hj ↦ (hY j hj).integrable_exp_mul t).mono'
        (continuous_exp.comp_aestronglyMeasurable (hM.aestronglyMeasurable.const_mul t))
        (.of_forall fun ω ↦ ?_)
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hs fun j ↦ Y j ω
      rw [norm_of_nonneg (exp_pos _).le, hjeq]
      exact Finset.single_le_sum (f := fun i ↦ exp (t * Y i ω))
        (fun i _ ↦ (exp_pos _).le) hj
    -- Jensen's inequality for `exp` and the bound on the moment generating function.
    have hJensen : exp (t * ∫ ω, (s.sup' hs fun j ↦ Y j ω) ∂μ) ≤
        exp (Real.log s.card + c * t ^ 2 / 2) := by
      rw [exp_add, exp_log hN, ← integral_const_mul]
      exact (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (by simp)
        (hM.const_mul t) hexp).trans (mgf_sup'_le_of_hasSubgaussianMGF hs hY t)
    rw [exp_le_exp] at hJensen
    rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
    linarith
  calc ∫ ω, (s.sup' hs fun j ↦ Y j ω) ∂μ
      ≤ 2 * √(Real.log s.card * (c / 2)) :=
        le_two_mul_sqrt_mul_of_forall_le (log_nonneg (by exact_mod_cast hs.card_pos))
          (by positivity) hbound
    _ = √(2 * c * Real.log s.card) := by
      rw [show 2 * (c : ℝ) * Real.log s.card = 2 ^ 2 * (Real.log s.card * (c / 2)) by ring,
        sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]

/-- **Maximal inequality** for the absolute values of finitely many sub-Gaussian variables: if
`Y_j` has a sub-Gaussian moment generating function with variance proxy `c` for each `j` in a
nonempty finite set `s` of `N` indices, then `𝔼 max_{j ∈ s} |Y_j| ≤ √(2 c log (2N))`. No
independence is assumed. -/
theorem integral_sup'_abs_le_of_hasSubgaussianMGF [IsZeroOrProbabilityMeasure μ]
    (hs : s.Nonempty) (hY : ∀ j ∈ s, HasSubgaussianMGF (Y j) c μ) :
    ∫ ω, (s.sup' hs fun j ↦ |Y j ω|) ∂μ ≤ √(2 * c * Real.log (2 * s.card)) := by
  -- Apply the one-sided inequality to the `2N` variables `Y_j` and `-Y_j`.
  have hs₂ : (s.disjSum s).Nonempty :=
    ⟨.inl hs.choose, Finset.inl_mem_disjSum.2 hs.choose_spec⟩
  have hY₂ : ∀ k ∈ s.disjSum s, HasSubgaussianMGF (Sum.elim Y (-Y) k) c μ := by
    rintro (j | j) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hj
    · exact hY j hj
    · exact (hY j hj).neg
  have hcard : ((s.disjSum s).card : ℝ) = 2 * s.card := by
    rw [Finset.card_disjSum, Nat.cast_add, two_mul]
  have heq : (fun ω ↦ s.sup' hs fun j ↦ |Y j ω|) =
      fun ω ↦ (s.disjSum s).sup' hs₂ fun k ↦ Sum.elim Y (-Y) k ω := by
    funext ω
    refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ abs_le'.2 ⟨?_, ?_⟩) (Finset.sup'_le _ _ ?_)
    · exact Finset.le_sup' (fun k ↦ Sum.elim Y (-Y) k ω) (Finset.inl_mem_disjSum.2 hj)
    · exact Finset.le_sup' (fun k ↦ Sum.elim Y (-Y) k ω) (Finset.inr_mem_disjSum.2 hj)
    · rintro (j | j) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hj
      · exact (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |Y j ω|) hj)
      · exact (neg_le_abs _).trans (Finset.le_sup' (fun j ↦ |Y j ω|) hj)
  rw [heq, ← hcard]
  exact integral_sup'_le_of_hasSubgaussianMGF hs₂ hY₂

end TauCeti
