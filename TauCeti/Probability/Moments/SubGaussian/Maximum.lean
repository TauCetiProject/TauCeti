/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGamma

/-!
# The expected maximum of finitely many sub-Gaussian variables

If `Y_j`, for `j` in a nonempty finite set `s` of `N` indices, each have a sub-Gaussian moment
generating function with variance proxy `c`, then, with no independence assumed,

`𝔼 max_{j ∈ s} Y_j ≤ √(2 c log N)`

(`TauCeti.integral_sup'_le_of_hasSubgaussianMGF`), and the two-sided form
`𝔼 max_{j ∈ s} |Y_j| ≤ √(2 c log (2N))` (`TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF`).
These are the finite maximal inequalities behind chaining bounds: Dudley's entropy bound for the
supremum of a Gaussian or sub-Gaussian process applies them at each scale of a chain of nets.

The one-sided bound is the case of scale parameter `0` of the expected maximum of sub-gamma
variables, `TauCeti.HasSubgammaMGF.integral_sup'_le`, since a sub-Gaussian variable is sub-gamma
with scale `0` (`ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF`). The two-sided bound applies
it to the `2N` variables `Y_j` and `-Y_j`.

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

/-- **Maximal inequality** for finitely many sub-Gaussian variables: if `Y_j` has a sub-Gaussian
moment generating function with variance proxy `c` for each `j` in a nonempty finite set `s` of
`N` indices, then `𝔼 max_{j ∈ s} Y_j ≤ √(2 c log N)`. No independence is assumed. -/
theorem integral_sup'_le_of_hasSubgaussianMGF [IsZeroOrProbabilityMeasure μ] (hs : s.Nonempty)
    (hY : ∀ j ∈ s, HasSubgaussianMGF (Y j) c μ) :
    ∫ ω, (s.sup' hs fun j ↦ Y j ω) ∂μ ≤ √(2 * c * Real.log s.card) :=
  (HasSubgammaMGF.integral_sup'_le hs fun j hj ↦ (hY j hj).hasSubgammaMGF).trans_eq (by simp)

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
