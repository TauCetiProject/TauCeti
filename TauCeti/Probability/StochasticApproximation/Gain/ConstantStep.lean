/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.StochasticApproximation.Gain.Basic
public import TauCeti.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Normed.Algebra.GelfandRadius

/-!
# The constant-step gain lemma

A positive constant step `η` is admissible for a real square matrix `A` exactly when the step
matrix `1 - η • A` is Schur stable (`Matrix.isAdmissibleStepSize_const_iff_isSchurStable`): the
complex eigenvalues of `1 - η • A` are the numbers `1 - η μ` for `μ` a complex eigenvalue of `A`.
The powers of a Schur stable matrix tend to zero, so their operator norms are summable.

With a constant step, the gain of the forcing at time `i` in the sum of the first `t` updated
errors differs from `A⁻¹` by `-A⁻¹ * (1 - η • A) ^ (t - i)` (`Matrix.gainMatrix_const_sub_inv`).
This gives the gain lemma of Polyak and Juditsky in the constant regime
(`Matrix.IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto_const`): summability of the
powers bounds the gains and the initial gains uniformly, and since the powers tend to zero, the
Cesàro mean of the gain errors `‖Bᵗᵢ - A⁻¹‖` tends to zero in the Euclidean operator norm.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Lemma 1.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, display (47).
-/

public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {η : ℝ}

/-- The constant-step gain lemma. An admissible constant step gives uniformly bounded gains
and initial gains, and the Cesàro mean of the gain errors tends to zero. -/
theorem IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto_const
    (h : A.IsAdmissibleStepSize (fun _ ↦ η)) :
    (∃ C : ℝ, ∀ t i, ‖A.gainMatrix (fun _ ↦ η) t i‖ ≤ C) ∧
    (∃ C : ℝ, ∀ t, ‖A.initialGain (fun _ ↦ η) t‖ ≤ C) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖A.gainMatrix (fun _ ↦ η) t i - A⁻¹‖)
      atTop (𝓝 0) := by
  set M : Matrix n n ℝ := 1 - η • A
  have hM : IsTopologicallyNilpotent M :=
    (isAdmissibleStepSize_const_iff_isSchurStable.mp h).2.isTopologicallyNilpotent
  have hs : Summable fun j : ℕ ↦ ‖M ^ j‖ := hM.summable_norm_pow
  have hs' : Summable fun j : ℕ ↦ ‖M ^ (j + 1)‖ := (summable_nat_add_iff 1).mpr hs
  refine ⟨⟨‖η‖ * ∑' j : ℕ, ‖M ^ j‖, fun t i ↦ ?_⟩,
    ⟨∑' j : ℕ, ‖M ^ (j + 1)‖, fun t ↦ ?_⟩, ?_⟩
  · simp only [gainMatrix_def, stepProduct_const, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
  · simp only [initialGain_def, stepProduct_const]
    exact (norm_sum_le _ _).trans (hs'.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  · -- Reversed, the gain errors are `-A⁻¹ * M ^ (j + 1)`, which tend to zero.
    have hrev (t : ℕ) : ∑ i ∈ range t, ‖A.gainMatrix (fun _ ↦ η) t i - A⁻¹‖ =
        ∑ j ∈ range t, ‖A⁻¹ * M ^ (j + 1)‖ := by
      simpa [gainMatrix_const_sub_inv A h.isPositivelyStable_of_const.isUnit] using
        sum_range_add_sub_eq (fun j ↦ ‖A⁻¹ * M ^ j‖) 0 t
    simp only [hrev]
    simpa using (((hM.comp (tendsto_add_atTop_nat 1)).const_mul A⁻¹).norm).cesaro

end Matrix
