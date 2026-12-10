/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Probability.StochasticApproximation.Gain.Basic
public import TauCeti.Probability.StochasticApproximation.StepSize
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Normed.Algebra.GelfandRadius

/-!
# The constant-step gain lemma

An admissible constant step `η` puts the spectrum of `1 - η • A` inside the unit disc.
The gain of the forcing at time `i` differs from `A⁻¹` by `-A⁻¹ * (1 - η • A) ^ (t - i)`.
The gains and the initial gains are uniformly bounded, and the Cesàro mean of the gain
errors tends to zero in the Euclidean operator norm.
-/

public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator Pointwise ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {η : ℝ}

/-- The powers of the step matrix for an admissible constant step tend to zero. -/
theorem IsAdmissibleStepSize.isTopologicallyNilpotent_one_sub_smul
    (h : A.IsAdmissibleStepSize (fun _ ↦ η)) : IsTopologicallyNilpotent (1 - η • A) := by
  rw [isTopologicallyNilpotent_iff_spectralRadius_map_lt_one]
  let M : Matrix n n ℂ := (1 - η • A).map ((↑) : ℝ → ℂ)
  rcases subsingleton_or_nontrivial (Matrix n n ℂ) with hsub | hnt
  · simpa only [spectralRadius_of_subsingleton] using (zero_lt_one : (0 : ℝ≥0∞) < 1)
  obtain ⟨z, hz, hrad⟩ := spectrum.exists_eNorm_eq_spectralRadius M
  rcases isAdmissibleStepSize_const_iff.mp h with ⟨hη, hspec⟩
  let e : ℂˣ := Units.mk0 (η : ℂ) (by exact_mod_cast hη.ne')
  have hM : M = (algebraMap ℂ (Matrix n n ℂ)) 1 - e • A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [M, e, Matrix.one_apply, apply_ite]
  rw [hM, ← spectrum.singleton_sub_eq, spectrum.unit_smul_eq_smul] at hz
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ e • spectrum ℂ (A.map (algebraMap ℝ ℂ)), 1 - w = z := by
    simpa using hz
  obtain ⟨μ, hμ, rfl⟩ := hw
  rw [← hrad, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
  exact hspec μ hμ

/-- The constant-step gain lemma. An admissible constant step gives uniformly bounded gains
and initial gains, and the Cesàro mean of the gain errors tends to zero. -/
theorem IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto_const
    (h : A.IsAdmissibleStepSize (fun _ ↦ η)) :
    (∃ C : ℝ, ∀ t i, ‖A.gainMatrix (fun _ ↦ η) t i‖ ≤ C) ∧
    (∃ C : ℝ, ∀ t, ‖A.initialGain (fun _ ↦ η) t‖ ≤ C) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖A.gainMatrix (fun _ ↦ η) t i - A⁻¹‖)
      atTop (𝓝 0) := by
  let M : Matrix n n ℝ := 1 - η • A
  have hg := TauCeti.isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mp
    h.isTopologicallyNilpotent_one_sub_smul
  obtain ⟨r, hr, hr1⟩ := exists_between hg
  obtain ⟨K, -, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hr
  have hs : Summable (fun j : ℕ ↦ ‖M ^ j‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hK
      ((summable_geometric_of_lt_one ((gelfandRadius_nonneg M).trans hr.le) hr1).mul_left K)
  have hs' : Summable (fun j : ℕ ↦ ‖M ^ (j + 1)‖) := (summable_nat_add_iff 1).mpr hs
  refine ⟨⟨‖η‖ * ∑' j : ℕ, ‖M ^ j‖, fun t i ↦ ?_⟩,
    ⟨∑' j : ℕ, ‖M ^ (j + 1)‖, fun t ↦ ?_⟩, ?_⟩
  · simp only [gainMatrix_def, stepProduct_const, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
  · simp only [initialGain_def, stepProduct_const]
    exact (norm_sum_le _ _).trans (hs'.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  · have hbound (t : ℕ) :
        ∑ i ∈ range t, ‖A.gainMatrix (fun _ ↦ η) t i - A⁻¹‖ ≤
          ‖A⁻¹‖ * ∑' j : ℕ, ‖M ^ (j + 1)‖ := by
      simp only [gainMatrix_const_sub_inv A h.isPositivelyStable_of_const.isUnit, norm_neg]
      calc
        _ ≤ ∑ i ∈ range t, ‖A⁻¹‖ * ‖M ^ (t - i)‖ := sum_le_sum fun _ _ ↦ norm_mul_le _ _
        _ = ‖A⁻¹‖ * ∑ j ∈ range t, ‖M ^ (j + 1)‖ := by
          rw [← mul_sum, ← sum_range_reflect (fun j ↦ ‖M ^ (j + 1)‖)]
          exact congrArg (‖A⁻¹‖ * ·) (sum_congr rfl fun j hj ↦ by
            have hj' := mem_range.mp hj
            have : t - j = t - 1 - j + 1 := by omega
            rw [this])
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs'.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)
    refine squeeze_zero (fun t ↦ by positivity)
      (fun t ↦ mul_le_mul_of_nonneg_left (hbound t) (by positivity)) ?_
    simpa only [zero_mul] using tendsto_inv_atTop_nhds_zero_nat.mul_const
      (‖A⁻¹‖ * ∑' j : ℕ, ‖M ^ (j + 1)‖)

end Matrix
