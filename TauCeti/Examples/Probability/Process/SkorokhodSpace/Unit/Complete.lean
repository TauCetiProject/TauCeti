/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Complete
import TauCeti.Probability.Process.SkorokhodSpace.Complete
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation

/-!
# Checks: Billingsley's J1 metric is not complete

These examples check `TauCeti.Probability.Process.SkorokhodSpace.Unit.Complete` on real paths.

* `D([0,1]; ℝ)` is not complete for Billingsley's metric, although `ℝ` is complete.
* The paths `1_{[0, 2⁻ⁿ)}` of the unit interval are Cauchy for this metric and do not converge.
* On the half-line, the paths `1_{[0, 2⁻ⁿ)}` do not converge either, but they are not Cauchy for the
  distance of Ethier and Kurtz, which is complete.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Example 12.2, p. 125.
-/

open Filter Set TauCeti.Cadlag Topology
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SkorokhodUnitComplete

/-- The space `D([0,1]; ℝ)` is not complete for Billingsley's metric. -/
example : ¬CompleteSpace (CadlagUnit ℝ) := by
  rw [CadlagUnit.completeSpace_iff_subsingleton]
  exact not_subsingleton ℝ

/-- The path `1_{[0, 2⁻ⁿ)}` on the half-line. -/
noncomputable def initialStep (n : ℕ) : Cadlag ℝ := finStepPath ![2⁻¹ ^ n] ![1, 0]

/-- The values of `1_{[0, 2⁻ⁿ)}`. -/
@[simp] theorem initialStep_apply {n : ℕ} {t : ℝ≥0} :
    initialStep n t = if t < 2⁻¹ ^ n then 1 else 0 := by
  rw [initialStep, coe_finStepPath_one]

/-- The jump times `2⁻ⁿ` tend to `0` from the right. -/
private theorem tendsto_jumpTime : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) atTop (𝓝[>] 0) :=
  tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)

/-- On the unit interval, the paths `1_{[0, 2⁻ⁿ)}` are Cauchy for Billingsley's metric. -/
example : CauchySeq fun n ↦ restrictUnit 1 (initialStep n) := by
  simp only [initialStep]
  exact (CadlagUnit.cauchy_map_restrictUnit_finStepPath (1 : ℝ) 0).mono
    (tendsto_map.comp tendsto_jumpTime)

/-- On the unit interval, the paths `1_{[0, 2⁻ⁿ)}` do not converge. -/
example (y : CadlagUnit ℝ) : ¬Tendsto (fun n ↦ restrictUnit 1 (initialStep n)) atTop (𝓝 y) := by
  simp only [initialStep]
  exact fun h ↦ one_ne_zero (α := ℝ)
    (tendsto_jumpTime.inseparable_of_tendsto_restrictUnit_finStepPath h).eq

/-- On the half-line, the paths `1_{[0, 2⁻ⁿ)}` do not converge. -/
theorem not_tendsto_initialStep (y : Cadlag ℝ) : ¬Tendsto initialStep atTop (𝓝 y) := fun h ↦
  one_ne_zero (α := ℝ) (tendsto_jumpTime.inseparable_of_tendsto_finStepPath h).eq

/-- On the half-line, the paths `1_{[0, 2⁻ⁿ)}` are not Cauchy for the distance of Ethier and
Kurtz. -/
example : ¬∀ ε : ℝ≥0∞, 0 < ε →
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, j1EDist (initialStep m) (initialStep n) < ε := fun h ↦ by
  obtain ⟨y, hy⟩ := exists_tendsto_j1EDist_of_cauchy h
  exact not_tendsto_initialStep y (tendsto_iff_j1EDist_tendsto_zero.2 hy)

end TauCeti.Examples.SkorokhodUnitComplete
