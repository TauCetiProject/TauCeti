/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.LevyProcesses.PathLaw

/-!
# Scaling a Lévy process

For Lévy processes, a scaling identity for a single marginal extends to the entire path
law. This allows one to establish self-similarity from the Laplace exponent at time one.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- Running a Lévy process in law at constant speed `c` preserves the Lévy property in law.
Speed zero gives a process almost surely constant at zero. -/
theorem comp_const_mul (hX : IsLevyProcessInLaw X P) (c : ℝ≥0) :
    IsLevyProcessInLaw (fun t ↦ X (c * t)) P where
  measurable t := hX.measurable _
  ae_eval_zero := by simpa using hX.ae_eval_zero
  hasIndepIncrements := hX.hasIndepIncrements.comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le)
  identDistrib_eval_add_sub s t := by
    rw [mul_add]
    exact hX.identDistrib_eval_add_sub _ _
  tendstoInMeasure t := (hX.tendstoInMeasure _).comp ((continuous_const_mul c).tendsto t)

/-- A scaling identity in law for `a X_c` and `X₁` extends to all times jointly. -/
theorem map_path_scale (hX : IsLevyProcessInLaw X P) {a : ℝ} {c : ℝ≥0}
    (h : P.map (fun ω ↦ a * X c ω) = P.map (X 1)) :
    P.map (fun ω t ↦ a * X (c * t) ω) = P.map (fun ω t ↦ X t ω) := by
  have hY : IsLevyProcessInLaw (fun t ω ↦ a * X (c * t) ω) P := by
    simpa using (hX.comp_const_mul c).affine 0 a
  exact hY.map_path_eq hX (by simpa using h)

end TauCeti.IsLevyProcessInLaw
