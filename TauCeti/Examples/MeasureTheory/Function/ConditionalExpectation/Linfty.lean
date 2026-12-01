/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty
import Mathlib.MeasureTheory.Measure.Count

/-!
# The conditional expectation on `L∞` of a non-integrable bounded function

For counting measure on `ℕ` and the full σ-algebra, the conditional expectation on `L∞` of the
constant `1` is `1`, while Mathlib's conditional expectation `μ[1 | m]`, defined only for
integrable functions, is `0`. This is the first Check of SchattenClassesAndSchurMultipliers §2.5:
for the symbol `1` on `ℕ × ℕ` it is the difference between the identity multiplier and the zero
multiplier.
-/

public section

open MeasureTheory

namespace TauCeti.Examples

/-- Counting measure on `ℕ` is σ-finite on the full σ-algebra. -/
instance instSigmaFiniteTrimCountNat : SigmaFinite ((Measure.count : Measure ℕ).trim le_rfl) := by
  rw [trim_eq_self]
  infer_instance

/-- On `ℕ` with counting measure, the conditional expectation on `L∞` with respect to the full
σ-algebra fixes the constant `1`, while `Measure.count[1 | m] = 0` for the full σ-algebra `m`,
because `1` is not integrable. -/
theorem condExpLinftyCLM_count_one :
    (condExpLinftyCLM ℝ ℝ le_rfl Measure.count ((memLp_top_const (1 : ℝ)).toLp _) : ℕ → ℝ)
        =ᵐ[Measure.count] 1 ∧
      Measure.count[(fun _ ↦ (1 : ℝ)) | (inferInstance : MeasurableSpace ℕ)] = 0 := by
  refine ⟨?_, condExp_of_not_integrable ?_⟩
  · rw [condExpLinftyCLM_of_aestronglyMeasurable ℝ (Lp.aestronglyMeasurable _)]
    exact (memLp_top_const (1 : ℝ)).coeFn_toLp
  · rw [integrable_const_iff]
    simp [isFiniteMeasure_iff, Measure.count_apply_infinite Set.infinite_univ]

end TauCeti.Examples
