/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Examples for uniqueness of the continuity equation

A solution that starts at a Dirac mass moves it along the flow. Without the Lipschitz hypothesis
uniqueness fails: for `v t x = 2 √|x|` on `ℝ`, both the Dirac mass at `0` and the Dirac mass at
`t ^ 2` solve the continuity equation on `(0, 1)`, and they agree at time `0`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti.Examples.ContinuityEquation

/-- A solution that starts at a Dirac mass is the Dirac mass on the trajectory. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {v φ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    {ν : ℝ → FiniteMeasure E} (hφ : IsFlowOn v φ a b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {x : E} (h₀ : (ν a : Measure E) = .dirac x) {t : ℝ} (ht : t ∈ Icc a b) :
    (ν t : Measure E) = .dirac (φ t x) := by
  rw [hφ.eq_map_of_isContinuityEquation h hν hcont hLip ht, h₀,
    Measure.map_dirac' (hφ.lipschitzWith hLip ht).continuous.measurable]

/-- The field `2 √|x|`, which is not Lipschitz at `0`. -/
noncomputable abbrev sqrtField (_ : ℝ) (x : ℝ) : ℝ := 2 * √|x|

/-- The field `sqrtField` is measurable in time and space. -/
theorem measurable_sqrtField : Measurable (Function.uncurry sqrtField) := by
  have : Continuous (Function.uncurry sqrtField) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp continuous_snd))
  exact this.measurable

/-- The Dirac mass at `0` does not move. -/
example : IsContinuityEquation (fun _ ↦ Measure.dirac (0 : ℝ)) sqrtField 0 1 :=
  isContinuityEquation_dirac (γ := fun _ ↦ 0) measurable_const
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval measurable_sqrtField
    (.of_forall fun t _ ↦ by simpa [sqrtField] using hasDerivAt_const t (0 : ℝ))

/-- The Dirac mass at `t ^ 2` is another solution with the same value at time `0`. -/
example : IsContinuityEquation (fun t : ℝ ↦ Measure.dirac (t ^ 2)) sqrtField 0 1 :=
  isContinuityEquation_dirac (γ := fun t ↦ t ^ 2) (measurable_id.pow_const 2)
    (contDiff_id.pow 2).contDiffOn.absolutelyContinuousOnInterval measurable_sqrtField
    (.of_forall fun t ht ↦ by
      simpa [sqrtField, Real.sqrt_sq ht.1.le] using hasDerivAt_pow 2 t)

end TauCeti.Examples.ContinuityEquation
