/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.FiniteSum
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Pointwise continuity of the `Lᵖ` seminorm on finite spaces

For finite measures on finite discrete spaces, bounds on `Lᵖ` seminorms pass to pointwise limits.
This includes the terminal values of martingales on finite probability spaces.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

/-- On a finite discrete measure space of finite mass, the `Lᵖ` seminorm is continuous
in the pointwise topology for every extended exponent, including infinity. -/
theorem continuous_eLpNorm_of_finite {F : Type*} [SeminormedAddGroup F] [Finite Ω]
    [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] :
    Continuous fun f : Ω → F ↦ eLpNorm f p μ := by
  classical
  let := Fintype.ofFinite Ω
  let δ (i j : Ω) : ℝ := if i = j then 1 else 0
  have hδ (i : Ω) : MemLp (δ i) p μ := .of_discrete
  have h := (continuous_eLpNorm_sum_smul (E := ℝ) hδ).comp
    (show Continuous fun f : Ω → F ↦ fun i ↦ ‖f i‖ from by fun_prop)
  simpa only [Function.comp_def, δ, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq',
    eLpNorm_norm_of_seminormedAddGroup _ .of_discrete] using h

end TauCeti
