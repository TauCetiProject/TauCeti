/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Analysis.Normed.Module.Ball.Opens

/-!
# Measures restricted to the open unit ball

A measure that is finite on compact sets restricts to a finite measure on the open unit ball of a
proper normed group, and a measure that is positive on open sets restricts to a nonzero measure
there. Both are instances, so Sobolev and `Lᵖ` arguments on `unitBallOpens F` (for example the
complex unit disc `unitBallOpens ℂ`) find them automatically.
-/

public section

open MeasureTheory Metric

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] (μ : Measure F)

/-- A measure finite on compact sets is finite on the open unit ball of a proper space. -/
instance isFiniteMeasure_restrict_unitBallOpens [ProperSpace F] [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasure (μ.restrict (unitBallOpens F : Set F)) := by
  rw [coe_unitBallOpens]
  exact isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- A measure positive on open sets is nonzero on the open unit ball. -/
instance neZero_restrict_unitBallOpens [μ.IsOpenPosMeasure] :
    NeZero (μ.restrict (unitBallOpens F : Set F)) :=
  ⟨fun h ↦ ((unitBallOpens F).isOpen.measure_pos μ ⟨0, zero_mem_unitBallOpens F⟩).ne'
    (Measure.restrict_eq_zero.1 h)⟩

end TauCeti
