/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.ContinuousMap

/-!
# The symplectic form on continuous phase fields

The canonical form is integrated pointwise. With full support, the resulting flat map is
injective. Its range consists of covectors represented by continuous fields. A covector
given by a trace at a boundary point need not belong to that range.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap

namespace TauCeti

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

namespace CotangentField

/-- A continuous configuration and a continuous momentum, in a fixed spatial density. -/
abbrev Phase (X E : Type*) [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(X, E × StrongDual ℝ E)

end CotangentField

open CotangentField

/-- The weak symplectic form of a configuration field paired with a continuous momentum. -/
def fieldSymplecticForm : SymplecticForm (Phase X E) :=
  strongDualCotangentSymplecticForm.integral μ (strongDualCotangentSymplecticFormL E)
    strongDualCotangentSymplecticFormL_apply

@[simp] theorem fieldSymplecticForm_apply (v w : Phase X E) :
    fieldSymplecticForm μ v w = ∫ x, (w x).2 (v x).1 - (v x).2 (w x).1 ∂μ := by
  simp only [fieldSymplecticForm, SymplecticForm.integral_apply,
    strongDualCotangentSymplecticForm_apply]

end TauCeti
