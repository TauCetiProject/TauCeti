/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# `Lᵖ` spaces of functions with values in a trivial group

If the codomain `E` is trivial, then so is `Lp E p μ`, for every measure and every exponent. This
settles the zero-dimensional case of statements about vector fields in `Lᵖ`. A trivial domain is
not enough: over a point with a Dirac measure, `Lp E p μ` is a copy of `E`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- If the codomain `E` is trivial, then `Lp E p μ` is trivial. -/
instance instSubsingleton {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup E] [Subsingleton E] : Subsingleton (Lp E p μ) where
  allEq _ _ := Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _)

end MeasureTheory.Lp
