/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.Ramification

/-!
# Local degrees in extensions unramified at infinite places

For an extension unramified at every infinite place, the degree of the extension of
completions at places lying over one another is one.
-/

public section

namespace NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An extension unramified at infinite places has local degree one at every infinite place. -/
@[simp]
theorem finrank_completion_eq_one [IsUnramifiedAtInfinitePlaces K L]
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    [Algebra v.Completion w.Completion] [IsScalarTower K v.Completion w.Completion]
    [ContinuousSMul v.Completion w.Completion] :
    Module.finrank v.Completion w.Completion = 1 :=
  (w.isUnramified K).finrank_eq_one v

end NumberField.InfinitePlace
