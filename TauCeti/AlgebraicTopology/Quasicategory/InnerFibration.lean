/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Base change of inner fibrations

The pullback of an inner fibration along any map of simplicial sets is an inner fibration.
`SSet.InnerFibration.of_isPullback` supplies this structure from a pullback square.
-/

public section

universe u

open CategoryTheory Limits

namespace SSet

/-- Inner fibrations are stable under base change. -/
lemma InnerFibration.of_isPullback {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {b : S' ⟶ S} (sq : IsPullback t p' p b) [InnerFibration p] :
    InnerFibration p' :=
  ⟨innerFibrations.of_isPullback sq (mem_innerFibrations p)⟩

end SSet
