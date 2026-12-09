/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The set where two measurable functions differ

Mathlib's `measurableSet_eq_fun` says that two measurable functions into a space with measurable
equality agree on a measurable set. This file records the complementary statement for the set
where they differ, which is the form in which error and disagreement sets of classifiers occur.

## Main results

* `TauCeti.measurableSet_ne_fun`: `{x | f x ≠ g x}` is measurable for measurable `f` and `g`.
-/

public section

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableEq β]

/-- Two measurable functions into a space with measurable equality differ on a measurable set. -/
theorem measurableSet_ne_fun {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ≠ g x} :=
  (measurableSet_eq_fun hf hg).compl

end TauCeti
