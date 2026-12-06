/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# The measurable structure of Hamming space

Mathlib's Hamming space `Hamming β` carries the discrete topology, induced by the Hamming
distance. This file gives it the matching discrete σ-algebra, in which every set is measurable.
With it, Hamming space is a Borel space (`DiscreteMeasurableSpace.toBorelSpace`), and a standard
Borel space when it is countable, so measures on words can be compared with the Wasserstein
distances of the Hamming metric. This is the setting of path coupling for chains that change
one coordinate of a word at a time, such as Glauber dynamics.
-/

public section

namespace Hamming

variable {ι : Type*} {β : ι → Type*}

/-- Hamming space carries the discrete σ-algebra, the Borel σ-algebra of its discrete
topology. -/
instance instMeasurableSpace : MeasurableSpace (Hamming β) := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (Hamming β) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

end Hamming
