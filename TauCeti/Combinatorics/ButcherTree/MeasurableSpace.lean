/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Finite
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# The discrete measurable structure on rooted trees

Random finite rooted trees are probability measures on `TauCeti.ButcherTree`. This file equips
the type of rooted trees with the discrete σ-algebra, in which every set is measurable. Since there
are countably many rooted trees (`TauCeti.ButcherTree.instCountable`, from finiteness at each
order), a measure on rooted trees is determined by its values at single trees, and every map out of
the type of rooted trees is measurable (`Measurable.of_discrete`).
-/

public section

namespace TauCeti.ButcherTree

/-- The discrete measurable structure on rooted trees: every set of trees is measurable. -/
instance instMeasurableSpace : MeasurableSpace ButcherTree := ⊤

instance : DiscreteMeasurableSpace ButcherTree := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

end TauCeti.ButcherTree
