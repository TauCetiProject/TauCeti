/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.WellFounded

/-!
# Countably complete filters

A relation between functions that holds pointwise on a set of a filter need not be well-founded,
even if the pointwise relation is. It is when the filter is proper and closed under countable
intersections: the countably many steps of a descending sequence of functions then all occur at
one point. For an ultrafilter this is the well-foundedness of the ultrapower of a well-founded
relation.

Countable completeness passes to the image of an ultrafilter under a map, and principal
ultrafilters are countably complete.
-/

public section

open Filter

/-- If `r` is well-founded and `l` is a proper filter closed under countable intersections, then
the relation "`r (f i) (g i)` for `l`-almost all `i`" between functions is well-founded. -/
theorem WellFounded.eventually {ι β : Type*} {r : β → β → Prop} (hr : WellFounded r)
    (l : Filter ι) [l.NeBot] [CountableInterFilter l] :
    WellFounded fun f g : ι → β ↦ ∀ᶠ i in l, r (f i) (g i) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := (eventually_countable_forall.mpr hf).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp hr).elim ⟨fun n ↦ f n i, hi⟩

namespace Ultrafilter

variable {ι β : Type*}

/-- The image of a countably complete ultrafilter under a map is countably complete. -/
instance countableInterFilter_map (U : Ultrafilter ι) [CountableInterFilter (U : Filter ι)]
    (f : ι → β) : CountableInterFilter (U.map f : Filter β) := by
  rw [coe_map]
  infer_instance

/-- A principal ultrafilter is countably complete. -/
instance countableInterFilter_pure (a : ι) :
    CountableInterFilter ((pure a : Ultrafilter ι) : Filter ι) := by
  rw [coe_pure, ← principal_singleton]
  infer_instance

end Ultrafilter
