/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Testing preservation of filtered colimits on directed orders

Every small filtered category admits a final functor from a nonempty directed partial order
(Deligne, SGA 4, Exposé I, 8.1.6). Consequently, preservation of filtered colimits can be
checked on diagrams indexed by directed orders.
-/

public section

universe w

namespace CategoryTheory.Functor

open Limits

/-- A functor preserves small filtered colimits exactly when it preserves colimits indexed
by nonempty directed preorders in the same universe. -/
theorem preservesFilteredColimitsOfSize_iff_preservesColimitsOfShape_directed
    {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    PreservesFilteredColimitsOfSize.{w, w} F ↔ ∀ (J : Type w) [Preorder J]
      [IsDirectedOrder J] [Nonempty J], PreservesColimitsOfShape J F := by
  refine ⟨fun _ _ _ _ _ ↦ inferInstance, fun h ↦ ⟨fun J _ _ ↦ ?_⟩⟩
  obtain ⟨I, _, _, _, e, _⟩ := IsFiltered.exists_directed J
  have := h I
  exact Final.preservesColimitsOfShape_of_final e F

end CategoryTheory.Functor
