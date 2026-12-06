/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PFilter

/-!
# The filter predicate on a preorder

Mathlib's `Order.IsPFilter F` says that a set `F` of a preorder is a filter by asking that its
image in the order dual be an ideal. This file unfolds that predicate into the three properties
of a filter in the original order: it is nonempty, downward directed and upward closed
(`Order.isPFilter_iff`). The converse direction is Mathlib's `Order.IsPFilter.of_def`.
-/

public section

namespace Order

variable {P : Type*} [Preorder P] {F : Set P}

/-- A set of a preorder is a filter exactly when it is nonempty, downward directed and an upper
set. -/
theorem isPFilter_iff : IsPFilter F ↔ F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ IsUpperSet F :=
  ⟨fun h ↦ ⟨h.Nonempty, h.Directed, fun _ _ hab ha ↦ h.IsLowerSet hab ha⟩,
    fun ⟨hne, hdir, hup⟩ ↦ .of_def hne hdir fun hab ha ↦ hup hab ha⟩

end Order
