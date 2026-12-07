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
(`Order.isPFilter_iff`). The converse direction is Mathlib's `Order.IsPFilter.of_def`. It also
characterizes the filter `Order.IsPFilter.toPFilter` built from such a set: its members are the
members of the set (`Order.IsPFilter.mem_toPFilter`). Finally, it records that in a Heyting
algebra a filter not containing `⊥` omits the complement of each of its members
(`Order.PFilter.compl_notMem`).
-/

public section

namespace Order

section Preorder

variable {P : Type*} [Preorder P] {F : Set P}

/-- The members of the filter built from a set satisfying `Order.IsPFilter` are the members of
that set. -/
@[simp]
theorem IsPFilter.mem_toPFilter (h : IsPFilter F) {x : P} : x ∈ h.toPFilter ↔ x ∈ F :=
  Iff.rfl

/-- The filter built from a set satisfying `Order.IsPFilter` has that set as its underlying set. -/
@[simp]
theorem IsPFilter.coe_toPFilter (h : IsPFilter F) : (h.toPFilter : Set P) = F :=
  rfl

/-- A set of a preorder is a filter exactly when it is nonempty, downward directed and an upper
set. -/
theorem isPFilter_iff : IsPFilter F ↔ F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ IsUpperSet F :=
  ⟨fun h ↦ ⟨h.Nonempty, h.Directed, fun _ _ hab ha ↦ h.IsLowerSet hab ha⟩,
    fun ⟨hne, hdir, hup⟩ ↦ .of_def hne hdir fun hab ha ↦ hup hab ha⟩

end Preorder

/-- In a Heyting algebra, a filter not containing `⊥` does not contain the complement of one of
its members. -/
theorem PFilter.compl_notMem {P : Type*} [HeytingAlgebra P] {F : PFilter P} (hF : ⊥ ∉ F) {x : P}
    (hx : x ∈ F) : xᶜ ∉ F :=
  fun hc ↦ hF (inf_compl_self x ▸ F.inf_mem hx hc)

end Order
