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
members of the set (`Order.IsPFilter.mem_toPFilter`). It shows that a filter containing, for
every `q`, an element below `q` or with no common lower bound with `q` also contains, for all `p`
and `q`, an element below both or with no common lower bound with one of them
(`Order.PFilter.exists_mem_le_and_le_or_not_compatible`). Finally, it records that in a Heyting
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

/-- If a filter `G` contains, for every `q`, an element below `q` or with no common lower bound
with `q`, then for all `p` and `q` it contains an element below both `p` and `q` or with no common
lower bound with one of them. In forcing: a filter meeting the single tests meets every pair
test. -/
theorem PFilter.exists_mem_le_and_le_or_not_compatible {G : PFilter P}
    (hG : ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q) (p q : P) :
    ∃ r ∈ G, (r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q := by
  obtain ⟨a, ha, hap | hap⟩ := hG p
  · obtain ⟨b, hb, hbq | hbq⟩ := hG q
    · obtain ⟨r, hr, hrp, hrq⟩ := G.directed p (G.mem_of_le hap ha) q (G.mem_of_le hbq hb)
      exact ⟨r, hr, .inl ⟨hrp, hrq⟩⟩
    · exact ⟨b, hb, .inr (.inr hbq)⟩
  · exact ⟨a, ha, .inr (.inl hap)⟩

end Preorder

/-- In a Heyting algebra, a filter not containing `⊥` does not contain the complement of one of
its members. -/
theorem PFilter.compl_notMem {P : Type*} [HeytingAlgebra P] {F : PFilter P} (hF : ⊥ ∉ F) {x : P}
    (hx : x ∈ F) : xᶜ ∉ F :=
  fun hc ↦ hF (inf_compl_self x ▸ F.inf_mem hx hc)

end Order
