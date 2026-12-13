/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Consistency
public import TauCeti.Logic.Modal.Semantics

/-!
# The canonical model of a normal modal logic

The successors of a maximal consistent set are exactly the maximal consistent
extensions of the contents of its boxes. By Lindenbaum's lemma a formula belongs
to every such successor precisely when it follows from those contents. The rule rk
then puts its box in the original world. This gives the modal step of the truth lemma.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Lemma 4.7, Proposition 4.8,
  Definition 4.11 and Proposition 4.12.
-/

public section

universe u

namespace TauCeti.Modal

open Formula

variable {α : Type u}

/-- The worlds of the canonical model are the maximal consistent sets. -/
abbrev CanonicalWorld (Ax : Set (Formula α)) : Type u :=
  {Γ : Set (Formula α) // IsMaxConsistent Ax Γ}

/-- A canonical successor contains the contents of every box in the source world. -/
def canonicalRel (Ax : Set (Formula α)) (Γ Δ : CanonicalWorld Ax) : Prop :=
  ∀ φ, box φ ∈ Γ.val → φ ∈ Δ.val

/-- A variable holds at the canonical worlds containing it. -/
def canonicalVal (Ax : Set (Formula α)) (p : α) : Set (CanonicalWorld Ax) :=
  {Γ | var p ∈ Γ.val}

variable {Ax : Set (Formula α)} {Γ Δ : CanonicalWorld Ax} {φ : Formula α}

theorem canonicalRel_iff : canonicalRel Ax Γ Δ ↔ ∀ φ, box φ ∈ Γ.val → φ ∈ Δ.val := (Iff.rfl)

@[simp] theorem mem_canonicalVal {p : α} : Γ ∈ canonicalVal Ax p ↔ var p ∈ Γ.val := (Iff.rfl)

/-- A box belongs to a canonical world precisely when its content belongs to all successors. -/
theorem box_mem_iff_forall_canonicalRel :
    box φ ∈ Γ.val ↔ ∀ Δ, canonicalRel Ax Γ Δ → φ ∈ Δ.val := by
  refine ⟨fun h _ hR => canonicalRel_iff.mp hR φ h, fun h => ?_⟩
  apply Γ.property.derives_iff.mp
  apply Derives.box
  rw [derives_iff_forall_isMaxConsistent]
  exact fun Δ hsub hΔ => h ⟨Δ, hΔ⟩ (canonicalRel_iff.mpr fun _ hx => hsub hx)

/-- A diamond belongs to a canonical world precisely when some successor contains its content. -/
theorem dia_mem_iff_exists_canonicalRel :
    φ.dia ∈ Γ.val ↔ ∃ Δ, canonicalRel Ax Γ Δ ∧ φ ∈ Δ.val := by
  rw [dia_def, Γ.property.neg_mem_iff, box_mem_iff_forall_canonicalRel]
  rw [not_forall]
  exact exists_congr fun Δ => by rw [Classical.not_imp, Δ.property.neg_mem_iff, not_not]

/-- **Truth lemma**. Truth at a canonical world coincides with membership.
The higher priority lets this rule apply before `sat_box` and `sat_imp` expand satisfaction. -/
@[simp high] theorem sat_canonical_iff (Ax : Set (Formula α)) (Γ : CanonicalWorld Ax)
    (φ : Formula α) :
    Sat (canonicalRel Ax) (canonicalVal Ax) Γ φ ↔ φ ∈ Γ.val := by
  induction φ generalizing Γ with
  | var => simp
  | bot => simp [Γ.property.consistent.bot_notMem]
  | imp φ ψ ihφ ihψ => rw [sat_imp, ihφ, ihψ, Γ.property.imp_mem_iff, imp_iff_not_or]
  | box φ ih => simp only [sat_box, ih, box_mem_iff_forall_canonicalRel]

/-- The canonical model has no worlds exactly when the extra axioms prove falsity. -/
theorem isEmpty_canonicalWorld_iff : IsEmpty (CanonicalWorld Ax) ↔ Proves Ax bot := by
  constructor
  · intro h
    rw [← derives_empty_iff, derives_iff_forall_isMaxConsistent]
    exact fun Δ _ hΔ => (h.false ⟨Δ, hΔ⟩).elim
  · intro h
    exact ⟨fun Γ => Γ.property.consistent.bot_notMem
      (Γ.property.derives_iff.mp h.derives)⟩

end TauCeti.Modal
