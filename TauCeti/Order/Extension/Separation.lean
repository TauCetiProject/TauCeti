/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Extension.Linear

/-!
# Separating a pair by a linear extension

A partial order is the intersection of its linear extensions. To separate a pair we
specialize the relation enlargement in Mathlib's `extend_partialOrder` proof.
-/

public noncomputable section

namespace TauCeti

variable {I : Type*}

/-- If i is not below j, some linear extension puts j strictly below i. -/
theorem exists_linearOrder_not_le (p : PartialOrder I) {i j : I} (h : ¬ p.le i j) :
    ∃ t : LinearOrder I, p.le ≤ t.le ∧ ¬ t.le i j := by
  -- Add all comparisons from the lower set of j to the upper set of i.
  let r (a b : I) := p.le a b ∨ p.le a j ∧ p.le i b
  let q : PartialOrder I :=
    { le := r
      lt := fun a b ↦ r a b ∧ ¬ r b a
      le_refl := fun a ↦ .inl (p.le_refl a)
      le_trans := by
        rintro a b c (hab | ⟨haj, hib⟩) (hbc | ⟨hbj, hic⟩)
        · exact .inl (p.le_trans _ _ _ hab hbc)
        · exact .inr ⟨p.le_trans _ _ _ hab hbj, hic⟩
        · exact .inr ⟨haj, p.le_trans _ _ _ hib hbc⟩
        · exact .inr ⟨haj, hic⟩
      le_antisymm := by
        rintro a b (hab | ⟨haj, hib⟩) (hba | ⟨hbj, hia⟩)
        · exact p.le_antisymm _ _ hab hba
        · exact (h (p.le_trans _ _ _ hia (p.le_trans _ _ _ hab hbj))).elim
        · exact (h (p.le_trans _ _ _ hib (p.le_trans _ _ _ hba haj))).elim
        · exact (h (p.le_trans _ _ _ hib hbj)).elim }
  let := q
  let t : LinearOrder I := inferInstanceAs (LinearOrder (LinearExtension I))
  have he : q.le ≤ t.le := fun _ _ hab ↦ toLinearExtension.monotone hab
  refine ⟨t, fun a b hab ↦ he a b (.inl hab), fun hij ↦ h ?_⟩
  have hji := he j i (.inr ⟨p.le_refl _, p.le_refl _⟩)
  exact (t.le_antisymm _ _ hij hji) ▸ p.le_refl _

/-- A comparison holds precisely when it holds in every linear extension. -/
theorem le_iff_forall_linearExtension (p : PartialOrder I) (i j : I) :
    p.le i j ↔ ∀ t : LinearOrder I, p.le ≤ t.le → t.le i j := by
  refine ⟨fun h _ he ↦ he i j h, fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨t, he, ht⟩ := exists_linearOrder_not_le p hn
  exact ht (h t he)

end TauCeti
