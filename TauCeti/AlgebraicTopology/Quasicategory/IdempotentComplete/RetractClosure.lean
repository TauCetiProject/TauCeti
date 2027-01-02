/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.FullSubcategory

/-!
# The retract closure of a full subquasicategory

The smallest replete, retract-closed full subcategory on a vertex family is
computed in the homotopy category. In an idempotent complete ambient category
it is idempotent complete. Every functor carries it into the retract closure
of the image.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

open HomotopyCategory

variable {X Y : SSet.{u}} {P Q : X _⦋0⦌ → Prop} {R : Y _⦋0⦌ → Prop}

/-- The retract closure of a family of vertices, computed in the homotopy category. -/
def retractClosure (P : X _⦋0⦌ → Prop) (x : X _⦋0⦌) : Prop :=
  ∃ y, P y ∧ Nonempty (Retract (mk x) (mk y))

theorem retractClosure_iff (P : X _⦋0⦌ → Prop) (x : X _⦋0⦌) :
    retractClosure P x ↔ ∃ y, P y ∧ Nonempty (Retract (mk x) (mk y)) := Iff.rfl

theorem le_retractClosure (P : X _⦋0⦌ → Prop) : P ≤ retractClosure P :=
  fun x hx ↦ ⟨x, hx, ⟨Retract.refl _⟩⟩

theorem retractClosure.of_retract {x y : X _⦋0⦌}
    (hx : retractClosure P x) (r : Retract (mk y) (mk x)) : retractClosure P y := by
  obtain ⟨z, hz, ⟨s⟩⟩ := hx
  exact ⟨z, hz, ⟨r.trans s⟩⟩

/-- Minimality of the retract closure. -/
theorem retractClosure_le_iff
    (hQ : ∀ {x y : X _⦋0⦌}, Q x → Retract (mk y) (mk x) → Q y) :
    retractClosure P ≤ Q ↔ P ≤ Q := by
  refine ⟨fun h ↦ (le_retractClosure P).trans h, ?_⟩
  rintro h x ⟨y, hy, ⟨r⟩⟩
  exact hQ (h _ hy) r

theorem retractClosure_mono (h : P ≤ Q) : retractClosure P ≤ retractClosure Q :=
  (retractClosure_le_iff fun hx r ↦ hx.of_retract r).2 (h.trans (le_retractClosure Q))

@[simp]
theorem retractClosure_retractClosure (P : X _⦋0⦌ → Prop) :
    retractClosure (retractClosure P) = retractClosure P :=
  le_antisymm ((retractClosure_le_iff fun hx r ↦ hx.of_retract r).2 le_rfl)
    (le_retractClosure _)

/-- Every functor transports retracts of objects satisfying the predicate. -/
theorem retractClosure_map (f : X ⟶ Y) (h : ∀ x, P x → R (f.app _ x)) :
    ∀ x, retractClosure P x → retractClosure R (f.app _ x) := by
  rintro x ⟨y, hy, ⟨r⟩⟩
  exact ⟨_, h _ hy, ⟨r.map (mapHomotopyCategory f)⟩⟩

/-- The retract closure in an idempotent complete ambient category is idempotent complete. -/
instance isIdempotentComplete_retractClosure [X.IsIdempotentComplete]
    (P : X _⦋0⦌ → Prop) :
    (X.fullEnhancedSubcategory (retractClosure P) : SSet).IsIdempotentComplete :=
  isIdempotentComplete_fullEnhancedSubcategory fun hx r ↦ hx.of_retract r

/-- Every retract of a vertex in an idempotent complete full subcategory is represented
by a vertex of that full subcategory. -/
theorem retractClosure_iff_exists_iso [X.Quasicategory]
    [IsIdempotentComplete (X.fullEnhancedSubcategory P : SSet)] (x : X _⦋0⦌) :
    retractClosure P x ↔ ∃ y, P y ∧ Nonempty (mk x ≅ mk y) := by
  constructor
  · rintro ⟨y, hy, ⟨r⟩⟩
    exact IsIdempotentComplete.exists_iso_of_retract hy r
  · rintro ⟨y, hy, ⟨e⟩⟩
    exact ⟨y, hy, ⟨Retract.ofIso e⟩⟩

end SSet
