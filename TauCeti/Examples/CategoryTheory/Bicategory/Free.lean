/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Free
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.Combinatorics.Quiver.SingleObj

/-!
# Isomorphic but unequal composites in a free bicategory

The free bicategory on one object and one generating loop has distinct left-associated
and right-associated triple composites of that loop. Its associator still gives an
isomorphism between them. Consequently its given 1-cell composition cannot be the
composition of an ordinary category, and the bicategory is not strict.

This distinguishes the strictness assumption needed to extract an ordinary double category
from represented generators from the coherence isomorphisms present in every bicategory.
The example uses Yuma Mizuno's `CategoryTheory.FreeBicategory`: only 2-cells are quotiented
by the bicategory relations, while 1-cells remain inductive formal expressions.
-/

public section

namespace TauCeti.Examples.FreeLoopBicategory

open CategoryTheory
open scoped Bicategory

/-- The object of the free bicategory, with its type synonym retained for instance search. -/
def point : FreeBicategory (Quiver.SingleObj Unit) := Quiver.SingleObj.star Unit

/-- The generating loop, regarded as a 1-cell of the free bicategory. -/
def loop : point ⟶ point :=
  FreeBicategory.Hom.of (B := Quiver.SingleObj Unit) ()

/-- Reassociation changes the inductive expression for the triple composite. -/
theorem comp_comp_ne_comp_comp : (loop ≫ loop) ≫ loop ≠ loop ≫ (loop ≫ loop) := by
  intro h
  -- Unfold the free composition to distinguish its formal constructors.
  simp only [loop, ← FreeBicategory.comp_def] at h
  cases h

/-- The two unequal composites are nevertheless isomorphic in the hom-category. -/
theorem nonempty_iso : Nonempty (((loop ≫ loop) ≫ loop) ≅ (loop ≫ (loop ≫ loop))) :=
  ⟨α_ loop loop loop⟩

/-- No ordinary category structure extends the given 1-cell identities and composition.
This rules out retaining those operations even if all 2-cell coherence data is discarded. -/
theorem not_exists_category :
    ¬ ∃ C : Category (FreeBicategory (Quiver.SingleObj Unit)),
      C.toCategoryStruct = FreeBicategory.categoryStruct := by
  rintro ⟨C, hC⟩
  have h := @Category.assoc (FreeBicategory (Quiver.SingleObj Unit)) C
    point point point point
  rw [hC] at h
  exact comp_comp_ne_comp_comp (h loop loop loop)

/-- The free bicategory on the loop is not a strict bicategory. -/
theorem not_strict : ¬ Bicategory.Strict (FreeBicategory (Quiver.SingleObj Unit)) := by
  intro h
  exact comp_comp_ne_comp_comp (h.assoc loop loop loop)

end TauCeti.Examples.FreeLoopBicategory
