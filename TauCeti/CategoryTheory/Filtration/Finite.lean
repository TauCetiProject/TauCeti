/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Decreasing
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Extensions

/-!
# Object properties detected by a finite filtration

The short exact sequences of a finite decreasing filtration propagate a property closed
under extensions from the graded pieces to the filtered object. In particular, vanishing of
all graded pieces implies vanishing of the object.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C] [Abelian C] {F : FilteredObject C ℤᵒᵖ}

/-- If all the associated graded pieces of a finite filtration have an extension-closed
property, then the filtered object has that property. -/
theorem IsFinite.prop_of_gr (hF : F.IsFinite) (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderExtensions]
    (h : ∀ p, P ((gr p).obj F)) : P F.X := by
  obtain ⟨a, b, ha, hb⟩ := F.isFinite_iff.1 hF
  have hstep (p : ℤ) (hp : p ≤ max a b) : P (F.filtration.obj (op p)) := by
    induction p, hp using Int.leInductionDown with
    | base =>
      have hzero := (F.step_eq_bot_iff _).1 (F.step_eq_bot_of_le (le_max_right a b) hb)
      exact P.prop_of_iso ((IsZero.of_epi (cokernel.π _) hzero).iso hzero) (h (max a b))
    | pred p _ ih =>
      exact P.prop_X₂_of_shortExact (F.shortExact_grShortComplex (p - 1))
        (by simpa only [grShortComplex_obj_X₁, sub_add_cancel] using ih) (h (p - 1))
  have := (F.step_eq_top_iff _).1 ha
  exact P.prop_of_iso (asIso (F.stepι (op a))) (hstep a (le_max_left _ _))

/-- A finite filtration with zero associated graded has zero underlying object. -/
theorem IsFinite.isZero_of_isZero_gr (hF : F.IsFinite)
    (h : ∀ p, IsZero ((gr p).obj F)) : IsZero F.X := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := C)) := ⟨fun e hZ ↦ hZ.of_iso e.symm⟩
  exact hF.prop_of_gr (IsZero (C := C)) h

end CategoryTheory.FilteredObject
