/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.Subobject.Length
import TauCeti.CategoryTheory.Abelian.Length

/-!
# Length of objects with a finite flag

In an abelian category, an object with a finite flag has finite length if every allowed factor has
finite length. In particular this holds if every allowed factor is simple.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C} {M : C}

/-- An object with a finite flag has finite length if every allowed factor has finite length. -/
theorem hasFiniteFlag.length_ne_top (hM : (abelian C).hasFiniteFlag P M)
    (h : ∀ ⦃X⦄, P X → length X ≠ ⊤) : length M ≠ ⊤ := by
  refine hM.induction_on (motive := fun Z => length Z ≠ ⊤)
    (fun hZ => by simp [length_eq_zero_iff.mpr hZ]) fun hS ih h₃ => ?_
  rw [length_eq_add_of_shortExact ((abelian_conflation _).mp hS)]
  exact WithTop.add_ne_top.mpr ⟨ih, h h₃⟩

/-- An object with a finite flag has finite length if every allowed factor is simple. -/
theorem hasFiniteFlag.length_ne_top_of_simple (hM : (abelian C).hasFiniteFlag P M)
    (h : ∀ ⦃X⦄, P X → Simple X) : length M ≠ ⊤ :=
  hM.length_ne_top fun X hX => by
    rw [length_eq_one_iff.mpr (h hX)]
    exact ENat.one_ne_top

end TauCeti.ExactStructure
