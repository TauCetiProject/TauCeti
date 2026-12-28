/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Common refinements of families of epimorphisms

In an abelian category, statements about elements hold *up to refinements*: an element is a
morphism `A ⟶ X`, and one may replace `A` by the source of an epimorphism `A' ⟶ A`
(`CategoryTheory.surjective_up_to_refinements_of_epi`). When products indexed by `J` are exact, a
product of epimorphisms indexed by `J` is an epimorphism
(`CategoryTheory.Limits.epi_piMap_of_hasExactLimitsOfShape`), and it follows that an element can be
lifted along a family of epimorphisms indexed by `J` over a common refinement
(`CategoryTheory.Limits.exists_common_refinement`). One can therefore choose a whole family of
elements at once.
-/

public section

namespace CategoryTheory.Limits

variable {C J : Type*} [Category* C] [HasProductsOfShape J C]

/-- If the product functor preserves epimorphisms, the product map of a family of
epimorphisms is an epimorphism. -/
instance epi_piMap_of_hasExactLimitsOfShape
    [(lim (J := Discrete J) (C := C)).PreservesEpimorphisms]
    {X Y : J → C} (f : ∀ j, X j ⟶ Y j)
    [∀ j, Epi (f j)] : Epi (Limits.Pi.map f) := by
  have (j : Discrete J) : Epi ((Discrete.natTrans fun j ↦ f j.as :
      Discrete.functor X ⟶ Discrete.functor Y).app j) := inferInstanceAs (Epi (f j.as))
  have := NatTrans.epi_of_epi_app (Discrete.natTrans fun j ↦ f j.as :
    Discrete.functor X ⟶ Discrete.functor Y)
  -- `Limits.Pi.map f` is by definition `limMap` of this transformation, that is, its image
  -- under the functor `lim`.
  exact (lim.map_epi (Discrete.natTrans fun j ↦ f j.as :
    Discrete.functor X ⟶ Discrete.functor Y) :)

variable [Abelian C] [HasExactLimitsOfShape (Discrete J) C]

/-- When products indexed by `J` are exact, a map `a : A ⟶ Y` lifts along all members of
a family of epimorphisms `π j : B j ⟶ Y` indexed by `J` over a common refinement: there are an
epimorphism `ρ : A' ⟶ A` and maps `p j : A' ⟶ B j` with `p j ≫ π j = ρ ≫ a`. For `a = 𝟙 Y`, this is
an epimorphism onto `Y` factoring through every `π j`. -/
theorem exists_common_refinement {Y : C} {B : J → C} (π : ∀ j, B j ⟶ Y) [∀ j, Epi (π j)]
    {A : C} (a : A ⟶ Y) :
    ∃ (A' : C) (ρ : A' ⟶ A) (_ : Epi ρ) (p : ∀ j, A' ⟶ B j), ∀ j, p j ≫ π j = ρ ≫ a := by
  obtain ⟨A', ρ, hρ, p, hp⟩ :=
    surjective_up_to_refinements_of_epi (Limits.Pi.map π) (Pi.lift fun _ ↦ a)
  exact ⟨A', ρ, hρ, fun j ↦ p ≫ Pi.π B j, fun j ↦ by simpa using (hp =≫ Pi.π _ j).symm⟩

end CategoryTheory.Limits
