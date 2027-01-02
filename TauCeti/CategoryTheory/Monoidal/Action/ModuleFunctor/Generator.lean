/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor
public import TauCeti.CategoryTheory.NatTrans.Generator

/-!
# Evaluation of equivariant transformations at a generator

Finite copowers detect natural transformations out of a functor that preserves finite
coproducts and takes the chosen covers to epimorphisms, by
`TauCeti.natTrans_app_injective_of_finite_copower_cover`. A module functor is additive, so it
preserves finite coproducts automatically, and the detection statement passes to equivariant
transformations of module functors.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Definitions 1.8.5, 1.8.6 and 7.12.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.ModuleFunctor

open MonoidalCategory

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  [HasFiniteCoproducts M] {F G : ModuleFunctor R C M N}

/-- Equivariant transformations agree if their components agree at a generator whose
finite copower covers are sent to epimorphisms by the source functor. -/
theorem hom_ext_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X),
      Epi (F.toFunctor.map p))
    {α β : F ⟶ G} (h : α.val.app P = β.val.app P) : α = β :=
  hom_ext (natTrans_app_injective_of_finite_copower_cover P covers h)

end TauCeti.ModuleFunctor
