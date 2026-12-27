/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Modules as algebras over the action endofunctor

For a monoid object `A`, an `A`-module determines an algebra over the endofunctor
given by the action of `A`. Forgetting the unit and multiplication laws gives a fully
faithful functor, since both categories use the same equivariance condition on morphisms.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace CategoryTheory.Mod

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalLeftAction C D] (A : C) [MonObj A]

-- The carrier must reduce when typing structure maps and morphisms in the ambient category.
/-- Forget the unit and multiplication laws, keeping the action and carrier maps. -/
@[expose] def toEndofunctorAlgebra : Mod D A ⥤ Endofunctor.Algebra (actionLeft D A) where
  obj M := ⟨M.X, γ[A, M.X]⟩
  map f := ⟨f.hom, IsModHom.smul_hom.symm⟩

/-- The algebra has the same carrier as the module. -/
@[simp] theorem toEndofunctorAlgebra_obj_a (M : Mod D A) :
    ((toEndofunctorAlgebra A).obj M).a = M.X := (rfl)

/-- The algebra structure map is the module action. -/
@[simp] theorem toEndofunctorAlgebra_obj_str (M : Mod D A) :
    ((toEndofunctorAlgebra A).obj M).str = γ[A, M.X] := (rfl)

/-- The algebra map has the same carrier map as the module map. -/
@[simp] theorem toEndofunctorAlgebra_map_f {M N : Mod D A} (f : M ⟶ N) :
    ((toEndofunctorAlgebra A).map f).f = f.hom := (rfl)

/-- Forgetting the resulting algebra recovers the module forgetful functor. -/
theorem toEndofunctorAlgebra_comp_forget :
    toEndofunctorAlgebra (D := D) A ⋙ Endofunctor.Algebra.forget (actionLeft D A) =
      Mod.forget A := (rfl)

/-- Module maps are exactly the maps commuting with the underlying action. -/
def toEndofunctorAlgebraFullyFaithful :
    (toEndofunctorAlgebra (D := D) A).FullyFaithful where
  preimage f := Mod.Hom.mk' f.f f.h.symm
  map_preimage _f := Endofunctor.Algebra.Hom.ext rfl
  preimage_map _f := Mod.hom_ext _ _ rfl

/-- The preimage of an algebra map keeps its carrier map. -/
@[simp] theorem toEndofunctorAlgebraFullyFaithful_preimage_hom {M N : Mod D A}
    (f : (toEndofunctorAlgebra A).obj M ⟶ (toEndofunctorAlgebra A).obj N) :
    ((toEndofunctorAlgebraFullyFaithful A).preimage f).hom = f.f := (rfl)

/-- The inclusion into algebras over the action endofunctor is full. -/
instance toEndofunctorAlgebra_full : (toEndofunctorAlgebra (D := D) A).Full :=
  (toEndofunctorAlgebraFullyFaithful A).full

/-- The inclusion into algebras over the action endofunctor is faithful. -/
instance toEndofunctorAlgebra_faithful : (toEndofunctorAlgebra (D := D) A).Faithful :=
  (toEndofunctorAlgebraFullyFaithful A).faithful

end CategoryTheory.Mod
