/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import TauCeti.CategoryTheory.Monad.LiftedComparison
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Monad

/-!
# Comparing a reconstruction piece with modules

Let `U : D ⥤ Mod C A` lift a right adjoint to modules over a monoid object `A` in `C`.
Extending the adjunction unit from free generators gives a morphism of monads. If it is
invertible and the underlying right adjoint satisfies Beck's split coequalizer criterion,
`U` is an equivalence. There is no tensor product assumption on `D`.

In relative reconstruction the left adjoint sends `V` to its action on the representing
object of the piece, and the algebra is the image of that object. The monoid `A` and lift `U`
are inputs. The projection formula can then be used to prove that each component
`A ◁ η_X ≫ smul` of the comparison is invertible.

## Main results

* `CategoryTheory.Adjunction.freeModMonadHom` constructs the comparison of monads.
* `CategoryTheory.Adjunction.isEquivalence_of_hasPreservesReflectsGSplitCoequalizers`
  applies Beck's criterion.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition VI.10.2, pp. 233–234.
-/

public section

open CategoryTheory MonoidalCategory Functor

open scoped Obj MonoidalLeftAction

namespace CategoryTheory.Adjunction

universe v₁ v₂

section

variable {C D : Type*} [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C]
  {A : C} [MonObj A] {F : C ⥤ D} {U : D ⥤ Mod C A}
  (adj : F ⊣ U ⋙ Mod.forget (D := C) A)

/-- Extend the adjunction unit freely to obtain a morphism from the free-module monad. -/
def freeModMonadHom : (TauCeti.freeModAdjunction A).toMonad ⟶ adj.toMonad :=
  adj.liftedMonadHom (TauCeti.freeModAdjunction A)

/-- The free-module comparison is the lift comparison for the free-module adjunction. -/
theorem freeModMonadHom_eq_liftedMonadHom :
    adj.freeModMonadHom = adj.liftedMonadHom (TauCeti.freeModAdjunction A) :=
  (rfl)

/-- Each component acts on the image of the unit by the given module action. -/
@[simp]
theorem freeModMonadHom_app (X : C) :
    adj.freeModMonadHom.app X = A ◁ adj.unit.app X ≫ (U.obj (F.obj X)).mod.smul := by
  rw [freeModMonadHom_eq_liftedMonadHom, liftedMonadHom_app,
    TauCeti.freeModAdjunction_homEquiv]
  exact (congrArg Mod.Hom.hom
    (TauCeti.freeModHomEquiv_symm_apply A X (U.obj (F.obj X)) (adj.unit.app X))).trans
      (TauCeti.freeModDesc_hom _ (U.obj (F.obj X)) (adj.unit.app X))

/-- A monadic right adjoint with invertible free-module comparison identifies `D` with
the category of modules. -/
theorem isEquivalence_of_isIso_freeModMonadHom_app
    [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : U.IsEquivalence := by
  simp only [freeModMonadHom_eq_liftedMonadHom] at *
  exact adj.isEquivalence_of_isIso_liftedMonadHom_app (TauCeti.freeModAdjunction A)

end

variable {C D : Type*} [Category.{v₁} C] [Category.{v₁} D] [MonoidalCategory C]
  {A : C} [MonObj A] {F : C ⥤ D} {U : D ⥤ Mod C A}
  (adj : F ⊣ U ⋙ Mod.forget (D := C) A)

/-- **Comparison by functor-split coequalizers.** Write `G = U ⋙ Mod.forget A`.
Suppose `D` admits coequalizers of every `G`-split pair and `G` preserves and reflects them.
If the free-module comparison is invertible, the lifted functor is an equivalence. -/
theorem isEquivalence_of_hasPreservesReflectsGSplitCoequalizers
    [Monad.HasCoequalizerOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [Monad.PreservesColimitOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [Monad.ReflectsColimitOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : U.IsEquivalence := by
  let : (Monad.comparison adj).IsEquivalence :=
    (Monad.monadicOfHasPreservesReflectsGSplitCoequalizers adj).eqv
  exact adj.isEquivalence_of_isIso_freeModMonadHom_app

end CategoryTheory.Adjunction
