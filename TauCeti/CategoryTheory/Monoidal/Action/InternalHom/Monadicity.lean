/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.RightMod
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
import TauCeti.CategoryTheory.Monad.LiftedComparison
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right

/-!
# When internal Homs identify a module category with right modules

Let a monoidal category `C` act on `M`, and let `R` represent the internal Homs out of an object
`m` of `M`, that is, `actionRight C m ⊣ R`. The functor `internalHomRightModFunctor adj` sends `Y`
to the right module `R.obj Y` over the internal endomorphism monoid `R.obj m`. This file proves
that it is an equivalence as soon as the adjunction is monadic and the tensor comparisons
`X ⊗ R.obj m ⟶ R.obj (X ⊙ₗ m)` are invertible. The second condition says that the monad of the
adjunction is `X ↦ X ⊗ R.obj m`, the monad of the free right-module adjunction; it holds when every
object of `C` has a right dual.

## Main results

* `isEquivalence_internalHomRightModFunctor`: the criterion for a monadic adjunction.
* `isEquivalence_internalHomRightModFunctor_of_isSplitPair`: the criterion with the hypotheses of
  Beck's monadicity theorem.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Theorem 7.10.1,
  for exact module categories over finite tensor categories.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VI.10.2, whose proof identifies each finite piece in this way.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- If the adjunction `actionRight C m ⊣ R` is monadic and the tensor comparisons
`X ⊗ R.obj m ⟶ R.obj (X ⊙ₗ m)` are invertible, then `Y ↦ R.obj Y` is an equivalence from `M` to
right modules over the internal endomorphism monoid `R.obj m`. -/
theorem isEquivalence_internalHomRightModFunctor [(Monad.comparison adj).IsEquivalence]
    [hθ : ∀ X : C, IsIso (internalHomTensorStrength adj X m)] :
    letI := internalEndMonObj adj
    (internalHomRightModFunctor adj).IsEquivalence := by
  let := internalEndMonObj adj
  let b := TauCeti.freeRightModAdjunction (R.obj m)
  -- `R` is the right-module functor followed by the forgetful functor.
  let adj' : actionRight C m ⊣
      internalHomRightModFunctor adj ⋙ Mod.forget (mop (R.obj m)) ⋙ unmopFunctor C := adj
  have : (Monad.comparison adj').IsEquivalence := ‹(Monad.comparison adj).IsEquivalence›
  have : (Monad.comparison b).IsEquivalence := inferInstance
  -- The comparison of the two monads is the tensor comparison.
  have h (X : C) : (adj'.liftedMonadHom b).app X = internalHomTensorStrength adj X m := by
    rw [Adjunction.liftedMonadHom_app, Adjunction.homEquiv_counit, Functor.map_comp]
    -- The unit of the adjunction, as a morphism into the internal Hom.
    let u : X ⟶ R.obj (X ⊙ₗ m) := adj.unit.app X
    have hu : u ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ m) = 𝟙 _ := internalHom_unit_eval adj X
    -- The counit at the module of internal Homs is its action, which is composition.
    have hc : (b.counit.app ((internalHomRightModFunctor adj).obj (X ⊙ₗ m))).hom.unmop =
        internalHomComp adj adj (X ⊙ₗ m) := by
      rw [TauCeti.freeRightModAdjunction_counit_app_hom, internalHomRightModFunctor_obj_smul]
      exact Quiver.Hom.unmop_mop
    have hs : u ▷ R.obj m ≫ internalHomComp adj adj (X ⊙ₗ m) =
        internalHomTensorStrength adj X m := by
      rw [whiskerRight_comp_internalHomComp, hu, R.map_id, Category.comp_id]
    rw [← hs, ← hc]
    -- The free right-module functor whiskers the unit by `R.obj m`.
    rfl
  have (X : C) : IsIso ((adj'.liftedMonadHom b).app X) := h X ▸ hθ X
  exact adj'.isEquivalence_of_isIso_liftedMonadHom_app b

end

variable {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- Suppose that the tensor comparisons `X ⊗ R.obj m ⟶ R.obj (X ⊙ₗ m)` are invertible, and that `M`
has and `R` preserves and reflects coequalizers of `R`-split pairs. Then `Y ↦ R.obj Y` is an
equivalence from `M` to right modules over the internal endomorphism monoid `R.obj m`. -/
theorem isEquivalence_internalHomRightModFunctor_of_isSplitPair
    [Monad.HasCoequalizerOfIsSplitPair R] [Monad.PreservesColimitOfIsSplitPair R]
    [Monad.ReflectsColimitOfIsSplitPair R]
    [∀ X : C, IsIso (internalHomTensorStrength adj X m)] :
    letI := internalEndMonObj adj
    (internalHomRightModFunctor adj).IsEquivalence :=
  have := (Monad.monadicOfHasPreservesReflectsGSplitCoequalizers adj).eqv
  isEquivalence_internalHomRightModFunctor adj

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
