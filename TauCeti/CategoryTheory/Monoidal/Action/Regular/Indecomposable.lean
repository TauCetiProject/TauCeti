/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Prod
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Simple
import TauCeti.CategoryTheory.Monoidal.Action.UnitEvaluation
import TauCeti.CategoryTheory.Products.Basic
import TauCeti.CategoryTheory.Simple.Basic

/-!
# Indecomposability of the regular left action

Let `C` be a monoidal category with zero morphisms which is idempotent complete and whose tensor
unit is simple. Its regular left action then has no nontrivial product decomposition into left
actions on categories with zero morphisms whose translation functors preserve zero morphisms in
the module variable: one of the two factors is a zero category.

Idempotent completeness is what makes the argument work in this generality. A decomposition makes
the projection onto the first factor an idempotent endomorphism of the image of the tensor unit,
and splitting that idempotent is what forces it to be zero or the identity
(`TauCeti.idempotent_eq_zero_or_id_of_simple`); the unit then detects the zero factor, since every
object is a left translate of the unit.

This is the regular case of the indecomposability condition in EGNO,
*Tensor Categories*, Definition 7.3.6.

## Main results

* `CategoryTheory.Equivalence.regularModuleIndecomposable`: a left-linear equivalence from the
  regular action of an idempotent-complete monoidal category with zero morphisms and simple unit
  to a product action with zero-preserving translations has a zero factor.
-/

public section

namespace CategoryTheory.Equivalence

open Limits MonoidalCategory MonoidalLeftAction

variable {C M N : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [HasZeroMorphisms M] [HasZeroMorphisms N]
  [∀ X : C, (actionLeft M X).PreservesZeroMorphisms]
  [∀ X : C, (actionLeft N X).PreservesZeroMorphisms]

/-- **The regular left action is indecomposable.** Let `C` be monoidal with zero morphisms,
idempotent complete, and with simple tensor unit, and let `M` and `N` carry left `C`-actions with
zero morphisms whose translation functors `X ⊙ₗ -` preserve zero morphisms. Then a left-linear
equivalence from the regular action `C` to the product action `M × N` forces one of the two
factors to be a zero category. -/
theorem regularModuleIndecomposable [HasZeroMorphisms C] [IsIdempotentComplete C]
    [Simple (𝟙_ C)] (E : C ≌ M × N) [E.functor.LeftLinear C] :
    (∀ m : M, IsZero m) ∨ (∀ n : N, IsZero n) := by
  let U := E.functor.obj (𝟙_ C)
  let p : U ⟶ U := (𝟙 U.1, 0)
  let e := E.functor.preimage p
  have hp : p ≫ p = p := by
    exact Prod.hom_ext (Category.id_comp _) (HasZeroMorphisms.zero_comp _ _)
  have he : e ≫ e = e := by
    apply E.functor.map_injective
    simpa [e, Functor.map_comp] using hp
  have translate (X : C) : E.functor.obj X ≅ X ⊙ₗ U :=
    (Functor.LeftLinear.μₗUnitIso E.functor X).symm
  rcases _root_.TauCeti.idempotent_eq_zero_or_id_of_simple he with h | h
  · have hp₀ : p = 0 := by
      simpa [e] using congrArg E.functor.map h
    have hU : IsZero U.1 := (IsZero.iff_id_eq_zero _).2 (congrArg (fun f => f.1) hp₀)
    left
    intro m
    let Y : M × N := (m, U.2)
    let i := (E.counitIso.app Y).symm ≪≫ translate (E.inverse.obj Y)
    exact ((actionLeft M _).map_isZero hU).of_iso ((CategoryTheory.Prod.fst M N).mapIso i)
  · have hp₁ : p = 𝟙 U := by
      simpa [e] using congrArg E.functor.map h
    have hU : IsZero U.2 := (IsZero.iff_id_eq_zero _).2
      (congrArg (fun f => f.2) hp₁).symm
    right
    intro n
    let Y : M × N := (U.1, n)
    let i := (E.counitIso.app Y).symm ≪≫ translate (E.inverse.obj Y)
    exact ((actionLeft N _).map_isZero hU).of_iso ((CategoryTheory.Prod.snd M N).mapIso i)

end CategoryTheory.Equivalence
