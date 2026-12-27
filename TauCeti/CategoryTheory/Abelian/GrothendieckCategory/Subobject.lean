/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject

/-!
# Continuous chains of subobjects in Grothendieck abelian categories

Let `X` be an object of a Grothendieck abelian category and `F : J ⥤ MonoOver X` a chain of
subobjects of `X` indexed by a linearly ordered type. If, at every limit element `m`, the subobject
`F m` is the supremum of the subobjects `F k` for `k < m`, then the underlying functor `J ⥤ C` is
well-order-continuous
(`CategoryTheory.IsGrothendieckAbelian.isWellOrderContinuous_of_subobjectMk_eq_iSup`), since
directed unions of subobjects are colimits in `C`.

The proof is that of Mathlib's continuity instance for
`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms.functor` in
`Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives` (Joël Riou), which applies
`CategoryTheory.IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup` to the restriction of
the chain to `Set.Iio m`.
-/

public section

universe w v u

namespace CategoryTheory.IsGrothendieckAbelian

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] {X : C}
  {J : Type w} [LinearOrder J]

/-- In a Grothendieck abelian category, a chain `F : J ⥤ MonoOver X` of subobjects of `X` whose
value at every limit element `m` is the supremum of its values at the `k < m` has a
well-order-continuous underlying functor `J ⥤ C`. -/
theorem isWellOrderContinuous_of_subobjectMk_eq_iSup (F : J ⥤ MonoOver X)
    (hF : ∀ m : J, Order.IsSuccLimit m →
      Subobject.mk (F.obj m).obj.hom = ⨆ k : Set.Iio m, Subobject.mk (F.obj k.val).obj.hom) :
    (F ⋙ MonoOver.forget X ⋙ Over.forget X).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    have := hm.nonempty_Iio.to_subtype
    let c := (Set.principalSegIio m).cocone (F ⋙ MonoOver.forget _)
    have : Mono c.pt.hom := by dsimp [c]; infer_instance
    exact isColimitMapCoconeOfSubobjectMkEqISup ((Set.principalSegIio m).monotone.functor ⋙ F) c
      (hF m hm)⟩

end CategoryTheory.IsGrothendieckAbelian
