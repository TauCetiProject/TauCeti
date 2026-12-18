/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cat

/-!
# The span construction as a strict 2-functor

`TauCeti.SpanDbl.strictPseudofunctor` sends a category with pullbacks to its pseudo double
category of spans, a functor to its normal oplax span double functor, and a natural
transformation to the tight transformation given by its components at span apexes.
It preserves identities and composition strictly, including whiskering of 2-cells.

Adapted from [Tau Ceti PR #62125](https://github.com/TauCetiProject/TauCeti/pull/62125).

The construction assembles `mapFunctor` using `mapOplax_id` and `mapOplax_comp`.
The whiskering identities from `Span.Composition` identify its action on horizontal
compositions, so that 2-categorical constructions can be transported to double categories of spans.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁

namespace TauCeti.SpanDbl

open CategoryTheory

/-- The strict 2-functor taking categories with pullbacks, arbitrary functors, and natural
transformations to span double categories, oplax double functors, and tight transformations. -/
-- Exposed so mapped endpoint categories compute in the characteristic lemmas below.
@[expose]
noncomputable def strictPseudofunctor :
    StrictPseudofunctor CatWithPullbacks.{u₁, v₁}
      DblCatOplax.{u₁, v₁, max u₁ v₁, v₁} :=
  StrictPseudofunctor.mk''
    { obj C := DblCatOplax.of (SpanDbl C)
      map F := mapOplax (CatWithPullbacks.toFunctor F)
      map₂ α := mapNatTrans (CatWithPullbacks.toNatTrans α)
      map₂_id F := by
        rw [CatWithPullbacks.toNatTrans_id, mapNatTrans_id]
      map₂_comp α β := by
        rw [CatWithPullbacks.toNatTrans_comp, mapNatTrans_comp]
      map_id C := mapOplax_id
      map_comp F G := mapOplax_comp (CatWithPullbacks.toFunctor F) (CatWithPullbacks.toFunctor G)
      map₂_whisker_left {_ _ _} F {_ _} α := by
        rw [DblCatOplax.whiskerLeft_def, CatWithPullbacks.toNatTrans_whiskerLeft]
        exact mapNatTrans_whiskerLeft (CatWithPullbacks.toFunctor F) (CatWithPullbacks.toNatTrans α)
      map₂_whisker_right α H := by
        rw [DblCatOplax.whiskerRight_def, CatWithPullbacks.toNatTrans_whiskerRight]
        exact mapNatTrans_whiskerRight
          (CatWithPullbacks.toNatTrans α) (CatWithPullbacks.toFunctor H) }

@[simp]
theorem strictPseudofunctor_obj (C : CatWithPullbacks.{u₁, v₁}) :
    strictPseudofunctor.obj C = DblCatOplax.of (SpanDbl C) := (rfl)

@[simp]
theorem strictPseudofunctor_map {C D : CatWithPullbacks.{u₁, v₁}} (F : C ⟶ D) :
    strictPseudofunctor.map F = mapOplax (CatWithPullbacks.toFunctor F) := (rfl)

@[simp]
theorem strictPseudofunctor_map₂ {C D : CatWithPullbacks.{u₁, v₁}} {F G : C ⟶ D} (α : F ⟶ G) :
    strictPseudofunctor.map₂ α = mapNatTrans (CatWithPullbacks.toNatTrans α) := (rfl)

end TauCeti.SpanDbl
