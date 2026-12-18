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

The construction assembles `mapFunctor` using `mapOplax_id` and `mapOplax_comp`.
The whiskering identities from `Span.Composition` identify its action on horizontal
compositions, so that 2-categorical constructions can be transported to double categories of spans.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct

/-- The strict 2-functor taking categories with pullbacks, arbitrary functors, and natural
transformations to span double categories, oplax double functors, and tight transformations. -/
-- Exposed so mapped endpoint categories compute in the characteristic lemmas below.
@[expose]
noncomputable def strictPseudofunctor :
    StrictPseudofunctor CatWithPullbacks.{u₁, v₁}
      DblCatOplax.{u₁, v₁, max u₁ v₁, v₁} :=
  StrictPseudofunctor.mk''
    { obj C := DblCatOplax.of (SpanDbl C)
      map F := mapOplax F.hom.toFunctor
      map₂ α := mapNatTrans α.hom.toNatTrans
      map₂_id F := mapNatTrans_id F.hom.toFunctor
      map₂_comp α β := mapNatTrans_comp α.hom.toNatTrans β.hom.toNatTrans
      map_id C := mapOplax_id
      map_comp F G := mapOplax_comp F.hom.toFunctor G.hom.toFunctor
      map₂_whisker_left {_ _ _} F {_ _} α := by
        rw [DblCatOplax.whiskerLeft_def]
        exact mapNatTrans_whiskerLeft F.hom.toFunctor α.hom.toNatTrans
      map₂_whisker_right α H := by
        rw [DblCatOplax.whiskerRight_def]
        exact mapNatTrans_whiskerRight α.hom.toNatTrans H.hom.toFunctor }

@[simp]
theorem strictPseudofunctor_obj (C : CatWithPullbacks.{u₁, v₁}) :
    strictPseudofunctor.obj C = DblCatOplax.of (SpanDbl C) := (rfl)

@[simp]
theorem strictPseudofunctor_map {C D : CatWithPullbacks.{u₁, v₁}} (F : C ⟶ D) :
    strictPseudofunctor.map F = mapOplax F.hom.toFunctor := (rfl)

@[simp]
theorem strictPseudofunctor_map₂ {C D : CatWithPullbacks.{u₁, v₁}} {F G : C ⟶ D} (α : F ⟶ G) :
    strictPseudofunctor.map₂ α = mapNatTrans α.hom.toNatTrans := (rfl)

end TauCeti.SpanDbl
