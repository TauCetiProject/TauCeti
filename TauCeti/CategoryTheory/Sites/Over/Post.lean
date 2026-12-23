/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Over

/-!
# The functors `Over.post (Over.map p)` and `Over.post (Over.forget U)`

For a morphism `p : S' ⟶ S` and an object `X` of `Over S'`, the functor
`Over.post (Over.map p)` sends an object `V ⟶ X` of the slice of `Over S'` over `X` to the same
morphism, now regarded in the slice of `Over S` over `(Over.map p).obj X`. Up to the iterated
slice equivalences it is the identity of the slice of `C` over `X.left`
(`CategoryTheory.Over.iteratedSliceIsoPostMap`), so it is continuous for the induced topologies
(`CategoryTheory.Over.isContinuous_post_map`). Mathlib already shows that it is cocontinuous.

For the same reason `Over.post (Over.map p)` and, for `U : C`, `Over.post (Over.forget U)` are
equivalences of categories (`CategoryTheory.Over.isEquivalence_post_map`,
`CategoryTheory.Over.isEquivalence_post_forget`).

A sheaf on the slice of `Over S` over an object `U` thus restricts to a sheaf on the slice of
`Over S'` over the base change `U ×_S S'`, through the composite of `Over.post (Over.map p)`
with the projection to `U`; this is how sheaves over `U` are base changed along `p`.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S S' : C} (p : S' ⟶ S) (X : Over S')

/-- On the slice over `X`, the functor `Over.post (Over.map p)` is the iterated-slice
equivalence for `X` followed by the inverse iterated-slice equivalence for `(Over.map p).obj X`:
both send `V ⟶ X` to the same morphism `V.left ⟶ X.left` of `C`. -/
@[expose, simps!]
def iteratedSliceIsoPostMap :
    X.iteratedSliceForward ⋙ ((Over.map p).obj X).iteratedSliceBackward ≅
      Over.post (X := X) (Over.map p) :=
  NatIso.ofComponents
    (fun V ↦ Over.isoMk (Over.isoMk (Iso.refl _)
      (by dsimp; rw [Category.id_comp, ← Over.w V.hom, Category.assoc])) (by ext; simp))
    (fun _ ↦ by ext; simp)

/-- `Over.post (Over.map p)` is an equivalence of categories. -/
instance isEquivalence_post_map : (Over.post (X := X) (Over.map p)).IsEquivalence :=
  have : ((Over.map p).obj X).iteratedSliceBackward.IsEquivalence :=
    ((Over.map p).obj X).iteratedSliceEquiv.isEquivalence_inverse
  have : X.iteratedSliceForward.IsEquivalence := X.iteratedSliceEquiv.isEquivalence_functor
  have : (X.iteratedSliceForward ⋙ ((Over.map p).obj X).iteratedSliceBackward).IsEquivalence :=
    Functor.isEquivalence_trans _ _
  Functor.isEquivalence_of_iso (iteratedSliceIsoPostMap p X)

/-- `Over.post (Over.forget U)` is an equivalence of categories: it is the iterated slice
equivalence. -/
instance isEquivalence_post_forget {U : C} (X : Over U) :
    (Over.post (X := X) (Over.forget U)).IsEquivalence :=
  have : X.iteratedSliceForward.IsEquivalence := X.iteratedSliceEquiv.isEquivalence_functor
  Functor.isEquivalence_of_iso X.iteratedSliceForwardIsoPost.symm

/-- `Over.post (Over.map p)` is continuous for the topologies induced on the slices by a
topology `J` on `C`. -/
instance isContinuous_post_map (J : GrothendieckTopology C) :
    (Over.post (X := X) (Over.map p)).IsContinuous ((J.over S').over X)
      ((J.over S).over ((Over.map p).obj X)) := by
  -- The instance for the inverse iterated-slice equivalence is stated over
  -- `J.over ((Over.map p).obj X).left`, which is `J.over X.left` only up to unfolding `Over.map`.
  have : ((Over.map p).obj X).iteratedSliceBackward.IsContinuous (J.over X.left)
      ((J.over S).over ((Over.map p).obj X)) :=
    inferInstanceAs (((Over.map p).obj X).iteratedSliceBackward.IsContinuous
      (J.over ((Over.map p).obj X).left) _)
  have := Functor.isContinuous_comp X.iteratedSliceForward
    ((Over.map p).obj X).iteratedSliceBackward ((J.over S').over X) (J.over X.left)
    ((J.over S).over _)
  exact Functor.isContinuous_of_iso (iteratedSliceIsoPostMap p X) _ _

end CategoryTheory.Over
