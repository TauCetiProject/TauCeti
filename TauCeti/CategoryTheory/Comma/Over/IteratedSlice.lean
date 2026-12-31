/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The iterated slice equivalence: naturality of the inverse, and `Over.post`

For an object `f : Over X` of `T`, Mathlib's `CategoryTheory.Over.iteratedSliceEquiv f` identifies
the iterated slice `Over f` with `Over f.left`, and
`CategoryTheory.Over.iteratedSliceForwardNaturalityIso` states the naturality of its functor in
`f`. This file gives the naturality of its inverse `Over.iteratedSliceBackward`: for `p : f ⟶ g`,
regarding an object over `f.left` as an object over `f` and then mapping it along `p` is mapping it
along `p.left` and then regarding it as an object over `g`.

It compares the restrictions of sheaves along these functors, for instance in the naturality of the
fibres of a stack defined on a slice category.

For a morphism `p : S' ⟶ S` and an object `X` of `Over S'`, the functor `Over.post (Over.map p)`
from the slice over `X` to the slice over `(Over.map p).obj X` is, up to the iterated slice
equivalences, the identity of the slice over `X.left` (`Over.iteratedSliceIsoPostMap`), and for an
object `X` of `Over U` the functor `Over.post (Over.forget U)` is the iterated slice equivalence of
`X`. Hence both are equivalences of categories (`Over.isEquivalence_post_map`,
`Over.isEquivalence_post_forget`).
-/

@[expose] public section

namespace CategoryTheory.Over

variable {T : Type*} [Category* T] {X : T} {f g : Over X}

/-- **Naturality of `Over.iteratedSliceBackward`.** For `p : f ⟶ g` in `Over X`, the two functors
from `Over f.left` to `Over g`, regarding an object as an object over `f` and mapping it along `p`,
or mapping it along `p.left` and regarding it as an object over `g`, are isomorphic by identities
of the underlying objects of `T`.

It is Mathlib's `Over.iteratedSliceEquivOverMapIso p`, precomposed with `iteratedSliceBackward f`
and cancelled against the counit of `Over.iteratedSliceEquiv f`. -/
def iteratedSliceBackwardNaturalityIso (p : f ⟶ g) :
    iteratedSliceBackward f ⋙ Over.map p ≅ Over.map p.left ⋙ iteratedSliceBackward g :=
  (Functor.isoWhiskerLeft f.iteratedSliceBackward (iteratedSliceEquivOverMapIso p)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.iteratedSliceEquiv.counitIso _ ≪≫ Functor.leftUnitor _

/-- The components of `iteratedSliceBackwardNaturalityIso p` are identities in `T`. -/
@[simp]
lemma iteratedSliceBackwardNaturalityIso_hom_app_left_left (p : f ⟶ g) (W : Over f.left) :
    ((iteratedSliceBackwardNaturalityIso p).hom.app W).left.left = 𝟙 W.left := by
  simp [iteratedSliceBackwardNaturalityIso, iteratedSliceEquiv, iteratedSliceBackward]

/-- The components of the inverse of `iteratedSliceBackwardNaturalityIso p` are identities in
`T`. -/
@[simp]
lemma iteratedSliceBackwardNaturalityIso_inv_app_left_left (p : f ⟶ g) (W : Over f.left) :
    ((iteratedSliceBackwardNaturalityIso p).inv.app W).left.left = 𝟙 W.left := by
  simp [iteratedSliceBackwardNaturalityIso, iteratedSliceEquiv, iteratedSliceBackward]

section Post

variable {S S' : T} (p : S' ⟶ S) (X : Over S')

/-- On the slice over `X`, the functor `Over.post (Over.map p)` is the iterated-slice
equivalence for `X` followed by the inverse iterated-slice equivalence for `(Over.map p).obj X`:
both send `V ⟶ X` to the same morphism `V.left ⟶ X.left` of `T`. -/
@[simps!]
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
instance isEquivalence_post_forget {U : T} (X : Over U) :
    (Over.post (X := X) (Over.forget U)).IsEquivalence :=
  have : X.iteratedSliceForward.IsEquivalence := X.iteratedSliceEquiv.isEquivalence_functor
  Functor.isEquivalence_of_iso X.iteratedSliceForwardIsoPost.symm

end Post

end CategoryTheory.Over
