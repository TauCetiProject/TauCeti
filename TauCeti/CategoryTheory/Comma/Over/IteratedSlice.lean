/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Naturality of the inverse of the iterated slice equivalence

For an object `f : Over X` of `T`, Mathlib's `CategoryTheory.Over.iteratedSliceEquiv f` identifies
the iterated slice `Over f` with `Over f.left`, and
`CategoryTheory.Over.iteratedSliceForwardNaturalityIso` states the naturality of its functor in
`f`. This file gives the naturality of its inverse `Over.iteratedSliceBackward`: for `p : f ⟶ g`,
regarding an object over `f.left` as an object over `f` and then mapping it along `p` is mapping it
along `p.left` and then regarding it as an object over `g`.

It compares the restrictions of sheaves along these functors, for instance in the naturality of the
fibres of a stack defined on a slice category.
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

end CategoryTheory.Over
