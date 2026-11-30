/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Basic

/-!
# Fibres at an initial element of a point of a site

Let `Φ` be a point of a site `(C, J)`, `X : C` and `x : Φ.fiber.obj X`. When the element
`(X, x)` is initial in the category of elements of the fibre functor, taking the germ at `x`
identifies the value of a presheaf on `X` with its fibre at `Φ`. This holds when every element
of the fibre functor receives a unique map from `x`, or when `x` is the universal element of a
corepresentation of the fibre functor. Mathlib's
`CategoryTheory.GrothendieckTopology.pointBotPresheafFiberIso` is the case of the points of the
trivial topology.

## Main declarations

* `CategoryTheory.Functor.Elements.isInitialOfExistsUnique`: an element receiving a unique map
  to every element is initial.
* `CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfIsInitial`: the germ at an
  initial element is an isomorphism.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor.Elements

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w}

/-- An element `x : F.obj X` is initial in the category of elements of `F` when every element
of `F` is the image of `x` under a unique morphism. -/
noncomputable def isInitialOfExistsUnique {X : C} (x : F.obj X)
    (h : ∀ (U : C) (s : F.obj U), ∃! g : X ⟶ U, F.map g x = s) :
    IsInitial (F.elementsMk X x) :=
  IsInitial.ofUniqueHom
    (fun e ↦ ⟨(h e.obj e.val).exists.choose, (h e.obj e.val).exists.choose_spec⟩)
    (fun e f ↦ by
      apply Functor.Elements.hom_ext
      exact (h e.obj e.val).unique f.map_val (h e.obj e.val).exists.choose_spec)

end CategoryTheory.Functor.Elements

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : Point.{w} J)
  (A : Type*) [Category* A] [HasColimitsOfSize.{w, w} A]

/-- If `x : Φ.fiber.obj X` is initial in the category of elements of the fibre functor, the
germ at `x` identifies sections over `X` with the presheaf fibre. -/
noncomputable def presheafFiberIsoOfIsInitial {X : C} (x : Φ.fiber.obj X)
    (hx : IsInitial (Φ.fiber.elementsMk X x)) :
    (evaluation Cᵒᵖ A).obj (op X) ≅ Φ.presheafFiber := by
  let η := Φ.toPresheafFiberNatTrans X x (A := A)
  have (P : Cᵒᵖ ⥤ A) : IsIso (η.app P) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _ hx.op
  exact @asIso _ _ _ _ η ((NatTrans.isIso_iff_isIso_app η).2 this)

/-- The comparison of `presheafFiberIsoOfIsInitial` takes the germ at `x`. -/
@[simp]
theorem presheafFiberIsoOfIsInitial_hom_app {X : C} (x : Φ.fiber.obj X)
    (hx : IsInitial (Φ.fiber.elementsMk X x)) (P : Cᵒᵖ ⥤ A) :
    (Φ.presheafFiberIsoOfIsInitial A x hx).hom.app P = Φ.toPresheafFiber X x P :=
  (rfl)

end CategoryTheory.GrothendieckTopology.Point
