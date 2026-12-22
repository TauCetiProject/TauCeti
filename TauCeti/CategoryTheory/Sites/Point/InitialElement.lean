/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Basic
public import TauCeti.CategoryTheory.Elements

/-!
# Fibres at an initial element of a point of a site

Let `Φ` be a point of a site `(C, J)`, `X : C` and `x : Φ.fiber.obj X`. When the element
`(X, x)` is initial in the category of elements of the fibre functor, taking the germ at `x`
identifies the value of a presheaf on `X` with its fibre at `Φ`. This holds when every element
of the fibre functor receives a unique map from `x`
(`CategoryTheory.Functor.Elements.isInitialOfExistsUnique`), or when `x` is the universal
element of a corepresentation of the fibre functor. Mathlib's
`CategoryTheory.GrothendieckTopology.pointBotPresheafFiberIso` is the case of the points of the
trivial topology.

## Main declarations

* `CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfIsInitial`: the germ at an
  initial element is an isomorphism.
* `CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberIsoOfIsInitial_inv_app`:
  under it, the germ at any element is restriction along the arrow from the initial element.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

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

/-- Under `presheafFiberIsoOfIsInitial`, the germ of a section over `Y` at `y` is its restriction
along the arrow from the initial element `x` to `y`. -/
@[reassoc]
theorem toPresheafFiber_presheafFiberIsoOfIsInitial_inv_app {X : C} (x : Φ.fiber.obj X)
    (hx : IsInitial (Φ.fiber.elementsMk X x)) (P : Cᵒᵖ ⥤ A) {Y : C} (y : Φ.fiber.obj Y) :
    Φ.toPresheafFiber Y y P ≫ (Φ.presheafFiberIsoOfIsInitial A x hx).inv.app P =
      P.map (hx.to (Φ.fiber.elementsMk Y y)).hom.op := by
  rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom, presheafFiberIsoOfIsInitial_hom_app,
    toPresheafFiber_w]
  -- The arrow `hx.to _` of the category of elements carries `x` to `y`.
  exact congrArg (fun z ↦ Φ.toPresheafFiber Y z P) (hx.to (Φ.fiber.elementsMk Y y)).map_val.symm

end CategoryTheory.GrothendieckTopology.Point
