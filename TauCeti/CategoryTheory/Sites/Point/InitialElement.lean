/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Basic

/-!
# Fibres at an initial element of a point of a site

Let `Φ` be a point of a site `(C, J)`, `X : C` and `x : Φ.fiber.obj X`. When every element of
the fibre functor receives a unique map from `x`, the element `(X, x)` is initial in the category
of elements, so taking the germ at `x` identifies the value of a presheaf on `X` with its fibre
at `Φ`. Mathlib's `CategoryTheory.GrothendieckTopology.pointBotPresheafFiberIso` is the case of
the points of the trivial topology.

## Main declarations

* `CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfExistsUnique`: the germ at an
  initial element is an isomorphism.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : Point.{w} J)
  (A : Type*) [Category* A] [HasColimitsOfSize.{w, w} A]

/-- If every element of the fibre of `Φ` receives a unique map from `x : Φ.fiber.obj X`, the germ
at `x` identifies sections over `X` with the presheaf fibre: `(X, x)` is initial among elements. -/
noncomputable def presheafFiberIsoOfExistsUnique {X : C} (x : Φ.fiber.obj X)
    (h : ∀ (U : C) (s : Φ.fiber.obj U), ∃! g : X ⟶ U, Φ.fiber.map g x = s) :
    (evaluation Cᵒᵖ A).obj (op X) ≅ Φ.presheafFiber := by
  have hW : IsInitial (Φ.fiber.elementsMk X x) := IsInitial.ofUniqueHom
    (fun e ↦ ⟨(h e.obj e.val).exists.choose, (h e.obj e.val).exists.choose_spec⟩)
    (fun e f ↦ by
      apply Functor.Elements.hom_ext
      exact (h e.obj e.val).unique f.map_val (h e.obj e.val).exists.choose_spec)
  let η := Φ.toPresheafFiberNatTrans X x (A := A)
  have (P : Cᵒᵖ ⥤ A) : IsIso (η.app P) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _ hW.op
  exact @asIso _ _ _ _ η ((NatTrans.isIso_iff_isIso_app η).2 this)

/-- The comparison of `presheafFiberIsoOfExistsUnique` takes the germ at `x`. -/
@[simp]
theorem presheafFiberIsoOfExistsUnique_hom_app {X : C} (x : Φ.fiber.obj X)
    (h : ∀ (U : C) (s : Φ.fiber.obj U), ∃! g : X ⟶ U, Φ.fiber.map g x = s) (P : Cᵒᵖ ⥤ A) :
    (Φ.presheafFiberIsoOfExistsUnique A x h).hom.app P = Φ.toPresheafFiber X x P :=
  (rfl)

end CategoryTheory.GrothendieckTopology.Point
