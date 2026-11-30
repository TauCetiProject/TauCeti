/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Category

/-!
# Germs and fibres of presheaves of types at a point of a site

Let `Φ` be a point of a site `(C, J)`. Two points of the fibre functor `Φ.fiber` come from a single
one, because its category of elements is cofiltered
(`CategoryTheory.GrothendieckTopology.Point.exists_fiber_map_eq_fiber_map_eq`).

The germ of a section of a sheaf `S` at `Φ`, `Point.toSheafFiber`, is Mathlib's
`Point.toPresheafFiber` for the underlying presheaf with its target written as
`Φ.sheafFiber.obj S`. Maps out of `Φ.sheafFiber.obj S` are determined by their values on germs
(`Point.sheafFiber_hom_ext`), and germs are natural in the sheaf
(`Point.toSheafFiber_naturality`), so germ rules for such maps can be used by `rw` and `simp`.

The fibre of the product `U ↦ F₁(U) × F₂(U)` of two presheaves of types (Mathlib's
`CategoryTheory.FunctorToTypes.prod`) is the product of their fibres
(`CategoryTheory.GrothendieckTopology.Point.presheafFiberProdEquiv`), because taking fibres
preserves finite limits.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : Point.{w} J)

/-- Two points of the fibre functor of `Φ` both come from a single one. -/
theorem exists_fiber_map_eq_fiber_map_eq {X Y : C} (x : Φ.fiber.obj X) (y : Φ.fiber.obj Y) :
    ∃ (Z : C) (z : Φ.fiber.obj Z) (f : Z ⟶ X) (g : Z ⟶ Y),
      Φ.fiber.map f z = x ∧ Φ.fiber.map g z = y := by
  let a := Φ.fiber.elementsMk X x
  let b := Φ.fiber.elementsMk Y y
  exact ⟨(IsCofiltered.min a b).obj, (IsCofiltered.min a b).val, (IsCofiltered.minToLeft a b).hom,
    (IsCofiltered.minToRight a b).hom, (IsCofiltered.minToLeft a b).map_val,
    (IsCofiltered.minToRight a b).map_val⟩

section SheafFiber

variable {A : Type*} [Category* A] [HasColimitsOfSize.{w, w} A]

/-- The germ at `Φ` of a section of a sheaf `S` over `X`. It is `Point.toPresheafFiber` for the
underlying presheaf `S.obj`, with its target written as `Φ.sheafFiber.obj S`, so that composing it
with maps out of `Φ.sheafFiber.obj S` stays well typed without unfolding `Point.sheafFiber`. -/
@[expose] noncomputable def toSheafFiber (X : C) (x : Φ.fiber.obj X) (S : Sheaf J A) :
    S.obj.obj (op X) ⟶ Φ.sheafFiber.obj S :=
  Φ.toPresheafFiber X x S.obj

/-- Two maps out of the fibre of a sheaf agree if they agree on all germs. -/
theorem sheafFiber_hom_ext {S : Sheaf J A} {T : A} {f g : Φ.sheafFiber.obj S ⟶ T}
    (h : ∀ (X : C) (x : Φ.fiber.obj X), Φ.toSheafFiber X x S ≫ f = Φ.toSheafFiber X x S ≫ g) :
    f = g :=
  Φ.presheafFiber_hom_ext h

/-- Restricting a section along `f` does not change its germ at the image of the chosen fibre
element. -/
@[reassoc (attr := simp)]
theorem toSheafFiber_w {X Y : C} (f : X ⟶ Y) (x : Φ.fiber.obj X) (S : Sheaf J A) :
    S.obj.map f.op ≫ Φ.toSheafFiber X x S = Φ.toSheafFiber Y (Φ.fiber.map f x) S :=
  Φ.toPresheafFiber_w f x S.obj

/-- The fibre of a morphism of sheaves takes the germ of a section to the germ of its image. -/
@[reassoc (attr := simp)]
theorem toSheafFiber_naturality {S T : Sheaf J A} (b : S ⟶ T) (X : C) (x : Φ.fiber.obj X) :
    Φ.toSheafFiber X x S ≫ Φ.sheafFiber.map b = b.hom.app (op X) ≫ Φ.toSheafFiber X x T :=
  Φ.toPresheafFiber_naturality b.hom X x

/-- The stalk map induced by a morphism of points `f : Φ₁ ⟶ Φ₂` takes the germ at a fibre element
`x` of `Φ₂` to the germ at its image under `f`. Not a simp lemma: `Point.Hom.sheafFiber` is
reducible, so simp unfolds the left side before this lemma can apply. -/
@[reassoc]
theorem Hom.toSheafFiber_sheafFiber_app {Φ₁ Φ₂ : Point.{w} J} (f : Φ₁ ⟶ Φ₂) (S : Sheaf J A)
    (X : C) (x : Φ₂.fiber.obj X) :
    Φ₂.toSheafFiber X x S ≫ (Hom.sheafFiber f).app S = Φ₁.toSheafFiber X (f.hom.app X x) S :=
  Φ₂.toPresheafFiber_presheafFiberDesc (P := S.obj)
    (fun X x ↦ Φ₁.toPresheafFiber X (f.hom.app X x) S.obj) (by intros; simp) X x

end SheafFiber

variable [LocallySmall.{w} C] (F₁ F₂ : Cᵒᵖ ⥤ Type w)

/-- **The fibre of a product of presheaves of types is the product of the fibres**, because
taking fibres preserves finite limits. -/
noncomputable def presheafFiberProdEquiv :
    Φ.presheafFiber.obj (FunctorToTypes.prod F₁ F₂) ≃
      Φ.presheafFiber.obj F₁ × Φ.presheafFiber.obj F₂ :=
  (IsLimit.conePointUniqueUpToIso
    (mapIsLimitOfPreservesOfIsLimit Φ.presheafFiber _ _ (FunctorToTypes.binaryProductLimit _ _))
    (Types.binaryProductLimit _ _)).toEquiv

/-- The components of `presheafFiberProdEquiv` are the maps of fibres induced by the two
projections. -/
theorem presheafFiberProdEquiv_apply (p : Φ.presheafFiber.obj (FunctorToTypes.prod F₁ F₂)) :
    Φ.presheafFiberProdEquiv F₁ F₂ p =
      (Φ.presheafFiber.map FunctorToTypes.prod.fst p,
        Φ.presheafFiber.map FunctorToTypes.prod.snd p) := by
  have h := fun j ↦ ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (mapIsLimitOfPreservesOfIsLimit Φ.presheafFiber _ _ (FunctorToTypes.binaryProductLimit F₁ F₂))
    (Types.binaryProductLimit (Φ.presheafFiber.obj F₁) (Φ.presheafFiber.obj F₂)) j) p
  exact Prod.ext (h ⟨.left⟩) (h ⟨.right⟩)

/-- On germs, `presheafFiberProdEquiv` takes the germs of the two components. -/
@[simp]
theorem presheafFiberProdEquiv_toPresheafFiber (X : C) (x : Φ.fiber.obj X)
    (a : (FunctorToTypes.prod F₁ F₂).obj (op X)) :
    Φ.presheafFiberProdEquiv F₁ F₂ (Φ.toPresheafFiber X x (FunctorToTypes.prod F₁ F₂) a) =
      (Φ.toPresheafFiber X x F₁ a.1, Φ.toPresheafFiber X x F₂ a.2) := by
  rw [presheafFiberProdEquiv_apply, toPresheafFiber_naturality_apply,
    toPresheafFiber_naturality_apply, FunctorToTypes.prod.fst_app, FunctorToTypes.prod.snd_app,
    TypeCat.ofHom_apply, TypeCat.ofHom_apply]

end CategoryTheory.GrothendieckTopology.Point
