/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Associahedron
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Tensor
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon

/-!
# The tensor functor and natural associator of the model of pre-F-symbols

The model category `TauCeti.FSymbols.Model P` of pre-F-symbols `P` has a tensor product and a
natural associator, but it is not known to be monoidal, because no pentagon is assumed for `P`.
This file packages the two as a functor in two variables and a natural isomorphism, the form in
which `CategoryTheory.Functor.PentagonAt` takes them, and expresses the pentagon at given objects by
the pentagon equations of the F-matrices.

## Main definitions

* `TauCeti.FSymbols.Model.tensorFunctor` and `TauCeti.FSymbols.Model.associatorNatIso`: the tensor
  product of the model of pre-F-symbols as a functor in two variables, and its associator as a
  natural isomorphism.

## Main results

* `TauCeti.FSymbols.Model.pentagonAt_tensorFunctor_iff`: the pentagon at four objects of the model
  is equivalent to the pentagon equations of the F-matrices at the grades in which the objects have
  basis vectors.
* `TauCeti.FSymbols.Model.pentagonAt_tensorFunctor_simple_iff`: the pentagon at four simple objects
  is equivalent to the pentagon equations at their labels, for every total.
-/

public section

noncomputable section

open CategoryTheory

open scoped MonoidalCategory

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι}

namespace FSymbols.Model

variable (P : PreFSymbols R N)

/-- The tensor product of the model of pre-F-symbols, as a functor in two variables. -/
def tensorFunctor : Model P ⥤ Model P ⥤ Model P :=
  Functor.curryObj
    { obj X := X.1 ⊗ X.2
      map f := f.1 ⊗ₘ f.2
      map_id X := id_tensorHom_id X.1 X.2
      map_comp f g := (tensorHom_comp_tensorHom f.1 f.2 g.1 g.2).symm }

@[simp]
theorem tensorFunctor_obj_obj (X Y : Model P) : ((tensorFunctor P).obj X).obj Y = X ⊗ Y :=
  (rfl)

/-- The tensor functor whiskers morphisms on the left, under the identification of its values with
tensor products. -/
@[simp]
theorem tensorFunctor_obj_map (X : Model P) {Y Y' : Model P} (g : Y ⟶ Y') :
    ((tensorFunctor P).obj X).map g = eqToHom (tensorFunctor_obj_obj P X Y) ≫ X ◁ g ≫
      eqToHom (tensorFunctor_obj_obj P X Y').symm := by
  -- Both `eqToHom` are identities, since the values of the tensor functor are tensor products by
  -- definition.
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact id_tensorHom X g

/-- The tensor functor whiskers morphisms on the right, under the identification of its values with
tensor products. -/
@[simp]
theorem tensorFunctor_map_app {X X' : Model P} (f : X ⟶ X') (Y : Model P) :
    ((tensorFunctor P).map f).app Y = eqToHom (tensorFunctor_obj_obj P X Y) ≫ f ▷ Y ≫
      eqToHom (tensorFunctor_obj_obj P X' Y).symm := by
  -- Both `eqToHom` are identities, since the values of the tensor functor are tensor products by
  -- definition.
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact tensorHom_id f Y

variable {P} in
private theorem associator_naturality_left {X X' : Model P} (f : X ⟶ X') (Y Z : Model P) :
    (f ▷ Y) ▷ Z ≫ (α_ X' Y Z).hom = (α_ X Y Z).hom ≫ f ▷ (Y ⊗ Z) := by
  have h := associator_naturality f (𝟙 Y) (𝟙 Z)
  simp only [id_tensorHom_id] at h
  simpa only [tensorHom_id] using h

variable {P} in
private theorem associator_naturality_middle (X : Model P) {Y Y' : Model P} (g : Y ⟶ Y')
    (Z : Model P) :
    (X ◁ g) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ (g ▷ Z) := by
  simpa only [id_tensorHom, tensorHom_id] using associator_naturality (𝟙 X) g (𝟙 Z)

variable {P} in
private theorem associator_naturality_right (X Y : Model P) {Z Z' : Model P} (h : Z ⟶ Z') :
    (X ⊗ Y) ◁ h ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ (Y ◁ h) := by
  have h' := associator_naturality (𝟙 X) (𝟙 Y) h
  simp only [id_tensorHom_id] at h'
  simpa only [id_tensorHom] using h'

/-- The associator of the model of pre-F-symbols, as a natural isomorphism in three variables. It
need not satisfy the pentagon. -/
def associatorNatIso :
    bifunctorComp₁₂ (tensorFunctor P) (tensorFunctor P) ≅
      bifunctorComp₂₃ (tensorFunctor P) (tensorFunctor P) :=
  -- The maps of the two composite functors are whiskerings by definition.
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun Y ↦ NatIso.ofComponents (fun Z ↦ α_ X Y Z)
        fun h ↦ by exact associator_naturality_right X Y h)
      fun g ↦ by
        ext1
        ext1 Z
        exact associator_naturality_middle X g Z)
    fun f ↦ by
      ext1
      ext1 Y
      ext1
      ext1 Z
      exact associator_naturality_left f Y Z

/-- The components of `TauCeti.FSymbols.Model.associatorNatIso` are the associators of the model,
under the identification of the values of the tensor functor with tensor products. -/
@[simp]
theorem associatorNatIso_hom_app_app_app (X Y Z : Model P) :
    (((associatorNatIso P).hom.app X).app Y).app Z =
      eqToHom (by simp) ≫ (α_ X Y Z).hom ≫ eqToHom (by simp) :=
  -- Both `eqToHom` are identities, since the values of the tensor functor are tensor products by
  -- definition, and the component is `(α_ X Y Z).hom` by construction.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The components of the inverse of `TauCeti.FSymbols.Model.associatorNatIso` are the inverse
associators of the model, under the identification of the values of the tensor functor with tensor
products. -/
@[simp]
theorem associatorNatIso_inv_app_app_app (X Y Z : Model P) :
    (((associatorNatIso P).inv.app X).app Y).app Z =
      eqToHom (by simp) ≫ (α_ X Y Z).inv ≫ eqToHom (by simp) :=
  -- Both `eqToHom` are identities, since the values of the tensor functor are tensor products by
  -- definition, and the component is `(α_ X Y Z).inv` by construction.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {P}

/-- The pentagon equation for the tensor functor and the natural associator, in terms of the
whiskerings and the associators of the model. -/
private theorem pentagonAt_tensorFunctor_iff_associator (W X Y Z : Model P) :
    (tensorFunctor P).PentagonAt (associatorNatIso P) W X Y Z ↔
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  -- The values of the tensor functor are tensor products by definition, so its maps and the
  -- components of the associator can be compared with those of the model without `eqToHom`.
  have hl (A : Model P) {B B' : Model P} (g : B ⟶ B') : ((tensorFunctor P).obj A).map g = A ◁ g :=
    id_tensorHom A g
  have hr {A A' : Model P} (f : A ⟶ A') (B : Model P) : ((tensorFunctor P).map f).app B = f ▷ B :=
    tensorHom_id f B
  have hα (A B C : Model P) :
      (((associatorNatIso P).hom.app A).app B).app C = (α_ A B C).hom := rfl
  rw [Functor.pentagonAt_iff, hr, hl]
  simp only [Iso.app_hom, hα]
  -- What remains is `tensorFunctor_obj_obj` in the objects, which holds by definition.
  exact Iff.rfl

/-- The pentagon at four objects of the model, for its tensor functor and natural associator, is
equivalent to the pentagon equations of the F-matrices at the grades in which the four objects have
basis vectors. -/
theorem pentagonAt_tensorFunctor_iff (W X Y Z : Model P) :
    (tensorFunctor P).PentagonAt (associatorNatIso P) W X Y Z ↔
      ∀ A B C D, Nonempty (W.basis A) → Nonempty (X.basis B) → Nonempty (Y.basis C) →
        Nonempty (Z.basis D) → ∀ E, P.PentagonAt A B C D E :=
  (pentagonAt_tensorFunctor_iff_associator W X Y Z).trans (pentagon_iff W X Y Z)

/-- The pentagon at four simple objects of the model is the pentagon equation of the F-matrices at
the four labels, for every total. -/
theorem pentagonAt_tensorFunctor_simple_iff (a b c d : ι) :
    (tensorFunctor P).PentagonAt (associatorNatIso P) (simple P a) (simple P b) (simple P c)
        (simple P d) ↔ ∀ e, P.PentagonAt a b c d e := by
  rw [pentagonAt_tensorFunctor_iff]
  refine ⟨fun h ↦ h a b c d ⟨default⟩ ⟨default⟩ ⟨default⟩ ⟨default⟩, ?_⟩
  rintro h A B C D ⟨hA⟩ ⟨hB⟩ ⟨hC⟩ ⟨hD⟩
  rwa [eq_of_simple_basis hA, eq_of_simple_basis hB, eq_of_simple_basis hC, eq_of_simple_basis hD]

end FSymbols.Model

end TauCeti
