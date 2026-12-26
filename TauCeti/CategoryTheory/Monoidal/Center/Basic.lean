/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Basic identities for half-braidings

A half-braiding `b : HalfBraiding X` on an object `X` of a monoidal category `C` is a natural
family of isomorphisms `b.β U : X ⊗ U ≅ U ⊗ X`, monoidal in `U`. This file records consequences of
these axioms that Mathlib does not state: the component at the unit object is forced to be the
composite of the unitors, the inverse components are again monoidal and natural in `U`, and
contracting `U ⊗ X ⊗ V` against the unit does not depend on which way `X` is moved out. It also
gives basic facts about the Drinfeld centre: its forgetful functor is faithful, and its braiding is
computed by half-braidings.

## Main declarations

* `CategoryTheory.HalfBraiding.β_tensorUnit_hom` and
  `CategoryTheory.HalfBraiding.β_tensorUnit_inv`: a half-braiding at the unit is the composite of
  the unitors, and so is its inverse;
* `CategoryTheory.HalfBraiding.β_hom_comp_tensorHom_comp_leftUnitor_hom`: contracting both
  inputs of a half-braiding to the tensor unit removes the half-braiding;
* `CategoryTheory.HalfBraiding.monoidal_inv`: the inverse of a half-braiding at a tensor product,
  computed from the factors;
* `CategoryTheory.HalfBraiding.whiskerRight_comp_β_tensor`: a morphism that commutes with
  half-braidings at `U` and at `U'` does so at `U ⊗ U'`;
* `CategoryTheory.HalfBraiding.whiskerRight_comp_eq_of_tensorHom`: transport of a
  half-braiding along a morphism in its half-braided variable and an isomorphism in the other
  variable, expressed using their tensor product;
* `CategoryTheory.HalfBraiding.naturality_inv`: naturality of the inverse of a half-braiding;
* `CategoryTheory.HalfBraiding.inv_whiskerRight_comp_whiskerLeft`: for `g : U ⊗ V ⟶ 𝟙_ C`,
  contracting `U ⊗ X ⊗ V` with `g` after moving `X` to the left of `U` agrees with doing so after
  moving `X` to the right of `V`;
* `CategoryTheory.Center.instFaithfulForget`: the forgetful functor from the centre is faithful;
* `CategoryTheory.Center.mkIso`: an isomorphism in the centre from an isomorphism of underlying
  objects commuting with the half-braidings;
* `CategoryTheory.Center.braiding_hom_f'` and `CategoryTheory.Center.braiding_inv_f'`: the
  braiding of the centre is computed by the half-braiding of its first factor.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace HalfBraiding

variable {X : C} (b : HalfBraiding X)

/-- A half-braiding at the unit object is the composite of the unitors. -/
@[simp]
theorem β_tensorUnit_hom : (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h₁ := b.naturality (λ_ (𝟙_ C)).hom
  rw [b.monoidal] at h₁
  -- Cancel the invertible `(b.β (𝟙_ C)).hom` on the right of `h₁`.
  have h₂ : X ◁ (λ_ (𝟙_ C)).hom =
      (α_ _ _ _).inv ≫ (b.β (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ (λ_ _).hom := by
    rw [← cancel_mono (b.β (𝟙_ C)).hom, h₁]
    simp only [Category.assoc]
    monoidal
  have h₃ : ((b.β (𝟙_ C)).hom ≫ (λ_ X).hom) ▷ 𝟙_ C = (ρ_ X).hom ▷ 𝟙_ C := by
    rw [comp_whiskerRight, ← cancel_epi (α_ _ _ _).inv]
    calc
      _ = ((α_ _ _ _).inv ≫ (b.β (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ (λ_ _).hom) ≫
            (λ_ _).inv ≫ (α_ _ _ _).inv ≫ (λ_ X).hom ▷ 𝟙_ C := by monoidal
      _ = _ := by rw [← h₂]; monoidal
  rw [← cancel_mono (λ_ X).hom]
  simpa [whiskerRight_id] using congrArg (fun f ↦ (ρ_ _).inv ≫ f ≫ (ρ_ _).hom) h₃

/-- The inverse of a half-braiding at the unit object is the composite of the unitors. -/
@[simp]
theorem β_tensorUnit_inv : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv :=
  Iso.inv_ext (by simp)

/-- Contracting both inputs to the tensor unit removes the half-braiding. -/
theorem β_hom_comp_tensorHom_comp_leftUnitor_hom {U : C}
    (e : X ⟶ 𝟙_ C) (f : U ⟶ 𝟙_ C) :
    (b.β U).hom ≫ (f ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom =
      (e ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom := by
  calc
    _ = X ◁ f ≫ (ρ_ X).hom ≫ e := by
      rw [tensorHom_def, Category.assoc, ← b.naturality_assoc, b.β_tensorUnit_hom]
      simp
    _ = _ := by
      simp only [tensorHom_def', whiskerRight_id, Category.assoc]
      monoidal

/-- The inverse of a half-braiding at a tensor product, computed from the factors. -/
@[simp]
theorem monoidal_inv (U U' : C) :
    (b.β (U ⊗ U')).inv =
      (α_ _ _ _).hom ≫ U ◁ (b.β U').inv ≫ (α_ _ _ _).inv ≫ (b.β U).inv ▷ U' ≫
        (α_ _ _ _).hom := by
  apply Iso.inv_ext
  simp [b.monoidal]

/-- If a morphism commutes with half-braidings at `U` and at `U'`, then it does so at `U ⊗ U'`. -/
theorem whiskerRight_comp_β_tensor {X Y : C} (bX : HalfBraiding X) (bY : HalfBraiding Y) (f : X ⟶ Y)
    {U U' : C} (hU : f ▷ U ≫ (bY.β U).hom = (bX.β U).hom ≫ U ◁ f)
    (hU' : f ▷ U' ≫ (bY.β U').hom = (bX.β U').hom ≫ U' ◁ f) :
    f ▷ (U ⊗ U') ≫ (bY.β (U ⊗ U')).hom = (bX.β (U ⊗ U')).hom ≫ (U ⊗ U') ◁ f := by
  rw [bX.monoidal, bY.monoidal]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ U ≫ (bY.β U).hom) ▷ U' ⊗≫ U ◁ (bY.β U').hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (bX.β U).hom ▷ U' ⊗≫ U ◁ (f ▷ U' ≫ (bY.β U').hom) ⊗≫ 𝟙 _ := by
      rw [hU]; monoidal
    _ = _ := by rw [hU']; monoidal

/-- Transport a half-braiding along a morphism in its half-braided variable and an isomorphism
in the other variable, when compatibility is given as an equation between their tensor products. -/
theorem whiskerRight_comp_eq_of_tensorHom {A B X U : C} (b : HalfBraiding A)
    (f : A ⟶ X) (eU : B ≅ U) (γ : X ⊗ U ⟶ U ⊗ X)
    (h : (f ⊗ₘ eU.hom) ≫ γ = (b.β B).hom ≫ (eU.hom ⊗ₘ f)) :
    f ▷ U ≫ γ = (b.β U).hom ≫ U ◁ f := by
  have hβ : (b.β U).hom = A ◁ eU.inv ≫ (b.β B).hom ≫ eU.hom ▷ A := by
    rw [reassoc_of% b.naturality eU.inv, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  rw [hβ, Category.assoc, Category.assoc, ← tensorHom_def, ← h]
  simp [tensorHom_def']

/-- Naturality of the inverse of a half-braiding. -/
@[reassoc (attr := simp)]
theorem naturality_inv {U U' : C} (f : U ⟶ U') :
    f ▷ X ≫ (b.β U').inv = (b.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality, Iso.inv_hom_id_assoc]

/-- For `g : U ⊗ V ⟶ 𝟙_ C`, moving `X` from the right of `U` to its left with the inverse
half-braiding and then contracting `U ⊗ V` with `g` is the same as moving `X` from the left of `V`
to its right with the half-braiding and then contracting with `g`. -/
theorem inv_whiskerRight_comp_whiskerLeft {U V : C} (g : U ⊗ V ⟶ 𝟙_ C) :
    (b.β U).inv ▷ V ⊗≫ X ◁ g ⊗≫ 𝟙 X = 𝟙 _ ⊗≫ U ◁ (b.β V).hom ⊗≫ g ▷ X ⊗≫ 𝟙 X := by
  have h := b.naturality g
  rw [b.monoidal, β_tensorUnit_hom] at h
  calc
    _ = (b.β U).inv ▷ V ⊗≫ (X ◁ g ≫ (ρ_ X).hom ≫ (λ_ X).inv) ⊗≫ 𝟙 X := by monoidal
    _ = (b.β U).inv ▷ V ⊗≫ (b.β U).hom ▷ V ⊗≫ U ◁ (b.β V).hom ⊗≫ g ▷ X ⊗≫ 𝟙 X := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ ((b.β U).inv ▷ V ≫ (b.β U).hom ▷ V) ⊗≫ U ◁ (b.β V).hom ⊗≫ g ▷ X ⊗≫ 𝟙 X := by
      monoidal
    _ = _ := by rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]; monoidal

end HalfBraiding

namespace Center

/-- The forgetful functor from the centre is faithful: a morphism of the centre is determined by
its underlying morphism. -/
instance instFaithfulForget : (forget C).Faithful where
  map_injective h := ext _ _ h

/-- Construct an isomorphism in the Drinfeld centre from an isomorphism of underlying objects
commuting with the half-braidings. Unlike `CategoryTheory.Center.isoMk`, whose inverse has
underlying morphism `inv f.f`, the inverse here has underlying morphism `e.inv`. -/
@[expose, simps]
def mkIso {X Y : Center C} (e : X.1 ≅ Y.1)
    (comm : ∀ U, e.hom ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ e.hom) : X ≅ Y where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, fun U ↦ (CommSq.horiz_inv (f := whiskerRightIso e U) (i := whiskerLeftIso U e)
    ⟨comm U⟩).w⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

/-- The braiding of the centre has underlying morphism the half-braiding of its first factor.
Mathlib's `CategoryTheory.Center.braiding_hom_f` states this for the auxiliary definition
`CategoryTheory.Center.braiding`; this form is stated for the braiding `β_` of the braided
category `Center C`, so that `simp` applies to it. -/
@[simp]
theorem braiding_hom_f' (X Y : Center C) : (β_ X Y).hom.f = (X.2.β Y.1).hom :=
  braiding_hom_f X Y

/-- The inverse braiding of the centre has underlying morphism the inverse half-braiding of its
first factor. -/
@[simp]
theorem braiding_inv_f' (X Y : Center C) : (β_ X Y).inv.f = (X.2.β Y.1).inv :=
  braiding_inv_f X Y

end Center

end CategoryTheory
