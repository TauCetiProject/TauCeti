/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Basic identities for half-braidings

A half-braiding `b : HalfBraiding X` on an object `X` of a monoidal category `C` is a natural
family of isomorphisms `b.β U : X ⊗ U ≅ U ⊗ X`, monoidal in `U`. This file records consequences of
these axioms that Mathlib does not state: the component at the unit object is forced to be the
composite of the unitors, the inverse components are again monoidal and natural in `U`, and
contracting `U ⊗ X ⊗ V` against the unit does not depend on which way `X` is moved out. It also
gives basic facts about the Drinfeld centre: its forgetful functor is faithful, and its braiding is
computed by half-braidings, and two of its objects are equal when their underlying objects are equal
compatibly with the half-braidings.

The basic constructions also transport half-braidings along an isomorphism and pull them back
along a fully faithful monoidal functor. Commutation can be checked on an essentially surjective
family of objects or reflected along a faithful monoidal functor.

## Main declarations

* `CategoryTheory.HalfBraiding.ofIso` and `CategoryTheory.HalfBraiding.comap`: transport and
  pullback of half-braidings;
* `CategoryTheory.HalfBraiding.comm_of_essSurj` and `CategoryTheory.HalfBraiding.comm_of_map_comm`:
  verify commutation on an image or reflect it through a faithful monoidal functor;
* `CategoryTheory.HalfBraiding.β_tensorUnit_hom` and
  `CategoryTheory.HalfBraiding.β_tensorUnit_inv`: a half-braiding at the unit is the composite of
  the unitors, and so is its inverse;
* `CategoryTheory.HalfBraiding.β_hom_comp_tensorHom_comp_leftUnitor_hom`: contracting both
  inputs of a half-braiding to the tensor unit removes the half-braiding;
* `CategoryTheory.HalfBraiding.monoidal_inv`: the inverse of a half-braiding at a tensor product,
  computed from the factors;
* `CategoryTheory.HalfBraiding.whiskerRight_comp_β_tensor`: a morphism that commutes with
  half-braidings at `U` and at `U'` does so at `U ⊗ U'`;
* `CategoryTheory.HalfBraiding.naturality_inv`: naturality of the inverse of a half-braiding;
* `CategoryTheory.HalfBraiding.inv_whiskerRight_comp_whiskerLeft`: for `g : U ⊗ V ⟶ 𝟙_ C`,
  contracting `U ⊗ X ⊗ V` with `g` after moving `X` to the left of `U` agrees with doing so after
  moving `X` to the right of `V`;
* `CategoryTheory.Center.instFaithfulForget`: the forgetful functor from the centre is faithful;
* `CategoryTheory.Center.obj_ext`: two objects of the centre are equal when their underlying
  objects are equal compatibly with the half-braidings;
* `CategoryTheory.Center.obj_eq_of_ofIso_β_hom_eq`: two objects of the centre over a common
  object are equal when their half-braidings transported to it agree;
* `CategoryTheory.Center.mkIso`: an isomorphism in the centre from an isomorphism of underlying
  objects commuting with the half-braidings;
* `CategoryTheory.Center.braiding_hom_f'` and `CategoryTheory.Center.braiding_inv_f'`: the
  braiding of the centre is computed by the half-braiding of its first factor.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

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

namespace HalfBraiding

section
variable {D : Type*} [Category D] [MonoidalCategory D]
/-- The half-braiding on `Y` transported from a half-braiding on `Y'` along `i : Y ≅ Y'`. -/
def ofIso {Y Y' : D} (i : Y ≅ Y') (c : HalfBraiding Y') : HalfBraiding Y where
  β V := whiskerRightIso i V ≪≫ c.β V ≪≫ whiskerLeftIso V i.symm
  monoidal V W := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, c.monoidal]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [associator_inv_naturality_left_assoc, ← associator_inv_naturality_right,
      associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc V (i.inv ▷ W) (i.hom ▷ W),
      ← comp_whiskerRight i.inv i.hom W, Iso.inv_hom_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  naturality f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [whisker_exchange_assoc, c.naturality_assoc, whisker_exchange]

/-- The forward component of a half-braiding transported along an isomorphism. -/
@[simp]
lemma ofIso_β_hom {Y Y' : D} (i : Y ≅ Y') (c : HalfBraiding Y') (V : D) :
    ((ofIso i c).β V).hom = i.hom ▷ V ≫ (c.β V).hom ≫ V ◁ i.inv := (rfl)

/-- The inverse component of a half-braiding transported along an isomorphism. -/
@[simp]
lemma ofIso_β_inv {Y Y' : D} (i : Y ≅ Y') (c : HalfBraiding Y') (V : D) :
    ((ofIso i c).β V).inv = V ◁ i.hom ≫ (c.β V).inv ≫ i.inv ▷ V := by
  simp [ofIso, Category.assoc]

/-- The isomorphism `i` commutes with the transported half-braiding `ofIso i c` and with `c`. -/
lemma ofIso_comm {Y Y' : D} (i : Y ≅ Y') (c : HalfBraiding Y') (V : D) :
    i.hom ▷ V ≫ (c.β V).hom = ((ofIso i c).β V).hom ≫ V ◁ i.hom := by
  simp

end

section
variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]
/-- The half-braiding on `A` whose image under a fully faithful monoidal functor `F` is a given
half-braiding on `F.obj A`, conjugated by the tensorators of `F`. -/
noncomputable def comap {A : C} (c : HalfBraiding (F.obj A)) : HalfBraiding A where
  β U := F.preimageIso ((Functor.Monoidal.μIso F A U).symm ≪≫ c.β (F.obj U) ≪≫
    Functor.Monoidal.μIso F U A)
  monoidal U U' := by
    apply F.map_injective
    simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Functor.map_comp,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.whiskerRight_μ_δ_assoc,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    rw [← c.monoidal_assoc, ← c.naturality_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc]
  naturality {U U'} f := by
    apply F.map_injective
    simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Functor.map_comp,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
    rw [c.naturality_assoc]

/-- The image of `comap F c` under `F`. -/
@[simp]
lemma map_comap_β_hom {A : C} (c : HalfBraiding (F.obj A)) (U : C) :
    F.map ((comap F c).β U).hom = δ F A U ≫ (c.β (F.obj U)).hom ≫ μ F U A := by
  simp [comap]

/-- The image of the inverse component of `comap F c`. -/
@[simp]
lemma map_comap_β_inv {A : C} (c : HalfBraiding (F.obj A)) (U : C) :
    F.map ((comap F c).β U).inv = δ F U A ≫ (c.β (F.obj U)).inv ≫ μ F A U := by
  simp [comap, Category.assoc]

end

section
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory D]

/-- A morphism commutes with two half-braidings as soon as it does so on the image of an
essentially surjective functor. -/
theorem comm_of_essSurj {Y Y' : D} (b : HalfBraiding Y) (b' : HalfBraiding Y') (g : Y ⟶ Y')
    (F : C ⥤ D) [F.EssSurj] (h : ∀ U, g ▷ F.obj U ≫ (b'.β (F.obj U)).hom =
      (b.β (F.obj U)).hom ≫ F.obj U ◁ g) (V : D) :
    g ▷ V ≫ (b'.β V).hom = (b.β V).hom ≫ V ◁ g := by
  let i := F.objObjPreimageIso V
  rw [← cancel_epi (Y ◁ i.hom), whisker_exchange_assoc, b'.naturality, reassoc_of% (h _),
    b.naturality_assoc, whisker_exchange]
/-- Half-braidings agreeing on the image of an essentially surjective functor agree. -/
theorem β_hom_eq_of_essSurj {Y : D} (b b' : HalfBraiding Y) (F : C ⥤ D) [F.EssSurj]
    (h : ∀ U, (b.β (F.obj U)).hom = (b'.β (F.obj U)).hom) (V : D) :
    (b.β V).hom = (b'.β V).hom := by
  simpa using comm_of_essSurj b' b (𝟙 Y) F (fun U ↦ by simpa using h U) V
end

section
variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]

/-- A morphism `f` commutes with half-braidings at `U` as soon as `F.map f` commutes with
their images, conjugated by the tensorators. -/
theorem comm_of_map_comm {F : C ⥤ D} [F.Monoidal] [F.Faithful]
    {A B : C} (bA : HalfBraiding A) (bB : HalfBraiding B) (f : A ⟶ B)
    (U : C)
    (h : F.map f ▷ F.obj U ≫
        (μ F B U ≫ F.map (bB.β U).hom ≫ δ F U B) =
      (μ F A U ≫ F.map (bA.β U).hom ≫ δ F U A) ≫
        F.obj U ◁ F.map f) :
    f ▷ U ≫ (bB.β U).hom = (bA.β U).hom ≫ U ◁ f := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, ← cancel_epi (μ F A U)]
  have h' := h =≫ μ F U B
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id] at h'
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  exact h'

/-- The components of a monoidal natural isomorphism `F ≅ G` commute with the
half-braidings at objects `F.obj U`, given the image formula for the target. -/
theorem whiskerRight_app_comp_β_hom {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (φ : F ≅ G) [NatTrans.IsMonoidal φ.hom] {A : C}
    (b : HalfBraiding A) (c : HalfBraiding (G.obj A)) (U : C)
    (hc : (c.β (G.obj U)).hom = μ G A U ≫ G.map (b.β U).hom ≫ δ G U A) :
    φ.hom.app A ▷ F.obj U ≫ (c.β (F.obj U)).hom =
      (μ F A U ≫ F.map (b.β U).hom ≫ δ F U A) ≫
        F.obj U ◁ φ.hom.app A := by
  have hn := c.naturality (φ.hom.app U)
  have hμ := NatTrans.IsMonoidal.tensor (τ := φ.hom) A U
  rw [← cancel_mono (φ.hom.app U ▷ G.obj A), Category.assoc, ← hn, hc,
    ← tensorHom_def_assoc, ← reassoc_of% hμ, ← φ.hom.naturality_assoc,
    ← NatTrans.IsMonoidal.δ_comp_tensorHom_app φ.hom U A]
  simp only [Category.assoc, ← tensorHom_def']

end

end HalfBraiding

namespace Center

namespace Hom

/-- A morphism in the Drinfeld centre commutes with the inverses of the half-braidings. -/
@[reassoc (attr := simp)]
theorem comm_inv {X Y : Center C} (f : X ⟶ Y) (U : C) :
    U ◁ f.f ≫ (Y.2.β U).inv = (X.2.β U).inv ≫ f.f ▷ U := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, f.comm]

end Hom

/-- The forgetful functor from the centre is faithful: a morphism of the centre is determined by
its underlying morphism. -/
instance instFaithfulForget : (forget C).Faithful where
  map_injective h := ext _ _ h

/-- Two objects of the centre are equal when their underlying objects are equal and the
identification `eqToHom h` of the underlying objects commutes with their half-braidings. -/
theorem obj_ext {X Y : Center C} (h : X.1 = Y.1)
    (hβ : ∀ U, eqToHom h ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ eqToHom h) : X = Y := by
  obtain ⟨X, a⟩ := X
  obtain ⟨Y, b⟩ := Y
  dsimp only at h
  subst h
  have hab : a.β = b.β := funext fun U ↦ Iso.ext (by simpa using (hβ U).symm)
  cases a
  cases b
  cases hab
  rfl

/-- Two objects of the centre lying over a common object `X` are equal when their half-braidings,
transported to `X` along the identifications of their underlying objects with `X`, agree. -/
theorem obj_eq_of_ofIso_β_hom_eq {A B : Center C} {X : C} (hA : A.1 = X) (hB : B.1 = X)
    (h : ∀ U, ((HalfBraiding.ofIso (eqToIso hA.symm) A.2).β U).hom =
      ((HalfBraiding.ofIso (eqToIso hB.symm) B.2).β U).hom) :
    A = B := by
  obtain ⟨A, a⟩ := A
  obtain ⟨B, b⟩ := B
  dsimp only at hA hB h
  subst hA hB
  exact obj_ext rfl fun U ↦ by simpa using (h U).symm

-- These lemmas state identity-component equations in `C`. They apply by `exact` to centre-level
-- goals because the centre objects and identity tensorators agree with those of `C` only after
-- unfolding their wrappers; `simp` does not see through those wrappers.

/-- An identity commutes with equal components of half-braidings. -/
lemma id_whiskerRight_comp_eq {X U : C} {f g : X ⊗ U ⟶ U ⊗ X} (h : f = g) :
    𝟙 X ▷ U ≫ f = g ≫ U ◁ 𝟙 X := by
  simp [h]

/-- The associativity equation for identity tensorator components. -/
lemma id_associativity (X Y Z : C) :
    𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ := by
  simp

/-- The left unit equation for identity unit and tensorator components. -/
lemma id_left_unitality (X : C) : (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom := by
  simp

/-- The right unit equation for identity unit and tensorator components. -/
lemma id_right_unitality (X : C) : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom := by
  simp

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
