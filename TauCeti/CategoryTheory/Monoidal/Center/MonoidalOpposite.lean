/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The Drinfeld centre of the monoidal opposite

A half-braiding `b` on `X : C` gives a half-braiding `b.mop` on `mop X` in the monoidal opposite
`Cᴹᵒᵖ`: at `mop U` it is the inverse half-braiding `U ⊗ X ≅ X ⊗ U`, read in `Cᴹᵒᵖ`
(`CategoryTheory.HalfBraiding.mop`), with the inverse construction
`CategoryTheory.HalfBraiding.unmop`. This gives an equivalence
`CategoryTheory.Center.mopEquivalence : Center C ≌ Center Cᴹᵒᵖ` with identity unit and counit
on underlying objects.

The functor `CategoryTheory.Center.toMop` is monoidal. Since `toMop Z ⊗ toMop Z'` is
`toMop (Z' ⊗ Z)` (`CategoryTheory.Center.toMop_tensor_β_hom`), its tensorator is the image of the
inverse braiding `Z' ⊗ Z ≅ Z ⊗ Z'` of the centre (`CategoryTheory.Center.invBraidingIso`, built
with `Center.mkIso` from the inverse half-braiding). It is braided for the *reverse* braiding of
`Center Cᴹᵒᵖ` (`CategoryTheory.Center.toMop_μ_comp_map_braiding`), and the braiding condition for
the ordinary braiding holds at `Z, Z'` exactly when the double braiding of `Z'` and `Z` is the
identity (`CategoryTheory.Center.toMop_μ_comp_map_braiding_eq_iff`).

## Main declarations

* `CategoryTheory.HalfBraiding.mop` and `CategoryTheory.HalfBraiding.unmop`;
* `CategoryTheory.Center.toMop`, `CategoryTheory.Center.fromMop` and
  `CategoryTheory.Center.mopEquivalence`;
* `CategoryTheory.Center.toMopCoreMonoidal`: the monoidal structure of `toMop`;
* `CategoryTheory.Center.toMop_μ_comp_map_braiding` and
  `CategoryTheory.Center.toMop_μ_comp_map_braiding_eq_iff`: compatibility with the reverse
  braiding, and the obstruction for the ordinary braiding.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace CategoryTheory.HalfBraiding

variable {C : Type*} [Category C] [MonoidalCategory C] {X : C}

/-- A half-braiding on `X` gives one on `mop X` in the monoidal opposite: at `mop U` it is the
inverse half-braiding `U ⊗ X ≅ X ⊗ U`, read in `Cᴹᵒᵖ`. -/
def mop (b : HalfBraiding X) : HalfBraiding (MonoidalOpposite.mop X) where
  β U := (b.β U.unmop).symm.mop
  monoidal U U' := by
    apply Quiver.Hom.unmop_inj
    simp [b.monoidal_inv]
  naturality {U U'} f := by
    apply Quiver.Hom.unmop_inj
    simp

/-- A half-braiding on `Y : Cᴹᵒᵖ` gives one on `Y.unmop`: at `U` it is the inverse of the
half-braiding at `mop U`, read in `C`. -/
def unmop {Y : Cᴹᵒᵖ} (b : HalfBraiding Y) : HalfBraiding Y.unmop where
  β U := ((unmopFunctor C).mapIso (b.β (MonoidalOpposite.mop U))).symm
  monoidal U U' := by
    apply Quiver.Hom.mop_inj
    simp
  naturality {U U'} f := by
    apply Quiver.Hom.mop_inj
    simp

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

variable {C : Type*} [Category C] [MonoidalCategory C]

variable (C) in
/-- The Drinfeld centre of `C` to that of its monoidal opposite. -/
def toMop : Center C ⥤ Center Cᴹᵒᵖ where
  obj Z := ⟨MonoidalOpposite.mop Z.1, Z.2.mop⟩
  map {Z Z'} f := ⟨f.f.mop, fun U ↦ by
    apply Quiver.Hom.unmop_inj
    have h := f.comm U.unmop
    simp only [HalfBraiding.mop, unmop_tensorObj, Functor.mapIso_symm, Iso.symm_hom,
      Functor.mapIso_inv, mopFunctor_map, unmop_comp, unmop_whiskerRight, Quiver.Hom.unmop_mop,
      unmop_whiskerLeft]
    exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 h.symm).trans (Category.assoc _ _ _).symm)⟩

/-- The half-braiding of `toMop Z ⊗ toMop Z'` is that of `toMop (Z' ⊗ Z)`. -/
theorem toMop_tensor_β_hom (Z Z' : Center C) (U : Cᴹᵒᵖ) :
    (((toMop C).obj Z ⊗ (toMop C).obj Z').2.β U).hom = (((toMop C).obj (Z' ⊗ Z)).2.β U).hom := by
  erw [Center.tensor_β]
  change _ = ((Z' ⊗ Z).2.β U.unmop).inv.mop
  erw [Center.tensor_β]
  apply Quiver.Hom.unmop_inj
  simp [toMop, HalfBraiding.mop]
  rfl

variable (C) in
/-- The Drinfeld centre of `Cᴹᵒᵖ` to that of `C`. -/
def fromMop : Center Cᴹᵒᵖ ⥤ Center C where
  obj Y := ⟨Y.1.unmop, Y.2.unmop⟩
  map {Y Y'} f := ⟨f.f.unmop, fun U ↦ by
    apply Quiver.Hom.mop_inj
    have h := f.comm (MonoidalOpposite.mop U)
    simp only [HalfBraiding.unmop, mop_tensorObj, mop_unmop, Iso.symm_hom, Functor.mapIso_inv,
      unmopFunctor_map, mop_comp, mop_whiskerRight, Quiver.Hom.mop_unmop, mop_whiskerLeft]
    exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 h.symm).trans (Category.assoc _ _ _).symm)⟩

/-- `fromMop` after `toMop` is the identity, by the identity of underlying objects. -/
def toMopCompFromMopIso : toMop C ⋙ fromMop C ≅ 𝟭 (Center C) :=
  NatIso.ofComponents (fun Z ↦ mkIso (Iso.refl _) fun U ↦
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
      (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)) fun f ↦ by
      ext; exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `toMop` after `fromMop` is the identity, by the identity of underlying objects. -/
def fromMopCompToMopIso : fromMop C ⋙ toMop C ≅ 𝟭 (Center Cᴹᵒᵖ) :=
  NatIso.ofComponents (fun Y ↦ mkIso (Iso.refl _) fun U ↦
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
      (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)) fun f ↦ by
      ext; exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The Drinfeld centres of `C` and of its monoidal opposite are equivalent. -/
def mopEquivalence : Center C ≌ Center Cᴹᵒᵖ :=
  CategoryTheory.Equivalence.mk (toMop C) (fromMop C) (toMopCompFromMopIso (C := C)).symm
    (fromMopCompToMopIso (C := C))

noncomputable section

/-- The inverse braiding `Z' ⊗ Z ≅ Z ⊗ Z'` of the centre, with underlying isomorphism the inverse
half-braiding of `Z` at `Z'.1`. -/
def invBraidingIso (Z Z' : Center C) : Z' ⊗ Z ≅ Z ⊗ Z' :=
  mkIso (Z.2.β Z'.1).symm fun U ↦ by
    have h := (β_ Z Z').inv.comm U
    have e : (β_ Z Z').inv.f = (Z.2.β Z'.1).inv := braiding_inv_f' Z Z'
    exact (congrArg (fun g ↦ g ▷ U ≫ _) e).symm.trans (h.trans (congrArg (fun g ↦ _ ≫ U ◁ g) e))

/-- The tensorator of `toMop`: `toMop Z ⊗ toMop Z'` is `toMop (Z' ⊗ Z)`, followed by the image of
the inverse braiding `Z' ⊗ Z ⟶ Z ⊗ Z'` of the centre. -/
def toMopμIso (Z Z' : Center C) : (toMop C).obj Z ⊗ (toMop C).obj Z' ≅ (toMop C).obj (Z ⊗ Z') :=
  mkIso (Y := (toMop C).obj (Z' ⊗ Z)) (Iso.refl _) (fun U ↦
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
      (toMop_tensor_β_hom Z Z' U).symm.trans <| (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)) ≪≫
    (toMop C).mapIso (invBraidingIso Z Z')

/-- The underlying morphism of the tensorator of `toMop`, read in `C`. -/
theorem toMopμIso_hom_f_unmop (Z Z' : Center C) :
    (toMopμIso Z Z').hom.f.unmop = 𝟙 _ ≫ (Z.2.β Z'.1).inv := rfl

/-- The monoidal structure of `toMop`, with tensorator the inverse braiding of the centre. -/
def toMopCoreMonoidal : (toMop C).CoreMonoidal where
  εIso := mkIso (Iso.refl _) fun U ↦ by
    apply Quiver.Hom.unmop_inj
    exact (show U.unmop ◁ 𝟙 (𝟙_ C) ≫ ((ρ_ U.unmop).hom ≫ (λ_ U.unmop).inv) =
      ((ρ_ U.unmop).hom ≫ (λ_ U.unmop).inv) ≫ 𝟙 (𝟙_ C) ▷ U.unmop by simp)
  μIso := toMopμIso
  μIso_hom_natural_left {X Y} f Z'' := by
    ext
    apply Quiver.Hom.unmop_inj
    have h := f.comm Z''.1
    exact (show Z''.1 ◁ f.f ≫ 𝟙 _ ≫ (Y.2.β Z''.1).inv =
      (𝟙 _ ≫ (X.2.β Z''.1).inv) ≫ f.f ▷ Z''.1 by
        simp only [Category.id_comp]
        exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 h.symm).trans
          (Category.assoc _ _ _).symm))
  μIso_hom_natural_right {X Y} Z'' f := by
    ext
    apply Quiver.Hom.unmop_inj
    exact (show f.f ▷ Z''.1 ≫ 𝟙 _ ≫ (Z''.2.β Y.1).inv =
      (𝟙 _ ≫ (Z''.2.β X.1).inv) ≫ Z''.1 ◁ f.f by
        simp)
  associativity X Y Z := by
    ext
    apply Quiver.Hom.unmop_inj
    exact (show Z.1 ◁ (𝟙 _ ≫ (X.2.β Y.1).inv) ≫ (𝟙 _ ≫ ((X ⊗ Y).2.β Z.1).inv) ≫
        (α_ X.1 Y.1 Z.1).hom =
      (α_ Z.1 Y.1 X.1).inv ≫ (𝟙 _ ≫ (Y.2.β Z.1).inv) ▷ X.1 ≫ 𝟙 _ ≫ (X.2.β (Y.1 ⊗ Z.1)).inv by
        simp only [Category.id_comp]
        rw [X.2.naturality_inv]
        simp [HalfBraiding.monoidal_inv])
  left_unitality X := by
    ext
    apply Quiver.Hom.unmop_inj
    exact (show (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫ (𝟙 _ ≫ ((ρ_ X.1).hom ≫ (λ_ X.1).inv)) ≫
      (λ_ X.1).hom by simp)
  right_unitality X := by
    ext
    apply Quiver.Hom.unmop_inj
    have h : (X.2.β (𝟙_ C)).inv = (λ_ X.1).hom ≫ (ρ_ X.1).inv := by
      rw [← cancel_epi (X.2.β (𝟙_ C)).hom, Iso.hom_inv_id, X.2.β_tensorUnit_hom]
      simp
    exact (show (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫ (𝟙 _ ≫ (X.2.β (𝟙_ C)).inv) ≫ (ρ_ X.1).hom by
      rw [h]; simp)

/-- `toMop` is monoidal. -/
noncomputable instance : (toMop C).Monoidal := toMopCoreMonoidal.toMonoidal

open Functor.LaxMonoidal in
/-- `toMop` is braided for the reverse braiding of the centre of `Cᴹᵒᵖ`: it sends the braiding of
`Center C` to the inverse braiding of `Center Cᴹᵒᵖ`. -/
theorem toMop_μ_comp_map_braiding (Z Z' : Center C) :
    μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom =
      (β_ ((toMop C).obj Z') ((toMop C).obj Z)).inv ≫ μ (toMop C) Z' Z := by
  ext
  have e := braiding_inv_f' ((toMop C).obj Z') ((toMop C).obj Z)
  apply Quiver.Hom.unmop_inj
  change (𝟙 _ ≫ (Z.2.β Z'.1).inv) ≫ (Z.2.β Z'.1).hom =
    ((β_ ((toMop C).obj Z') ((toMop C).obj Z)).inv.f).unmop ≫ 𝟙 _ ≫ (Z'.2.β Z.1).inv
  rw [e]
  exact (show (𝟙 _ ≫ (Z.2.β Z'.1).inv) ≫ (Z.2.β Z'.1).hom =
    (Z'.2.β Z.1).hom ≫ 𝟙 _ ≫ (Z'.2.β Z.1).inv by simp)

omit [MonoidalCategory C] in
/-- Two composable isomorphisms compose to the identity exactly when the composite of their inverses
in the other order does. -/
theorem id_eq_inv_comp_inv_iff {A B : C} (a : A ≅ B) (b : B ≅ A) :
    𝟙 A = b.inv ≫ 𝟙 B ≫ a.inv ↔ a.hom ≫ b.hom = 𝟙 A := by
  rw [Category.id_comp]
  constructor
  · intro h
    rw [← cancel_mono b.inv, ← cancel_mono a.inv]
    simp [← h]
  · intro h
    simpa using (congrArg (fun g ↦ b.inv ≫ a.inv ≫ g) h)

open Functor.LaxMonoidal in
/-- For the ordinary braiding of the centre of `Cᴹᵒᵖ`, the braiding condition of `toMop` at `Z, Z'`
holds exactly when the double braiding of `Z'` and `Z` in the centre is trivial. -/
theorem toMop_μ_comp_map_braiding_eq_iff (Z Z' : Center C) :
    μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom =
        (β_ ((toMop C).obj Z) ((toMop C).obj Z')).hom ≫ μ (toMop C) Z' Z ↔
      (Z'.2.β Z.1).hom ≫ (Z.2.β Z'.1).hom = 𝟙 _ := by
  have key : (μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom).f.unmop = 𝟙 _ ∧
      ((β_ ((toMop C).obj Z) ((toMop C).obj Z')).hom ≫ μ (toMop C) Z' Z).f.unmop =
        (Z.2.β Z'.1).inv ≫ 𝟙 _ ≫ (Z'.2.β Z.1).inv :=
    ⟨by
      change (𝟙 _ ≫ (Z.2.β Z'.1).inv) ≫ (Z.2.β Z'.1).hom = 𝟙 _
      simp, rfl⟩
  constructor
  · intro h
    have h' := congrArg (fun g ↦ g.f.unmop) h
    exact (id_eq_inv_comp_inv_iff (Z'.2.β Z.1) (Z.2.β Z'.1)).1 (key.1.symm.trans (h'.trans key.2))
  · intro h
    ext
    apply Quiver.Hom.unmop_inj
    exact key.1.trans (((id_eq_inv_comp_inv_iff (Z'.2.β Z.1) (Z.2.β Z'.1)).2 h).trans key.2.symm)

end

end CategoryTheory.Center

end
