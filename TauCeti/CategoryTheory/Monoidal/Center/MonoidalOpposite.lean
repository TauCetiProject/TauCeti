/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite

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
inverse braiding `(β_ Z Z').symm : Z' ⊗ Z ≅ Z ⊗ Z'` of the centre. It is braided for the *reverse*
braiding of `Center Cᴹᵒᵖ` (`CategoryTheory.Center.toMop_μ_comp_map_braiding`), and the braiding
condition for the ordinary braiding holds at `Z, Z'` exactly when the double braiding of `Z'` and
`Z` is the identity (`CategoryTheory.Center.toMop_μ_comp_map_braiding_eq_iff`).

## Main declarations

* `CategoryTheory.HalfBraiding.mop` and `CategoryTheory.HalfBraiding.unmop`;
* `CategoryTheory.Center.toMop`, `CategoryTheory.Center.fromMop` and
  `CategoryTheory.Center.mopEquivalence`;
* `CategoryTheory.Center.toMopCoreMonoidal`: the monoidal structure of `toMop`;
* `CategoryTheory.Center.toMop_μ_comp_map_braiding` and
  `CategoryTheory.Center.toMop_μ_comp_map_braiding_eq_iff`: compatibility with the reverse
  braiding, and the obstruction for the ordinary braiding.
-/

public section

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

/-- The hom component of the half-braiding on the monoidal opposite. -/
@[simp] theorem mop_β_hom (b : HalfBraiding X) (U : Cᴹᵒᵖ) :
    ((mop b).β U).hom = (b.β U.unmop).inv.mop := (rfl)

/-- The inverse component of the half-braiding on the monoidal opposite. -/
@[simp] theorem mop_β_inv (b : HalfBraiding X) (U : Cᴹᵒᵖ) :
    ((mop b).β U).inv = (b.β U.unmop).hom.mop := (rfl)

/-- The hom component of a half-braiding transported out of the monoidal opposite. -/
@[simp] theorem unmop_β_hom {Y : Cᴹᵒᵖ} (b : HalfBraiding Y) (U : C) :
    ((unmop b).β U).hom = (b.β (MonoidalOpposite.mop U)).inv.unmop := (rfl)

/-- The inverse component of a half-braiding transported out of the monoidal opposite. -/
@[simp] theorem unmop_β_inv {Y : Cᴹᵒᵖ} (b : HalfBraiding Y) (U : C) :
    ((unmop b).β U).inv = (b.β (MonoidalOpposite.mop U)).hom.unmop := (rfl)

/-- Transporting a half-braiding to the monoidal opposite and back gives the original. -/
@[simp] theorem unmop_mop (b : HalfBraiding X) : b.mop.unmop = b := by
  ext U
  simp

/-- Transporting a half-braiding out of the monoidal opposite and back gives the original. -/
@[simp] theorem mop_unmop {Y : Cᴹᵒᵖ} (b : HalfBraiding Y) : b.unmop.mop = b := by
  ext U
  simp

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

variable {C : Type*} [Category C] [MonoidalCategory C]

variable (C) in
/-- The Drinfeld centre of `C` to that of its monoidal opposite. -/
@[expose] def toMop : Center C ⥤ Center Cᴹᵒᵖ where
  obj Z := ⟨MonoidalOpposite.mop Z.1, Z.2.mop⟩
  map {Z Z'} f := ⟨f.f.mop, fun U ↦ by
    apply Quiver.Hom.unmop_inj
    simp only [HalfBraiding.mop, unmop_tensorObj, Functor.mapIso_symm, Iso.symm_hom,
      Functor.mapIso_inv, mopFunctor_map, unmop_comp, unmop_whiskerRight, Quiver.Hom.unmop_mop,
      unmop_whiskerLeft]
    exact f.comm_inv U.unmop⟩

/-- The underlying object of `toMop.obj Z`. -/
@[simp] theorem toMop_obj_fst (Z : Center C) :
    ((toMop C).obj Z).1 = MonoidalOpposite.mop Z.1 := rfl

/-- The hom component of the half-braiding of `toMop.obj Z`. -/
@[simp] theorem toMop_obj_β_hom (Z : Center C) (U : Cᴹᵒᵖ) :
    (((toMop C).obj Z).2.β U).hom = (Z.2.β U.unmop).inv.mop := (rfl)

/-- The inverse component of the half-braiding of `toMop.obj Z`. -/
@[simp] theorem toMop_obj_β_inv (Z : Center C) (U : Cᴹᵒᵖ) :
    (((toMop C).obj Z).2.β U).inv = (Z.2.β U.unmop).hom.mop := (rfl)

/-- The underlying morphism of `toMop.map f`. -/
@[simp] theorem toMop_map_f {Z Z' : Center C} (f : Z ⟶ Z') :
    ((toMop C).map f).f = f.f.mop := rfl

/-- The half-braiding of `toMop Z ⊗ toMop Z'` is that of `toMop (Z' ⊗ Z)`. -/
theorem toMop_tensor_β_hom (Z Z' : Center C) (U : Cᴹᵒᵖ) :
    (((toMop C).obj Z ⊗ (toMop C).obj Z').2.β U).hom = (((toMop C).obj (Z' ⊗ Z)).2.β U).hom := by
  -- Rewriting `tensor_β` changes the dependent source and target objects, so `erw` is needed.
  erw [Center.tensor_β]
  rw [toMop_obj_β_hom]
  erw [Center.tensor_β]
  apply Quiver.Hom.unmop_inj
  simp [toMop_obj_β_hom]

variable (C) in
/-- The Drinfeld centre of `Cᴹᵒᵖ` to that of `C`. -/
@[expose] def fromMop : Center Cᴹᵒᵖ ⥤ Center C where
  obj Y := ⟨Y.1.unmop, Y.2.unmop⟩
  map {Y Y'} f := ⟨f.f.unmop, fun U ↦ by
    apply Quiver.Hom.mop_inj
    simp only [HalfBraiding.unmop, mop_tensorObj, mop_unmop, Iso.symm_hom, Functor.mapIso_inv,
      unmopFunctor_map, mop_comp, mop_whiskerRight, Quiver.Hom.mop_unmop, mop_whiskerLeft]
    exact f.comm_inv (MonoidalOpposite.mop U)⟩

/-- The underlying object of `fromMop.obj Y`. -/
@[simp] theorem fromMop_obj_fst (Y : Center Cᴹᵒᵖ) : ((fromMop C).obj Y).1 = Y.1.unmop := rfl

/-- The hom component of the half-braiding of `fromMop.obj Y`. -/
@[simp] theorem fromMop_obj_β_hom (Y : Center Cᴹᵒᵖ) (U : C) :
    (((fromMop C).obj Y).2.β U).hom =
      (Y.2.β (MonoidalOpposite.mop U)).inv.unmop := (rfl)

/-- The inverse component of the half-braiding of `fromMop.obj Y`. -/
@[simp] theorem fromMop_obj_β_inv (Y : Center Cᴹᵒᵖ) (U : C) :
    (((fromMop C).obj Y).2.β U).inv =
      (Y.2.β (MonoidalOpposite.mop U)).hom.unmop := (rfl)

/-- The underlying morphism of `fromMop.map f`. -/
@[simp] theorem fromMop_map_f {Y Y' : Center Cᴹᵒᵖ} (f : Y ⟶ Y') :
    ((fromMop C).map f).f = f.f.unmop := rfl

/-- `fromMop` after `toMop` is the identity, by the identity of underlying objects. -/
def toMopCompFromMopIso : toMop C ⋙ fromMop C ≅ 𝟭 (Center C) :=
  NatIso.ofComponents (fun Z ↦ mkIso (Iso.refl _) fun _ ↦ by simp) fun f ↦ by
      ext; exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `toMop` after `fromMop` is the identity, by the identity of underlying objects. -/
def fromMopCompToMopIso : fromMop C ⋙ toMop C ≅ 𝟭 (Center Cᴹᵒᵖ) :=
  toMopCompFromMopIso (C := Cᴹᵒᵖ)

/-- The underlying hom component of the comparison `toMop ⋙ fromMop ≅ 𝟭`. -/
@[simp] theorem toMopCompFromMopIso_hom_app_f (Z : Center C) :
    ((toMopCompFromMopIso (C := C)).hom.app Z).f = 𝟙 Z.1 := by
  unfold toMopCompFromMopIso
  rfl

/-- The underlying inverse component of the comparison `toMop ⋙ fromMop ≅ 𝟭`. -/
@[simp] theorem toMopCompFromMopIso_inv_app_f (Z : Center C) :
    ((toMopCompFromMopIso (C := C)).inv.app Z).f = 𝟙 Z.1 := by
  unfold toMopCompFromMopIso
  rfl

/-- The underlying hom component of the comparison `fromMop ⋙ toMop ≅ 𝟭`. -/
@[simp] theorem fromMopCompToMopIso_hom_app_f (Y : Center Cᴹᵒᵖ) :
    ((fromMopCompToMopIso (C := C)).hom.app Y).f = 𝟙 Y.1 := by
  unfold fromMopCompToMopIso toMopCompFromMopIso
  rfl

/-- The underlying inverse component of the comparison `fromMop ⋙ toMop ≅ 𝟭`. -/
@[simp] theorem fromMopCompToMopIso_inv_app_f (Y : Center Cᴹᵒᵖ) :
    ((fromMopCompToMopIso (C := C)).inv.app Y).f = 𝟙 Y.1 := by
  unfold fromMopCompToMopIso toMopCompFromMopIso
  rfl

/-- The Drinfeld centres of `C` and of its monoidal opposite are equivalent. -/
def mopEquivalence : Center C ≌ Center Cᴹᵒᵖ :=
  CategoryTheory.Equivalence.mk (toMop C) (fromMop C) (toMopCompFromMopIso (C := C)).symm
    (fromMopCompToMopIso (C := C))

/-- The forward functor of the centre equivalence is `toMop`. -/
@[simp] theorem mopEquivalence_functor : (mopEquivalence (C := C)).functor = toMop C := by
  unfold mopEquivalence
  rfl

/-- The inverse functor of the centre equivalence is `fromMop`. -/
@[simp] theorem mopEquivalence_inverse : (mopEquivalence (C := C)).inverse = fromMop C := by
  unfold mopEquivalence
  rfl

noncomputable section

/-- The tensorator of `toMop`: `toMop Z ⊗ toMop Z'` is `toMop (Z' ⊗ Z)`, followed by the image of
the inverse braiding `Z' ⊗ Z ⟶ Z ⊗ Z'` of the centre. -/
def toMopμIso (Z Z' : Center C) :
    (toMop C).obj Z ⊗ (toMop C).obj Z' ≅ (toMop C).obj (Z ⊗ Z') :=
  mkIso (Y := (toMop C).obj (Z' ⊗ Z)) (Iso.refl _)
      (fun _ ↦ by simp) ≪≫
    (toMop C).mapIso (β_ Z Z').symm

/-- The underlying morphism of the tensorator of `toMop`, read in `C`. -/
@[simp] theorem toMopμIso_hom_f_unmop (Z Z' : Center C) :
    (toMopμIso Z Z').hom.f.unmop = (Z.2.β Z'.1).inv := by
  simp [toMopμIso, mkIso]

/-- The underlying inverse morphism of the tensorator of `toMop`, read in `C`. -/
@[simp] theorem toMopμIso_inv_f_unmop (Z Z' : Center C) :
    (toMopμIso Z Z').inv.f.unmop = (Z.2.β Z'.1).hom := by
  simp [toMopμIso, mkIso]

/-- The unit comparison of `toMop`. -/
def toMopεIso : 𝟙_ (Center Cᴹᵒᵖ) ≅ (toMop C).obj (𝟙_ (Center C)) :=
  mkIso (Iso.refl _) fun U ↦ by
    apply Quiver.Hom.unmop_inj
    -- Display the unit half-braiding in `C` after reducing the transported unit object.
    exact (show U.unmop ◁ 𝟙 (𝟙_ C) ≫ ((ρ_ U.unmop).hom ≫ (λ_ U.unmop).inv) =
      ((ρ_ U.unmop).hom ≫ (λ_ U.unmop).inv) ≫ 𝟙 (𝟙_ C) ▷ U.unmop by simp)

/-- The underlying hom of the unit comparison of `toMop`, read in `C`. -/
@[simp] theorem toMopεIso_hom_f_unmop : (toMopεIso (C := C)).hom.f.unmop = 𝟙 (𝟙_ C) := by
  rfl

/-- The underlying inverse of the unit comparison of `toMop`, read in `C`. -/
@[simp] theorem toMopεIso_inv_f_unmop : (toMopεIso (C := C)).inv.f.unmop = 𝟙 (𝟙_ C) := by
  rfl

/-- The monoidal structure of `toMop`, with tensorator the inverse braiding of the centre. -/
def toMopCoreMonoidal : (toMop C).CoreMonoidal where
  εIso := toMopεIso
  μIso := toMopμIso
  μIso_hom_natural_left {X Y} f Z'' := by
    ext
    apply Quiver.Hom.unmop_inj
    simp only [comp_f, whiskerRight_f, toMop_map_f]
    conv_lhs => erw [unmop_comp]
    conv_rhs => erw [unmop_comp]
    simp only [toMop_obj_fst]
    erw [unmop_whiskerRight, toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop]
    simpa only [Center.tensor_fst, unmop_tensorObj, toMop_obj_fst, unmop_mop,
      Quiver.Hom.unmop_mop] using f.comm_inv Z''.1
  μIso_hom_natural_right {X Y} Z'' f := by
    ext
    apply Quiver.Hom.unmop_inj
    simp only [comp_f, whiskerLeft_f, toMop_map_f]
    conv_lhs => erw [unmop_comp]
    conv_rhs => erw [unmop_comp]
    simp only [toMop_obj_fst]
    erw [unmop_whiskerLeft, toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop]
    simpa only [Center.tensor_fst, unmop_tensorObj, toMop_obj_fst, unmop_mop,
      Quiver.Hom.unmop_mop] using Z''.2.naturality_inv f.f
  associativity X Y Z := by
    ext
    apply Quiver.Hom.unmop_inj
    simp only [comp_f, whiskerRight_f, whiskerLeft_f, associator_hom_f, toMop_map_f]
    conv_lhs =>
      erw [unmop_comp]
      erw [unmop_comp]
    conv_rhs =>
      erw [unmop_comp]
      erw [unmop_comp]
    simp only [toMop_obj_fst]
    erw [unmop_whiskerRight, unmop_whiskerLeft, unmop_hom_associator]
    erw [toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop,
      toMopμIso_hom_f_unmop]
    -- State the coherence equation with the dependent tensor objects reduced in `C`.
    simpa only [Center.tensor_fst, unmop_tensorObj, toMop_obj_fst, Quiver.Hom.unmop_mop,
      unmop_mop] using
      (show Z.1 ◁ (X.2.β Y.1).inv ≫
        ((X ⊗ Y).2.β Z.1).inv ≫
        (α_ X.1 Y.1 Z.1).hom =
      (α_ Z.1 Y.1 X.1).inv ≫ (Y.2.β Z.1).inv ▷ X.1 ≫ (X.2.β (Y.1 ⊗ Z.1)).inv by
        rw [X.2.naturality_inv]
        simp [HalfBraiding.monoidal_inv])
  left_unitality X := by
    ext
    apply Quiver.Hom.unmop_inj
    simp only [leftUnitor_hom_f, comp_f, whiskerRight_f, toMop_map_f]
    conv_rhs =>
      erw [unmop_comp]
      erw [unmop_comp]
    simp only [toMop_obj_fst]
    erw [unmop_whiskerRight, unmop_hom_leftUnitor]
    erw [toMopμIso_hom_f_unmop]
    erw [toMopεIso_hom_f_unmop]
    erw [Quiver.Hom.unmop_mop]
    -- In `C` the left unitor of the opposite is the right unitor.
    exact (show (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫
      ((ρ_ X.1).hom ≫ (λ_ X.1).inv) ≫ (λ_ X.1).hom by simp)
  right_unitality X := by
    ext
    apply Quiver.Hom.unmop_inj
    have h : (X.2.β (𝟙_ C)).inv = (λ_ X.1).hom ≫ (ρ_ X.1).inv := by
      rw [← cancel_epi (X.2.β (𝟙_ C)).hom, Iso.hom_inv_id, X.2.β_tensorUnit_hom]
      simp
    simp only [rightUnitor_hom_f, comp_f, whiskerLeft_f, toMop_map_f]
    conv_rhs =>
      erw [unmop_comp]
      erw [unmop_comp]
    simp only [toMop_obj_fst]
    erw [unmop_whiskerLeft, unmop_hom_rightUnitor]
    erw [toMopμIso_hom_f_unmop]
    erw [toMopεIso_hom_f_unmop]
    erw [Quiver.Hom.unmop_mop]
    -- In `C` the right unitor of the opposite is the left unitor.
    exact (show (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫
      (X.2.β (𝟙_ C)).inv ≫ (ρ_ X.1).hom by rw [h]; simp)

/-- `toMop` is monoidal. -/
noncomputable instance : (toMop C).Monoidal := toMopCoreMonoidal.toMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The underlying tensor comparison of the monoidal functor `toMop`, read in `C`. -/
@[simp] theorem toMop_μ_f_unmop (Z Z' : Center C) :
    (μ (toMop C) Z Z').f.unmop = (Z.2.β Z'.1).inv := toMopμIso_hom_f_unmop Z Z'

/-- The underlying inverse tensor comparison of the monoidal functor `toMop`, read in `C`. -/
@[simp] theorem toMop_δ_f_unmop (Z Z' : Center C) :
    (δ (toMop C) Z Z').f.unmop = (Z.2.β Z'.1).hom := toMopμIso_inv_f_unmop Z Z'

/-- The underlying unit comparison of the monoidal functor `toMop`, read in `C`. -/
@[simp] theorem toMop_ε_f_unmop : (ε (toMop C)).f.unmop = 𝟙 (𝟙_ C) :=
  toMopεIso_hom_f_unmop

/-- The underlying inverse unit comparison of the monoidal functor `toMop`, read in `C`. -/
@[simp] theorem toMop_η_f_unmop : (η (toMop C)).f.unmop = 𝟙 (𝟙_ C) :=
  toMopεIso_inv_f_unmop

/-- `toMop` is braided for the reverse braiding of the centre of `Cᴹᵒᵖ`: it sends the braiding of
`Center C` to the inverse braiding of `Center Cᴹᵒᵖ`. -/
theorem toMop_μ_comp_map_braiding (Z Z' : Center C) :
    μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom =
      (β_ ((toMop C).obj Z') ((toMop C).obj Z)).inv ≫ μ (toMop C) Z' Z := by
  ext
  have e := braiding_inv_f' ((toMop C).obj Z') ((toMop C).obj Z)
  apply Quiver.Hom.unmop_inj
  simp only [comp_f, toMop_map_f]
  conv_lhs => erw [unmop_comp]
  conv_rhs => erw [unmop_comp]
  erw [toMop_μ_f_unmop, toMop_μ_f_unmop]
  rw [e]
  simp only [toMop_obj_β_inv, toMop_obj_fst, unmop_mop, braiding_hom_f']
  erw [Quiver.Hom.unmop_mop, Quiver.Hom.unmop_mop]
  simp

/-- For the ordinary braiding of the centre of `Cᴹᵒᵖ`, the braiding condition of `toMop` at `Z, Z'`
holds exactly when the double braiding of `Z'` and `Z` in the centre is trivial. -/
theorem toMop_μ_comp_map_braiding_eq_iff (Z Z' : Center C) :
    μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom =
        (β_ ((toMop C).obj Z) ((toMop C).obj Z')).hom ≫ μ (toMop C) Z' Z ↔
      (Z'.2.β Z.1).hom ≫ (Z.2.β Z'.1).hom = 𝟙 _ := by
  have key : (μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom).f.unmop = 𝟙 _ ∧
      ((β_ ((toMop C).obj Z) ((toMop C).obj Z')).hom ≫ μ (toMop C) Z' Z).f.unmop =
        (Z.2.β Z'.1).inv ≫ (Z'.2.β Z.1).inv := by
    constructor
    · simp only [comp_f, toMop_map_f]
      conv_lhs => erw [unmop_comp]
      erw [toMop_μ_f_unmop]
      simp only [braiding_hom_f']
      erw [Quiver.Hom.unmop_mop]
      simp [Center.tensor_fst, unmop_tensorObj, toMop_obj_fst, unmop_mop]
    · simp only [comp_f]
      conv_lhs => erw [unmop_comp]
      erw [toMop_μ_f_unmop]
      simp only [braiding_hom_f', toMop_obj_β_hom, toMop_obj_fst, unmop_mop]
      erw [Quiver.Hom.unmop_mop]
      simp
  have inv_iff : 𝟙 _ = (Z.2.β Z'.1).inv ≫ (Z'.2.β Z.1).inv ↔
      (Z'.2.β Z.1).hom ≫ (Z.2.β Z'.1).hom = 𝟙 _ :=
    (Iso.inv_eq_inv (Iso.refl _) (Z'.2.β Z.1 ≪≫ Z.2.β Z'.1)).trans eq_comm
  constructor
  · intro h
    have h' := congrArg (fun g ↦ g.f.unmop) h
    exact inv_iff.1 (key.1.symm.trans (h'.trans key.2))
  · intro h
    ext
    apply Quiver.Hom.unmop_inj
    exact key.1.trans ((inv_iff.2 h).trans key.2.symm)

end

end CategoryTheory.Center

end
