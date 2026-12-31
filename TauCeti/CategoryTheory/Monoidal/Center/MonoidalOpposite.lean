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
`CategoryTheory.HalfBraiding.unmop`. This gives a monoidal equivalence
`CategoryTheory.Center.mopEquivalence : Center C ≌ Center Cᴹᵒᵖ` with identity unit and counit
on underlying objects.

The functor `CategoryTheory.Center.toMop` is monoidal. Since `toMop Z ⊗ toMop Z'` is
`toMop (Z' ⊗ Z)` (`CategoryTheory.Center.toMop_tensor_β_hom`), its tensorator is the image of the
inverse braiding `(β_ Z Z').symm : Z' ⊗ Z ≅ Z ⊗ Z'` of the centre. The functor
`CategoryTheory.Center.fromMop` carries the monoidal structure of the inverse of the equivalence,
with tensorator the image of the inverse half-braiding.

Both functors are braided for the *reverse* braiding (`CategoryTheory.reverseBraiding`) of the
target (`CategoryTheory.Center.toMop_μ_comp_map_braiding`,
`CategoryTheory.Center.fromMop_μ_comp_map_braiding`), packaged as the non-instance definitions
`CategoryTheory.Center.toMopBraided` and `CategoryTheory.Center.fromMopBraided`. For the ordinary
braiding, the braiding condition of `toMop` holds at `Z, Z'` exactly when the double braiding of
`Z'` and `Z` is the identity (`CategoryTheory.Center.toMop_μ_comp_map_braiding_eq_iff`).

## Main declarations

* `CategoryTheory.HalfBraiding.mop` and `CategoryTheory.HalfBraiding.unmop`;
* `CategoryTheory.Center.toMop`, `CategoryTheory.Center.fromMop` and
  `CategoryTheory.Center.mopEquivalence`, with the monoidal instances of `toMop`, `fromMop` and
  the two functors of `mopEquivalence`, and `mopEquivalence.IsMonoidal`;
* `CategoryTheory.Center.toMop_μ_f`, `CategoryTheory.Center.toMop_δ_f`,
  `CategoryTheory.Center.toMop_ε_f` and `CategoryTheory.Center.toMop_η_f` (with the `*_f_unmop`
  forms read in `C`): the monoidal comparison maps of `toMop`;
* `CategoryTheory.Center.fromMop_μ_f`, `CategoryTheory.Center.fromMop_δ_f`,
  `CategoryTheory.Center.fromMop_ε_f` and `CategoryTheory.Center.fromMop_η_f`: the comparison maps
  of `fromMop`, whose monoidal structure is the one induced by the equivalence;
* `CategoryTheory.Center.mopEquivalence_functor_map_f`,
  `CategoryTheory.Center.mopEquivalence_inverse_map_f`, the half-braiding components
  `CategoryTheory.Center.mopEquivalence_functor_obj_β_hom` and
  `CategoryTheory.Center.mopEquivalence_inverse_obj_β_hom` (and `_inv`), and the comparison maps
  `CategoryTheory.Center.mopEquivalence_functor_μ_f` and
  `CategoryTheory.Center.mopEquivalence_inverse_μ_f` (and `δ`, `ε`, `η`): the computation rules of
  the two functors of the equivalence;
* `CategoryTheory.Center.toMop_μ_comp_map_braiding`,
  `CategoryTheory.Center.fromMop_μ_comp_map_braiding`, `CategoryTheory.Center.toMopBraided`,
  `CategoryTheory.Center.fromMopBraided` (whose monoidal structures are the instances above, by
  `CategoryTheory.Center.toMopBraided_toMonoidal` and
  `CategoryTheory.Center.fromMopBraided_toMonoidal`) and
  `CategoryTheory.Center.toMop_μ_comp_map_braiding_eq_iff`: compatibility with the reverse
  braiding, and the obstruction for the ordinary braiding.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.13.1
  for the Drinfeld centre and Exercise 7.13.5 for the tensor equivalence obtained by inverting
  half-braidings. The book's half-braiding `U ⊗ Z ≅ Z ⊗ U` is inverse to Mathlib's
  `β U : Z ⊗ U ≅ U ⊗ Z`. The two braiding formulas and the double-braiding obstruction are
  separate arguments here.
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
  cases b
  rfl

/-- Transporting a half-braiding out of the monoidal opposite and back gives the original. -/
@[simp] theorem mop_unmop {Y : Cᴹᵒᵖ} (b : HalfBraiding Y) : b.unmop.mop = b := by
  cases b
  rfl

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

variable {C : Type*} [Category C] [MonoidalCategory C]

variable (C) in
/-- The Drinfeld centre of `C` to that of its monoidal opposite. -/
@[expose] def toMop : Center C ⥤ Center Cᴹᵒᵖ where
  obj Z := ⟨MonoidalOpposite.mop Z.1, Z.2.mop⟩
  map {Z Z'} f := ⟨f.f.mop, fun U ↦ by
    apply Quiver.Hom.unmop_inj
    simpa only [HalfBraiding.mop_β_hom, unmop_comp, unmop_whiskerRight,
      Quiver.Hom.unmop_mop, unmop_whiskerLeft] using f.comm_inv U.unmop⟩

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
  apply Quiver.Hom.unmop_inj
  simp

variable (C) in
/-- The Drinfeld centre of `Cᴹᵒᵖ` to that of `C`. -/
@[expose] def fromMop : Center Cᴹᵒᵖ ⥤ Center C where
  obj Y := ⟨Y.1.unmop, Y.2.unmop⟩
  map {Y Y'} f := ⟨f.f.unmop, fun U ↦ by
    apply Quiver.Hom.mop_inj
    simpa only [HalfBraiding.unmop_β_hom, mop_comp, mop_whiskerRight,
      Quiver.Hom.mop_unmop, mop_whiskerLeft] using f.comm_inv (MonoidalOpposite.mop U)⟩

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
      ext
      -- The map projections compute the round trip; `mkIso` supplies identity components.
      simp [mkIso]

/-- `toMop` after `fromMop` is the identity, by the identity of underlying objects. -/
def fromMopCompToMopIso : fromMop C ⋙ toMop C ≅ 𝟭 (Center Cᴹᵒᵖ) :=
  NatIso.ofComponents (fun Y ↦ mkIso (Iso.refl _) fun _ ↦ by simp) fun f ↦ by
      ext
      simp [Functor.comp_map, mkIso]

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
  unfold fromMopCompToMopIso
  rfl

/-- The underlying inverse component of the comparison `fromMop ⋙ toMop ≅ 𝟭`. -/
@[simp] theorem fromMopCompToMopIso_inv_app_f (Y : Center Cᴹᵒᵖ) :
    ((fromMopCompToMopIso (C := C)).inv.app Y).f = 𝟙 Y.1 := by
  unfold fromMopCompToMopIso
  rfl

/-- The Drinfeld centres of `C` and of its monoidal opposite are equivalent. -/
-- Expose the chosen functors so the identity components have computationally matching endpoints.
@[expose] def mopEquivalence : Center C ≌ Center Cᴹᵒᵖ where
  functor := toMop C
  inverse := fromMop C
  unitIso := (toMopCompFromMopIso (C := C)).symm
  counitIso := fromMopCompToMopIso (C := C)
  functor_unitIso_comp Z := by
    ext
    simp

/-- The forward functor of the centre equivalence is `toMop`. -/
@[simp] theorem mopEquivalence_functor : (mopEquivalence (C := C)).functor = toMop C := by
  unfold mopEquivalence
  rfl

/-- The inverse functor of the centre equivalence is `fromMop`. -/
@[simp] theorem mopEquivalence_inverse : (mopEquivalence (C := C)).inverse = fromMop C := by
  unfold mopEquivalence
  rfl

/-- The underlying object of the forward functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_functor_obj_fst (Z : Center C) :
    ((mopEquivalence (C := C)).functor.obj Z).1 = MonoidalOpposite.mop Z.1 := rfl

/-- The hom component of the half-braiding of the forward functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_functor_obj_β_hom (Z : Center C) (U : Cᴹᵒᵖ) :
    (((mopEquivalence (C := C)).functor.obj Z).2.β U).hom = (Z.2.β U.unmop).inv.mop := (rfl)

/-- The inverse component of the half-braiding of the forward functor of the centre
equivalence. -/
@[simp] theorem mopEquivalence_functor_obj_β_inv (Z : Center C) (U : Cᴹᵒᵖ) :
    (((mopEquivalence (C := C)).functor.obj Z).2.β U).inv = (Z.2.β U.unmop).hom.mop := (rfl)

/-- The underlying morphism of the forward functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_functor_map_f {Z Z' : Center C} (f : Z ⟶ Z') :
    ((mopEquivalence (C := C)).functor.map f).f = f.f.mop := rfl

/-- The underlying object of the inverse functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_inverse_obj_fst (Y : Center Cᴹᵒᵖ) :
    ((mopEquivalence (C := C)).inverse.obj Y).1 = Y.1.unmop := rfl

/-- The hom component of the half-braiding of the inverse functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_inverse_obj_β_hom (Y : Center Cᴹᵒᵖ) (U : C) :
    (((mopEquivalence (C := C)).inverse.obj Y).2.β U).hom =
      (Y.2.β (MonoidalOpposite.mop U)).inv.unmop := (rfl)

/-- The inverse component of the half-braiding of the inverse functor of the centre
equivalence. -/
@[simp] theorem mopEquivalence_inverse_obj_β_inv (Y : Center Cᴹᵒᵖ) (U : C) :
    (((mopEquivalence (C := C)).inverse.obj Y).2.β U).inv =
      (Y.2.β (MonoidalOpposite.mop U)).hom.unmop := (rfl)

/-- The underlying morphism of the inverse functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_inverse_map_f {Y Y' : Center Cᴹᵒᵖ} (g : Y ⟶ Y') :
    ((mopEquivalence (C := C)).inverse.map g).f = g.f.unmop := rfl

/-- The unit of the centre equivalence has identity underlying hom components. -/
@[simp] theorem mopEquivalence_unitIso_hom_app_f (Z : Center C) :
    ((mopEquivalence (C := C)).unitIso.hom.app Z).f = 𝟙 Z.1 := by
  unfold mopEquivalence
  simp

/-- The unit of the centre equivalence has identity underlying inverse components. -/
@[simp] theorem mopEquivalence_unitIso_inv_app_f (Z : Center C) :
    ((mopEquivalence (C := C)).unitIso.inv.app Z).f = 𝟙 Z.1 := by
  unfold mopEquivalence
  simp

/-- The counit of the centre equivalence has identity underlying hom components. -/
@[simp] theorem mopEquivalence_counitIso_hom_app_f (Y : Center Cᴹᵒᵖ) :
    ((mopEquivalence (C := C)).counitIso.hom.app Y).f = 𝟙 Y.1 := by
  unfold mopEquivalence
  simp

/-- The counit of the centre equivalence has identity underlying inverse components. -/
@[simp] theorem mopEquivalence_counitIso_inv_app_f (Y : Center Cᴹᵒᵖ) :
    ((mopEquivalence (C := C)).counitIso.inv.app Y).f = 𝟙 Y.1 := by
  unfold mopEquivalence
  simp

-- These projections state equations in `C`. The centre's tensor objects and morphism
-- projections reduce to the underlying objects and morphisms when elaborating these helpers.
-- Later proofs rewrite the centre-level expressions directly, without dependent `erw` steps.
private theorem comp_f_unmop {X Y Z : Center Cᴹᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Quiver.Hom.unmop ((f ≫ g).f) = Quiver.Hom.unmop (f.f) ≫ Quiver.Hom.unmop (g.f) := by
  simpa only [comp_f] using (unmop_comp (f := f.f) (g := g.f))

private theorem whiskerLeft_f_unmop (X : Center Cᴹᵒᵖ) {Y Z : Center Cᴹᵒᵖ} (f : Y ⟶ Z) :
    Quiver.Hom.unmop ((X ◁ f).f) = Quiver.Hom.unmop (f.f) ▷ X.1.unmop := by
  dsimp only [tensor_fst]
  simp only [whiskerLeft_f, unmop_whiskerLeft]

private theorem whiskerRight_f_unmop {X Y : Center Cᴹᵒᵖ} (f : X ⟶ Y) (Z : Center Cᴹᵒᵖ) :
    Quiver.Hom.unmop ((f ▷ Z).f) = Z.1.unmop ◁ Quiver.Hom.unmop (f.f) := by
  dsimp only [tensor_fst]
  simp only [whiskerRight_f, unmop_whiskerRight]

private theorem associator_hom_f_unmop (X Y Z : Center Cᴹᵒᵖ) :
    Quiver.Hom.unmop ((α_ X Y Z).hom.f) = (α_ Z.1.unmop Y.1.unmop X.1.unmop).inv := by
  dsimp only [tensor_fst]
  simp only [associator_hom_f, unmop_hom_associator]

private theorem toMop_map_f_unmop {Z Z' : Center C} (f : Z ⟶ Z') :
    Quiver.Hom.unmop ((toMop C).map f).f = f.f := rfl

private theorem leftUnitor_hom_f_unmop (X : Center Cᴹᵒᵖ) :
    Quiver.Hom.unmop ((λ_ X).hom.f) = (ρ_ X.1.unmop).hom := by
  rw [leftUnitor_hom_f]
  exact unmop_hom_leftUnitor X.1

private theorem rightUnitor_hom_f_unmop (X : Center Cᴹᵒᵖ) :
    Quiver.Hom.unmop ((ρ_ X).hom.f) = (λ_ X.1.unmop).hom := by
  rw [rightUnitor_hom_f]
  exact unmop_hom_rightUnitor X.1

noncomputable section

/-- The tensorator of `toMop`: `toMop Z ⊗ toMop Z'` is `toMop (Z' ⊗ Z)`, followed by the image of
the inverse braiding `Z' ⊗ Z ⟶ Z ⊗ Z'` of the centre. -/
private def toMopμIso (Z Z' : Center C) :
    (toMop C).obj Z ⊗ (toMop C).obj Z' ≅ (toMop C).obj (Z ⊗ Z') :=
  mkIso (Y := (toMop C).obj (Z' ⊗ Z)) (Iso.refl _)
      (fun U ↦ by
        dsimp only [Iso.refl_hom, tensor_fst, toMop_obj_fst]
        rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
        exact (toMop_tensor_β_hom Z Z' U).symm) ≪≫
    (toMop C).mapIso (β_ Z Z').symm

/-- The underlying morphism of the tensorator of `toMop`, read in `C`. -/
@[simp] private theorem toMopμIso_hom_f_unmop (Z Z' : Center C) :
    Quiver.Hom.unmop ((toMopμIso Z Z').hom.f) = (Z.2.β Z'.1).inv := by
  simp [toMopμIso, mkIso]

/-- The underlying inverse morphism of the tensorator of `toMop`, read in `C`. -/
@[simp] private theorem toMopμIso_inv_f_unmop (Z Z' : Center C) :
    Quiver.Hom.unmop ((toMopμIso Z Z').inv.f) = (Z.2.β Z'.1).hom := by
  simp [toMopμIso, mkIso]

/-- The half-braiding condition for the unit comparison of `toMop`, stated at the unit `𝟙_ Cᴹᵒᵖ`
rather than at the underlying object of the centre unit. -/
private theorem toMopεIso_comm (U : Cᴹᵒᵖ) :
    𝟙 (𝟙_ Cᴹᵒᵖ) ▷ U ≫ ((ρ_ U.unmop).hom ≫ (λ_ U.unmop).inv).mop =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ Cᴹᵒᵖ) := by
  simp only [mop_comp, mop_hom_rightUnitor, mop_inv_leftUnitor, mop_unmop, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The unit comparison of `toMop`. -/
private def toMopεIso : 𝟙_ (Center Cᴹᵒᵖ) ≅ (toMop C).obj (𝟙_ (Center C)) :=
  mkIso (Iso.refl _) fun U ↦ by
    rw [toMop_obj_β_hom, tensorUnit_β, tensorUnit_β]
    simp only [Iso.refl_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
    -- The goal is `toMopεIso_comm U` with the unit object written as the underlying object
    -- `(𝟙_ (Center Cᴹᵒᵖ)).1` of the centre unit, which is `𝟙_ Cᴹᵒᵖ` by definition.
    exact toMopεIso_comm U

/-- The underlying hom of the unit comparison of `toMop`, read in `C`. -/
@[simp] private theorem toMopεIso_hom_f_unmop :
    Quiver.Hom.unmop ((toMopεIso (C := C)).hom.f) = 𝟙 (𝟙_ C) := by
  -- `mkIso (Iso.refl _)` has the identity on the centre unit as its underlying component.
  rfl

/-- The underlying inverse of the unit comparison of `toMop`, read in `C`. -/
@[simp] private theorem toMopεIso_inv_f_unmop :
    Quiver.Hom.unmop ((toMopεIso (C := C)).inv.f) = 𝟙 (𝟙_ C) := by
  -- `mkIso (Iso.refl _)` has the identity on the centre unit as its underlying component.
  rfl

private theorem toMop_braiding_hom_f_unmop (X Y : Center C) :
    Quiver.Hom.unmop ((β_ ((toMop C).obj X) ((toMop C).obj Y)).hom.f) = (X.2.β Y.1).inv := by
  simp

private theorem toMop_braiding_inv_f_unmop (X Y : Center C) :
    Quiver.Hom.unmop ((β_ ((toMop C).obj X) ((toMop C).obj Y)).inv.f) = (X.2.β Y.1).hom := by
  simp

private theorem toMopμIso_hom_natural_left {X Y : Center C} (f : X ⟶ Y) (Z : Center C) :
    (toMop C).map f ▷ (toMop C).obj Z ≫ (toMopμIso Y Z).hom =
      (toMopμIso X Z).hom ≫ (toMop C).map (f ▷ Z) := by
  ext
  apply Quiver.Hom.unmop_inj
  rw [comp_f_unmop, comp_f_unmop, whiskerRight_f_unmop, toMop_map_f,
    toMop_map_f, toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop]
  dsimp only [tensor_fst, toMop_obj_fst, unmop_tensorObj, unmop_mop,
    Quiver.Hom.unmop_mop]
  simpa only [whiskerRight_f, Quiver.Hom.unmop_mop] using f.comm_inv Z.1

private theorem toMopμIso_hom_natural_right {X Y : Center C} (Z : Center C) (f : X ⟶ Y) :
    (toMop C).obj Z ◁ (toMop C).map f ≫ (toMopμIso Z Y).hom =
      (toMopμIso Z X).hom ≫ (toMop C).map (Z ◁ f) := by
  ext
  apply Quiver.Hom.unmop_inj
  rw [comp_f_unmop, comp_f_unmop, whiskerLeft_f_unmop, toMop_map_f,
    toMop_map_f, toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop]
  dsimp only [tensor_fst, toMop_obj_fst, unmop_tensorObj, unmop_mop,
    Quiver.Hom.unmop_mop]
  simpa only [whiskerLeft_f, Quiver.Hom.unmop_mop] using Z.2.naturality_inv f.f

private theorem toMop_associativity (X Y Z : Center C) :
    (toMopμIso X Y).hom ▷ (toMop C).obj Z ≫ (toMopμIso (X ⊗ Y) Z).hom ≫
      (toMop C).map (α_ X Y Z).hom =
    (α_ ((toMop C).obj X) ((toMop C).obj Y) ((toMop C).obj Z)).hom ≫
      (toMop C).obj X ◁ (toMopμIso Y Z).hom ≫ (toMopμIso X (Y ⊗ Z)).hom := by
  ext
  apply Quiver.Hom.unmop_inj
  rw [comp_f_unmop, comp_f_unmop, comp_f_unmop, comp_f_unmop,
    whiskerRight_f_unmop, whiskerLeft_f_unmop, associator_hom_f_unmop,
    toMop_map_f, toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop,
    toMopμIso_hom_f_unmop, toMopμIso_hom_f_unmop]
  -- The projections leave the associator and half-braidings in the original category.
  simpa only [associator_hom_f, tensor_fst, unmop_tensorObj, toMop_obj_fst, unmop_mop,
    Quiver.Hom.unmop_mop] using
    (show Z.1 ◁ (X.2.β Y.1).inv ≫ ((X ⊗ Y).2.β Z.1).inv ≫ (α_ X.1 Y.1 Z.1).hom =
      (α_ Z.1 Y.1 X.1).inv ≫ (Y.2.β Z.1).inv ▷ X.1 ≫ (X.2.β (Y.1 ⊗ Z.1)).inv by
      rw [X.2.naturality_inv]
      simp [HalfBraiding.monoidal_inv])

private theorem toMop_left_unitality (X : Center C) :
    (λ_ ((toMop C).obj X)).hom =
      (toMopεIso (C := C)).hom ▷ (toMop C).obj X ≫
        (toMopμIso (𝟙_ (Center C)) X).hom ≫ (toMop C).map (λ_ X).hom := by
  ext
  apply Quiver.Hom.unmop_inj
  rw [leftUnitor_hom_f_unmop, comp_f_unmop, comp_f_unmop, whiskerRight_f_unmop,
    toMop_map_f_unmop, toMopμIso_hom_f_unmop, toMopεIso_hom_f_unmop]
  rw [tensorUnit_β, Iso.trans_inv, Iso.symm_inv]
  dsimp only [toMop_obj_fst, unmop_mop]
  rw [leftUnitor_hom_f]
  -- The goal already reads as below. The implicit unit object of the whiskered identity is still
  -- the underlying object of the centre unit, read through `toMop`; `change` only replaces it by
  -- `𝟙_ C` (definitionally equal), so that `whiskerLeft_id` matches. No morphism is rewritten.
  change (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫ ((ρ_ X.1).hom ≫ (λ_ X.1).inv) ≫ (λ_ X.1).hom
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem toMop_right_unitality (X : Center C) :
    (ρ_ ((toMop C).obj X)).hom =
      (toMop C).obj X ◁ (toMopεIso (C := C)).hom ≫
        (toMopμIso X (𝟙_ (Center C))).hom ≫ (toMop C).map (ρ_ X).hom := by
  ext
  apply Quiver.Hom.unmop_inj
  rw [rightUnitor_hom_f_unmop, comp_f_unmop, comp_f_unmop, whiskerLeft_f_unmop,
    toMop_map_f_unmop, toMopμIso_hom_f_unmop, toMopεIso_hom_f_unmop]
  dsimp only [toMop_obj_fst, unmop_mop]
  rw [rightUnitor_hom_f]
  -- The goal already reads as below, except that the half-braiding is taken at the underlying
  -- object `(𝟙_ (Center C)).1` of the centre unit, which is also the implicit unit object of the
  -- whiskered identity. `change` only replaces these by `𝟙_ C` (definitionally equal), so that
  -- `β_tensorUnit_inv` and `id_whiskerRight` match. No morphism is rewritten.
  change (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫ (X.2.β (𝟙_ C)).inv ≫ (ρ_ X.1).hom
  rw [HalfBraiding.β_tensorUnit_inv, id_whiskerRight, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The monoidal structure of `toMop`, with tensorator the inverse braiding of the centre. -/
private def toMopCoreMonoidal : (toMop C).CoreMonoidal where
  εIso := toMopεIso
  μIso := toMopμIso
  μIso_hom_natural_left := toMopμIso_hom_natural_left
  μIso_hom_natural_right := toMopμIso_hom_natural_right
  associativity := toMop_associativity
  left_unitality := toMop_left_unitality
  right_unitality := toMop_right_unitality

/-- `toMop` is monoidal. -/
@[no_expose] noncomputable instance : (toMop C).Monoidal := toMopCoreMonoidal.toMonoidal

/-- The forward functor of the centre equivalence has the monoidal structure of `toMop`. -/
noncomputable instance : (mopEquivalence (C := C)).functor.Monoidal :=
  inferInstanceAs (toMop C).Monoidal

/-- The inverse functor of the centre equivalence carries the canonical monoidal structure
induced by the equivalence. -/
noncomputable instance : (mopEquivalence (C := C)).inverse.Monoidal :=
  (mopEquivalence (C := C)).inverseMonoidal

/-- The centre equivalence and its unit and counit are compatible with the monoidal structures. -/
instance : (mopEquivalence (C := C)).IsMonoidal := by
  infer_instance

/-- `fromMop` is monoidal, with the structure of the inverse of the centre equivalence. -/
noncomputable instance : (fromMop C).Monoidal :=
  inferInstanceAs (mopEquivalence (C := C)).inverse.Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

-- The `*_f_unmop` forms below are for rewriting. They are not `simp` lemmas: `simp` first
-- normalizes the implicit endpoints of `Quiver.Hom.unmop`, after which they no longer match.
-- The `simp` forms are the `*_f` lemmas, stated in `Cᴹᵒᵖ`.

/-- The underlying tensor comparison of the monoidal functor `toMop`, read in `C`. -/
theorem toMop_μ_f_unmop (Z Z' : Center C) :
    (μ (toMop C) Z Z').f.unmop = (Z.2.β Z'.1).inv := toMopμIso_hom_f_unmop Z Z'

/-- The underlying inverse tensor comparison of the monoidal functor `toMop`, read in `C`. -/
theorem toMop_δ_f_unmop (Z Z' : Center C) :
    (δ (toMop C) Z Z').f.unmop = (Z.2.β Z'.1).hom := toMopμIso_inv_f_unmop Z Z'

/-- The underlying unit comparison of the monoidal functor `toMop`, read in `C`. -/
theorem toMop_ε_f_unmop : (ε (toMop C)).f.unmop = 𝟙 (𝟙_ C) :=
  toMopεIso_hom_f_unmop

/-- The underlying inverse unit comparison of the monoidal functor `toMop`, read in `C`. -/
theorem toMop_η_f_unmop : (η (toMop C)).f.unmop = 𝟙 (𝟙_ C) :=
  toMopεIso_inv_f_unmop

/-- The underlying tensor comparison of the monoidal functor `toMop`: the inverse half-braiding,
read in `Cᴹᵒᵖ`. -/
@[simp] theorem toMop_μ_f (Z Z' : Center C) :
    (μ (toMop C) Z Z').f = (Z.2.β Z'.1).inv.mop :=
  Quiver.Hom.unmop_inj (toMop_μ_f_unmop Z Z')

/-- The underlying inverse tensor comparison of the monoidal functor `toMop`: the half-braiding,
read in `Cᴹᵒᵖ`. -/
@[simp] theorem toMop_δ_f (Z Z' : Center C) :
    (δ (toMop C) Z Z').f = (Z.2.β Z'.1).hom.mop :=
  Quiver.Hom.unmop_inj (toMop_δ_f_unmop Z Z')

/-- The underlying unit comparison of the monoidal functor `toMop`. -/
@[simp] theorem toMop_ε_f : (ε (toMop C)).f = 𝟙 (𝟙_ Cᴹᵒᵖ) :=
  Quiver.Hom.unmop_inj toMop_ε_f_unmop

/-- The underlying inverse unit comparison of the monoidal functor `toMop`. -/
@[simp] theorem toMop_η_f : (η (toMop C)).f = 𝟙 (𝟙_ Cᴹᵒᵖ) :=
  Quiver.Hom.unmop_inj toMop_η_f_unmop

-- The forward functor of the centre equivalence is `toMop`, and its `Monoidal` instance is that
-- of `toMop`; the next four lemmas are the `toMop` lemmas read through that identification.

/-- The underlying tensor comparison of the forward functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_functor_μ_f (Z Z' : Center C) :
    (μ (mopEquivalence (C := C)).functor Z Z').f = (Z.2.β Z'.1).inv.mop :=
  toMop_μ_f Z Z'

/-- The underlying inverse tensor comparison of the forward functor of the centre
equivalence. -/
@[simp] theorem mopEquivalence_functor_δ_f (Z Z' : Center C) :
    (δ (mopEquivalence (C := C)).functor Z Z').f = (Z.2.β Z'.1).hom.mop :=
  toMop_δ_f Z Z'

/-- The underlying unit comparison of the forward functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_functor_ε_f :
    (ε (mopEquivalence (C := C)).functor).f = 𝟙 (𝟙_ Cᴹᵒᵖ) :=
  toMop_ε_f

/-- The underlying inverse unit comparison of the forward functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_functor_η_f :
    (η (mopEquivalence (C := C)).functor).f = 𝟙 (𝟙_ Cᴹᵒᵖ) :=
  toMop_η_f

-- Rewriting forms of `toMop_δ_f_unmop` and `toMop_η_f_unmop` for the forward functor, used to
-- compute the comparison maps of the inverse below.
private theorem mopEquivalence_functor_δ_f_unmop (Z Z' : Center C) :
    (δ (mopEquivalence (C := C)).functor Z Z').f.unmop = (Z.2.β Z'.1).hom :=
  toMop_δ_f_unmop Z Z'

private theorem mopEquivalence_functor_η_f_unmop :
    (η (mopEquivalence (C := C)).functor).f.unmop = 𝟙 (𝟙_ C) :=
  toMop_η_f_unmop

private theorem mopEquivalence_unit_app_f (Z : Center C) :
    ((mopEquivalence (C := C)).unit.app Z).f = 𝟙 Z.1 :=
  mopEquivalence_unitIso_hom_app_f Z

/-- The underlying tensor comparison of the monoidal functor `fromMop`: the image in `C` of the
inverse half-braiding. -/
@[simp] theorem fromMop_μ_f (Y Y' : Center Cᴹᵒᵖ) :
    (μ (fromMop C) Y Y').f = (Y.2.β Y'.1).inv.unmop := by
  refine (congrArg Hom.f (Adjunction.IsMonoidal.leftAdjoint_μ
    (adj := (mopEquivalence (C := C)).toAdjunction) Y Y')).trans ?_
  simp only [Equivalence.toAdjunction_unit, Equivalence.toAdjunction_counit, comp_f,
    mopEquivalence_unit_app_f, mopEquivalence_inverse_map_f, unmop_comp,
    mopEquivalence_functor_δ_f_unmop, mopEquivalence_inverse_obj_β_hom]
  -- Unfolding `mopEquivalence` turns the remaining `inverse.obj` endpoints into `fromMop.obj`
  -- and the counit into `fromMopCompToMopIso`, whose components are identities.
  dsimp only [mopEquivalence, fromMop_obj_fst, mop_unmop]
  simp only [tensor_fst, fromMop_obj_fst, unmop_tensorObj, Functor.comp_obj, toMop_obj_fst,
    mop_tensorObj, mop_unmop, Functor.id_obj, Equivalence.Equivalence_mk'_counit, tensor_f,
    fromMopCompToMopIso_hom_app_f, tensorHom_id, id_whiskerRight, unmop_id, Category.comp_id,
    Category.id_comp]

/-- The underlying inverse tensor comparison of the monoidal functor `fromMop`: the image in `C`
of the half-braiding. -/
@[simp] theorem fromMop_δ_f (Y Y' : Center Cᴹᵒᵖ) :
    (δ (fromMop C) Y Y').f = (Y.2.β Y'.1).hom.unmop := by
  have h := congrArg Hom.f (Functor.Monoidal.μ_δ (fromMop C) Y Y')
  rw [comp_f, fromMop_μ_f, id_f] at h
  exact (Iso.inv_comp_eq_id (Y.2.β Y'.1).unmop).1 h

/-- The underlying unit comparison of the monoidal functor `fromMop`. -/
@[simp] theorem fromMop_ε_f : (ε (fromMop C)).f = 𝟙 (𝟙_ C) := by
  refine (congrArg Hom.f (Adjunction.IsMonoidal.leftAdjoint_ε
    (adj := (mopEquivalence (C := C)).toAdjunction))).trans ?_
  rw [Equivalence.toAdjunction_unit, comp_f, mopEquivalence_unit_app_f,
    mopEquivalence_inverse_map_f, mopEquivalence_functor_η_f_unmop]
  exact Category.id_comp _

/-- The underlying inverse unit comparison of the monoidal functor `fromMop`. -/
@[simp] theorem fromMop_η_f : (η (fromMop C)).f = 𝟙 (𝟙_ C) := by
  have h := congrArg Hom.f (Functor.Monoidal.ε_η (fromMop C))
  rw [comp_f, fromMop_ε_f, id_f] at h
  exact (Category.id_comp _).symm.trans h

-- The inverse functor of the centre equivalence is `fromMop`, and the `Monoidal` instance of
-- `fromMop` is that of the inverse; the next four lemmas are the `fromMop` lemmas read through
-- that identification.

/-- The underlying tensor comparison of the inverse functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_inverse_μ_f (Y Y' : Center Cᴹᵒᵖ) :
    (μ (mopEquivalence (C := C)).inverse Y Y').f = (Y.2.β Y'.1).inv.unmop :=
  fromMop_μ_f Y Y'

/-- The underlying inverse tensor comparison of the inverse functor of the centre
equivalence. -/
@[simp] theorem mopEquivalence_inverse_δ_f (Y Y' : Center Cᴹᵒᵖ) :
    (δ (mopEquivalence (C := C)).inverse Y Y').f = (Y.2.β Y'.1).hom.unmop :=
  fromMop_δ_f Y Y'

/-- The underlying unit comparison of the inverse functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_inverse_ε_f :
    (ε (mopEquivalence (C := C)).inverse).f = 𝟙 (𝟙_ C) :=
  fromMop_ε_f

/-- The underlying inverse unit comparison of the inverse functor of the centre equivalence. -/
@[simp] theorem mopEquivalence_inverse_η_f :
    (η (mopEquivalence (C := C)).inverse).f = 𝟙 (𝟙_ C) :=
  fromMop_η_f

/-- `toMop` is braided for the reverse braiding of the centre of `Cᴹᵒᵖ`: it sends the braiding of
`Center C` to the inverse braiding of `Center Cᴹᵒᵖ`. -/
theorem toMop_μ_comp_map_braiding (Z Z' : Center C) :
    μ (toMop C) Z Z' ≫ (toMop C).map (β_ Z Z').hom =
      (β_ ((toMop C).obj Z') ((toMop C).obj Z)).inv ≫ μ (toMop C) Z' Z := by
  ext
  apply Quiver.Hom.unmop_inj
  simp only [comp_f_unmop, toMop_μ_f_unmop, toMop_map_f,
    braiding_hom_f', toMop_braiding_inv_f_unmop]
  simp [tensor_fst, toMop_obj_fst, unmop_tensorObj, unmop_mop]

/-- `fromMop` sends the braiding of the centre of `Cᴹᵒᵖ` to the inverse braiding of `Center C`:
it is braided for the reverse braiding of `Center C`. -/
theorem fromMop_μ_comp_map_braiding (Y Y' : Center Cᴹᵒᵖ) :
    μ (fromMop C) Y Y' ≫ (fromMop C).map (β_ Y Y').hom =
      (β_ ((fromMop C).obj Y') ((fromMop C).obj Y)).inv ≫ μ (fromMop C) Y' Y := by
  ext
  -- In `C`, both sides are a half-braiding followed by its inverse.
  simp only [comp_f, fromMop_μ_f, fromMop_map_f, braiding_hom_f', braiding_inv_f',
    fromMop_obj_fst, fromMop_obj_β_inv, mop_unmop]
  exact (Y.2.β Y'.1).unmop.inv_hom_id.trans (Y'.2.β Y.1).unmop.hom_inv_id.symm

/-- `toMop` as a braided functor, for the reverse braiding (`reverseBraiding`) of the centre of
`Cᴹᵒᵖ`. This is not an instance, since `Center Cᴹᵒᵖ` carries its ordinary braiding. -/
@[instance_reducible]
def toMopBraided :=
  @Functor.Braided.mk (Center C) _ _ _ (Center Cᴹᵒᵖ) _ _ (reverseBraiding (Center Cᴹᵒᵖ))
    (toMop C) _ toMop_μ_comp_map_braiding

/-- `fromMop` as a braided functor, for the reverse braiding (`reverseBraiding`) of `Center C`.
This is not an instance, since `Center C` carries its ordinary braiding. -/
@[instance_reducible]
def fromMopBraided :=
  @Functor.Braided.mk (Center Cᴹᵒᵖ) _ _ _ (Center C) _ _ (reverseBraiding (Center C))
    (fromMop C) _ fromMop_μ_comp_map_braiding

/-- The monoidal structure bundled in `toMopBraided` is the `Monoidal` instance of `toMop`, so the
computation rules `toMop_μ_f`, `toMop_δ_f`, `toMop_ε_f` and `toMop_η_f` apply to it. -/
@[simp]
theorem toMopBraided_toMonoidal :
    (toMopBraided (C := C)).toMonoidal = (inferInstance : (toMop C).Monoidal) :=
  (rfl)

/-- The monoidal structure bundled in `fromMopBraided` is the `Monoidal` instance of `fromMop`, so
the computation rules `fromMop_μ_f`, `fromMop_δ_f`, `fromMop_ε_f` and `fromMop_η_f` apply to it. -/
@[simp]
theorem fromMopBraided_toMonoidal :
    (fromMopBraided (C := C)).toMonoidal = (inferInstance : (fromMop C).Monoidal) :=
  (rfl)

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
    · simp only [comp_f_unmop, toMop_μ_f_unmop, toMop_map_f,
        braiding_hom_f']
      simp [tensor_fst, toMop_obj_fst, unmop_tensorObj, unmop_mop]
    · simp only [comp_f_unmop, toMop_braiding_hom_f_unmop, toMop_μ_f_unmop]
      simp only [tensor_fst, toMop_obj_fst, unmop_tensorObj, unmop_mop]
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
