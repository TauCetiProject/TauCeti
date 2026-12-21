/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Hom
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Dual

/-!
# The regular dual of modules over a preadditive category

For an essentially small preadditive category `C`, maps into the regular bimodule `_C C_C`
define the contravariant **regular dual**
`TauCeti.ModCat.dualRegular C : (ModCat C)ᵒᵖ ⥤ ModCat Cᵒᵖ`, sending a left `C`-module `F`
to the right `C`-module `F^∨ = (X ↦ Hom(F, Hom(-, X)))`. It is the bimodule Hom functor
`TauCeti.ModCat.Bimod.homLeft` at the regular bimodule, and is defined on all of `ModCat C`.
Its value at `X` is identified with the group of maps `F ⟶ Hom(-, X)` by
`TauCeti.ModCat.dualRegularObjObjEquiv`.

On finitely generated projective modules the regular dual agrees with the smallness-free
duality `TauCeti.ModCat.projDualFunctor : (proj C)ᵒᵖ ⥤ proj Cᵒᵖ`
(`TauCeti.ModCat.projDualFunctorCompιIso`). Consequently the regular dual of a finitely
generated projective is again finitely generated projective
(`TauCeti.ModCat.proj_dualRegular_obj`), and the regular dual of a representable `Hom(-, X)` is
the opposite representable `Hom(X, -)` (`TauCeti.ModCat.yonedaOpCompDualRegularIso`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, p. 31: the dual
  `F* = Ab^𝒱(F, 𝒱)` of a left module `F`, with values in the regular bimodule `𝒱`.
-/

public section

open CategoryTheory Opposite

noncomputable section

universe v u

namespace TauCeti.ModCat

variable (C : Type u) [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- The regular dual `F ↦ Hom(F, _C C_C)` of left modules over `C`: the right `C`-module
`F^∨` has value `Hom(F, Hom(-, X))` at `X`. -/
abbrev dualRegular : (ModCat.{v} C)ᵒᵖ ⥤ ModCat.{v} Cᵒᵖ :=
  Bimod.homLeft (regularBimod C)

variable {C}

-- The left slice of the regular bimodule, typed as a value of `leftSlices` so that it composes
-- with the maps `(leftSlices _).map g` produced by `Bimod.homLeftObjObjEquiv_obj_map`.
private def regularSliceIso (X : C) :
    (Bimod.leftSlices (regularBimod C)).obj (op (op X)) ≅ (yoneda C).obj X :=
  linearRegularBimodSliceLeftIso ℤ C X

omit [EssentiallySmall.{v} C] in
private theorem regularSliceIso_hom_hom_app (X : C) (Z : Cᵒᵖ) :
    (regularSliceIso X).hom.hom.app Z = 𝟙 (AddCommGrpCat.of (Z.unop ⟶ X)) :=
  linearRegularBimodSliceLeftIso_hom_hom_app ℤ C X Z

omit [EssentiallySmall.{v} C] in
private theorem leftSlices_map_comp_regularSliceIso_hom {X Y : C} (g : X ⟶ Y) :
    (Bimod.leftSlices (regularBimod C)).map g.op.op ≫ (regularSliceIso Y).hom =
      (regularSliceIso X).hom ≫ (yoneda C).map g := by
  ext Z h
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    regularSliceIso_hom_hom_app, Bimod.leftSlices_map_hom_app_eq_sliceRight_obj_map]
  -- Both sides compose with identities of `AddCommGrpCat`, and `Hom(-, Y)` acts by
  -- postcomposition; what remains is the right regular action `h ↦ h ≫ g`.
  exact linearRegularBimod_sliceRight_obj_map_apply ℤ C Z.unop g.op.op h

/-- The value of the regular dual of `F` at `X` is the group of maps from `F` to the
representable `Hom(-, X)`. -/
def dualRegularObjObjEquiv (F : (ModCat.{v} C)ᵒᵖ) (X : C) :
    ((dualRegular C).obj F).obj.obj (op (op X)) ≃+ (F.unop ⟶ (yoneda C).obj X) :=
  (Bimod.homLeftObjObjEquiv (regularBimod C) F (op (op X))).trans
    -- Postcomposition with `regularSliceIso X`; its source is the left slice only up to
    -- unfolding `leftSlices`, so the laws are written as terms instead of by `simp`.
    { toFun x := x ≫ (regularSliceIso X).hom
      invFun y := y ≫ (regularSliceIso X).inv
      left_inv x := (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (regularSliceIso X).hom_inv_id).trans (Category.comp_id x))
      right_inv y := (Category.assoc _ _ _).trans
        ((congrArg (y ≫ ·) (regularSliceIso X).inv_hom_id).trans (Category.comp_id y))
      map_add' x y := Preadditive.add_comp _ _ _ x y _ }

private theorem dualRegularObjObjEquiv_apply (F : (ModCat.{v} C)ᵒᵖ) (X : C)
    (x : ((dualRegular C).obj F).obj.obj (op (op X))) :
    dualRegularObjObjEquiv F X x =
      Bimod.homLeftObjObjEquiv (regularBimod C) F (op (op X)) x ≫ (regularSliceIso X).hom :=
  (rfl)

/-- The right module action on the regular dual postcomposes with Yoneda. -/
@[simp]
theorem dualRegularObjObjEquiv_obj_map (F : (ModCat.{v} C)ᵒᵖ) {X Y : C} (g : X ⟶ Y)
    (x : ((dualRegular C).obj F).obj.obj (op (op X))) :
    dualRegularObjObjEquiv F Y (((dualRegular C).obj F).obj.map g.op.op x) =
      dualRegularObjObjEquiv F X x ≫ (yoneda C).map g := by
  rw [dualRegularObjObjEquiv_apply, dualRegularObjObjEquiv_apply,
    Bimod.homLeftObjObjEquiv_obj_map]
  -- The source of `(leftSlices _).map g.op.op` is the left slice only up to unfolding
  -- `leftSlices`, so `Category.assoc` is applied as a term rather than by rewriting.
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (leftSlices_map_comp_regularSliceIso_hom g)).trans
      (Category.assoc _ _ _).symm)

/-- The regular dual of a morphism of modules acts by precomposition. -/
@[simp]
theorem dualRegularObjObjEquiv_map_app {F F' : (ModCat.{v} C)ᵒᵖ} (f : F ⟶ F') (X : C)
    (x : ((dualRegular C).obj F).obj.obj (op (op X))) :
    dualRegularObjObjEquiv F' X (((dualRegular C).map f).hom.app (op (op X)) x) =
      f.unop ≫ dualRegularObjObjEquiv F X x := by
  rw [dualRegularObjObjEquiv_apply, dualRegularObjObjEquiv_apply,
    Bimod.homLeftObjObjEquiv_map_app]
  -- As above, the composite is typed through the left slice only up to unfolding.
  exact Category.assoc _ _ _

section Proj

-- The values of `projDualFunctor C` at `P` and of the regular dual at `P` are both identified
-- with the maps `P ⟶ Hom(-, X)`.
private def projDualValueAddEquiv (P : (proj C).FullSubcategory) (Y : Cᵒᵖᵒᵖ) :
    ((projDualFunctor C).obj (op P)).obj.obj.obj Y ≃+
      ((dualRegular C).obj (op P.obj)).obj.obj Y :=
  (projDualValueEquiv P Y.unop.unop).trans (dualRegularObjObjEquiv (op P.obj) Y.unop.unop).symm

private theorem dualRegularObjObjEquiv_projDualValueAddEquiv (P : (proj C).FullSubcategory)
    (X : C) (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X))) :
    dualRegularObjObjEquiv (op P.obj) X (projDualValueAddEquiv P (op (op X)) a) =
      projDualValueEquiv P X a := by
  simp [projDualValueAddEquiv]

private theorem projDualValueAddEquiv_obj_map (P : (proj C).FullSubcategory) {X Y : C}
    (g : X ⟶ Y) (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X))) :
    projDualValueAddEquiv P (op (op Y)) (((projDualFunctor C).obj (op P)).obj.obj.map g.op.op a) =
      ((dualRegular C).obj (op P.obj)).obj.map g.op.op (projDualValueAddEquiv P (op (op X)) a) := by
  apply (dualRegularObjObjEquiv (op P.obj) Y).injective
  rw [dualRegularObjObjEquiv_projDualValueAddEquiv, dualRegularObjObjEquiv_obj_map,
    dualRegularObjObjEquiv_projDualValueAddEquiv, projDualValueEquiv_obj_map]

private theorem projDualValueAddEquiv_map_app {P Q : (proj C).FullSubcategory} (f : P ⟶ Q)
    (X : C) (a : ((projDualFunctor C).obj (op Q)).obj.obj.obj (op (op X))) :
    projDualValueAddEquiv P (op (op X)) (((projDualFunctor C).map f.op).hom.hom.app (op (op X)) a) =
      ((dualRegular C).map f.hom.op).hom.app (op (op X))
        (projDualValueAddEquiv Q (op (op X)) a) := by
  apply (dualRegularObjObjEquiv (op P.obj) X).injective
  rw [dualRegularObjObjEquiv_projDualValueAddEquiv, dualRegularObjObjEquiv_map_app,
    dualRegularObjObjEquiv_projDualValueAddEquiv, projDualValueEquiv_map_app, Quiver.Hom.unop_op]

private def projDualObjIso (P : (proj C).FullSubcategory) :
    ((projDualFunctor C).obj (op P)).obj ≅ (dualRegular C).obj (op P.obj) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun Y ↦ (projDualValueAddEquiv P Y).toAddCommGrpIso)
    (fun g ↦ AddCommGrpCat.ext fun a ↦ projDualValueAddEquiv_obj_map P g.unop.unop a))

variable (C) in
/-- On finitely generated projective modules, the regular dual is the duality
`projDualFunctor C`: both send `P` to the right module `X ↦ Hom(P, Hom(-, X))`. -/
def projDualFunctorCompιIso :
    projDualFunctor C ⋙ (proj Cᵒᵖ).ι ≅ (proj C).ι.op ⋙ dualRegular C :=
  NatIso.ofComponents (fun P ↦ projDualObjIso P.unop) (fun f ↦ by
    ext Y a
    exact projDualValueAddEquiv_map_app f.unop Y.unop.unop a)

/-- The comparison `projDualFunctorCompιIso` sends an element of `P^∨` at `X`, viewed as a map
`P ⟶ Hom(-, X)`, to the element of the regular dual given by the same map. -/
@[simp]
theorem projDualFunctorCompιIso_hom_app_hom_app_apply (P : (proj C).FullSubcategory) (X : C)
    (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X))) :
    ConcreteCategory.hom (X := ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X)))
        (Y := ((dualRegular C).obj (op P.obj)).obj.obj (op (op X)))
        (((projDualFunctorCompιIso C).hom.app (op P)).hom.app (op (op X))) a =
      (dualRegularObjObjEquiv (op P.obj) X).symm (projDualValueEquiv P X a) :=
  (rfl)

/-- The inverse of `projDualFunctorCompιIso` sends an element of the regular dual of `P` at `X`,
viewed as a map `P ⟶ Hom(-, X)`, to the element of `P^∨` given by the same map. -/
@[simp]
theorem projDualFunctorCompιIso_inv_app_hom_app_apply (P : (proj C).FullSubcategory) (X : C)
    (a : ((dualRegular C).obj (op P.obj)).obj.obj (op (op X))) :
    ConcreteCategory.hom (X := ((dualRegular C).obj (op P.obj)).obj.obj (op (op X)))
        (Y := ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X)))
        (((projDualFunctorCompιIso C).inv.app (op P)).hom.app (op (op X))) a =
      (projDualValueEquiv P X).symm (dualRegularObjObjEquiv (op P.obj) X a) :=
  (rfl)

/-- The regular dual of a finitely generated projective module is finitely generated
projective. -/
theorem proj_dualRegular_obj {F : ModCat.{v} C} (hF : proj C F) :
    proj Cᵒᵖ ((dualRegular C).obj (op F)) := by
  obtain ⟨Q, hQ, ⟨r⟩⟩ :=
    proj_iff_exists_retract_finiteFree.1 ((projDualFunctor C).obj (op ⟨F, hF⟩)).property
  exact proj_iff_exists_retract_finiteFree.2
    ⟨Q, hQ, ⟨((projDualFunctorCompιIso C).app (op ⟨F, hF⟩)).symm.retract.trans r⟩⟩

variable (C) in
/-- The regular dual of the representable `Hom(-, X)` is the opposite representable
`Hom(X, -)`, naturally in `X`. -/
def yonedaOpCompDualRegularIso : (yoneda C).op ⋙ dualRegular C ≅ yoneda Cᵒᵖ :=
  -- `projYoneda C` is `yoneda C` with values in `proj C`, so its composite with the inclusion
  -- is `yoneda C` by definition, on both sides.
  Functor.isoWhiskerLeft (projYoneda C).op (projDualFunctorCompιIso C).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight projDualYonedaIso (proj Cᵒᵖ).ι

/-- The comparison `yonedaOpCompDualRegularIso` sends a map `Hom(-, X) ⟶ Hom(-, Y)` to the
corresponding morphism `X ⟶ Y`, viewed in `Cᵒᵖ`. -/
@[simp]
theorem yonedaOpCompDualRegularIso_hom_app_apply (X Y : C)
    (a : ((dualRegular C).obj (op ((yoneda C).obj X))).obj.obj (op (op Y))) :
    ConcreteCategory.hom (X := ((dualRegular C).obj (op ((yoneda C).obj X))).obj.obj (op (op Y)))
        (Y := (preadditiveYoneda.obj (op X)).obj (op (op Y)))
        (((yonedaOpCompDualRegularIso C).hom.app (op X)).hom.app (op (op Y))) a =
      (yonedaHomEquiv (dualRegularObjObjEquiv (op ((yoneda C).obj X)) Y a)).op := by
  have h := projDualYonedaIso_hom_app_apply X Y
    (ConcreteCategory.hom
      (X := ((dualRegular C).obj (op ((projYoneda C).obj X).obj)).obj.obj (op (op Y)))
      (Y := ((projDualFunctor C).obj (op ((projYoneda C).obj X))).obj.obj.obj (op (op Y)))
      (((projDualFunctorCompιIso C).inv.app (op ((projYoneda C).obj X))).hom.app (op (op Y))) a)
  rw [projDualFunctorCompιIso_inv_app_hom_app_apply, AddEquiv.apply_symm_apply] at h
  -- The component of `yonedaOpCompDualRegularIso` is the inverse component of
  -- `projDualFunctorCompιIso`, followed by an identity and the component of `projDualYonedaIso`.
  exact h

end Proj

end TauCeti.ModCat
