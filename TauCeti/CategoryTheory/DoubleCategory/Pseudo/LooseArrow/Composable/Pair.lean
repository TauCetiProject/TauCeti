/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic

/-!
# Composable pairs of loose arrows under commuting functors

Given functors `F₀ : D ⥤ E` and `F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with the
source and target functors (`F₁ ⋙ src E = src D ⋙ F₀` and `F₁ ⋙ tgt E = tgt D ⋙ F₀`), the
category `ComposablePair D` of composable pairs of loose arrows inherits an induced functor
`ComposablePair.mapOfComm`, natural transformations `ComposablePair.natTransOfComm` from
compatible lifts along `src` and `tgt`, and isomorphism preservation
`ComposablePair.isIso_natTransOfComm`.

## Main declarations

* `TauCeti.LooseArrow.isHomLift_map_of_comm`: transport of `Functor.IsHomLift` along strictly
  commuting functor pairs.
* `TauCeti.LooseArrow.isIso_of_isHomLift_src`: invertibility of a tight natural transformation
  from invertibility of a `src`-lifting natural transformation on `LooseArrow`.
* `TauCeti.LooseArrow.ComposablePair.mapOfComm`, `ComposablePair.natTransOfComm`,
  `ComposablePair.isIso_natTransOfComm`: functoriality, naturality, and isomorphism preservation
  for composable pairs.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and §8.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Generic lift transport and tight invertibility -/

section LiftHelpers

/-- Transport `Functor.IsHomLift` along arbitrary functors commuting strictly with projection
functors `π₁` and `π₂`. -/
theorem isHomLift_map_of_comm
    {C₁ : Type*} [Category* C₁] {D₁ : Type*} [Category* D₁]
    {C₂ : Type*} [Category* C₂] {D₂ : Type*} [Category* D₂]
    (π₁ : C₁ ⥤ D₁) (π₂ : C₂ ⥤ D₂) {F₀ : D₁ ⥤ D₂} {F₁ : C₁ ⥤ C₂}
    (hF : F₁ ⋙ π₂ = π₁ ⋙ F₀)
    {X Y : C₁} {R S : D₁} {f : R ⟶ S} {φ : X ⟶ Y}
    (h : π₁.IsHomLift f φ) :
    π₂.IsHomLift (F₀.map f) (F₁.map φ) := by
  subst_hom_lift π₁ f φ
  refine IsHomLift.of_fac' π₂ (F₀.map (π₁.map φ)) (F₁.map φ)
    (Functor.congr_obj hF X) (Functor.congr_obj hF Y) ?_
  simpa only [Functor.comp_map] using Functor.congr_hom hF φ

/-- If `τ₁ : F₁ ⟶ F₁'` is an isomorphism whose components lift `τ₀ : F₀ ⟶ F₀'` along `src`,
then `τ₀` is also an isomorphism. -/
theorem isIso_of_isHomLift_src
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {F₀ F₀' : D ⥤ E}
    {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁') [IsIso τ₁]
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X)) :
    IsIso τ₀ := by
  have : ∀ a : D, IsIso (τ₀.app a) := fun a => by
    have : (PseudoDoubleCategory.src E).IsHomLift (τ₀.app a) (τ₁.app ((unit D).obj a)) :=
      hτsrc ((unit D).obj a)
    exact IsHomLift.isIso_of_lift_isIso (PseudoDoubleCategory.src E)
      (τ₀.app a) (τ₁.app ((unit D).obj a))
  exact NatIso.isIso_of_isIso_app τ₀

end LiftHelpers

/-! ### Internal cell-transport helpers -/

namespace Internal

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Transport the cell of `F₁.map φ₀` to frames `(F₀.map φ₀.left, F₀.map φ₀.right)` along strict
`src`/`tgt` commutation. -/
def mapOfCommCell
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {X₀ Y₀ : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ₀ : X₀ ⟶ Y₀) :
    Cell
      ((F₁.obj X₀).loose.cast (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀))
      ((F₁.obj Y₀).loose.cast (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFtgt Y₀))
      (F₀.map φ₀.left) (F₀.map φ₀.right) :=
  (F₁.map φ₀).cell.castEndpoints
    (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀)
    (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFtgt Y₀)
    ((conj_eqToHom_iff_heq _ _
      (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc Y₀)).mp
      (Functor.congr_hom hFsrc φ₀))
    ((conj_eqToHom_iff_heq _ _
      (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt Y₀)).mp
      (Functor.congr_hom hFtgt φ₀))

/-- `mapOfCommCell` agrees heterogeneously with `(F₁.map φ₀).cell`. -/
theorem mapOfCommCell_heq
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {X₀ Y₀ : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ₀ : X₀ ⟶ Y₀) :
    mapOfCommCell hFsrc hFtgt φ₀ ≍ (F₁.map φ₀).cell :=
  Cell.castEndpoints_heq _ _ _ _ _ _ _

/-- Identity preservation for `mapOfCommCell`. -/
theorem mapOfCommCell_id_heq
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (X₀ : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    mapOfCommCell hFsrc hFtgt (𝟙 X₀) ≍
      cellId ((F₁.obj X₀).loose.cast (Functor.congr_obj hFsrc X₀)
        (Functor.congr_obj hFtgt X₀)) := by
  refine (mapOfCommCell_heq hFsrc hFtgt (𝟙 X₀)).trans ?_
  rw [Functor.map_id, id_cell]
  exact (cellId_cast_heq _ _ _).symm

/-- Functor composition helper for cells transported by `mapOfComm`. -/
theorem mapOfComm_cell_comp
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {X₀ Y₀ Z₀ : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ₀ : X₀ ⟶ Y₀) (ψ₀ : Y₀ ⟶ Z₀) :
    mapOfCommCell hFsrc hFtgt (φ₀ ≫ ψ₀) ≍
      vcomp (mapOfCommCell hFsrc hFtgt φ₀) (mapOfCommCell hFsrc hFtgt ψ₀) rfl rfl := by
  refine (mapOfCommCell_heq hFsrc hFtgt (φ₀ ≫ ψ₀)).trans ?_
  rw [Functor.map_comp, comp_cell]
  exact vcomp_heq_vcomp_of_heq
    (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀)
    (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFtgt Y₀)
    (Functor.congr_obj hFsrc Z₀) (Functor.congr_obj hFtgt Z₀)
    (Loose.cast_heq _ _ _).symm (Loose.cast_heq _ _ _).symm (Loose.cast_heq _ _ _).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc Y₀)).mp
      (Functor.congr_hom hFsrc φ₀))
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt Y₀)).mp
      (Functor.congr_hom hFtgt φ₀))
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFsrc Z₀)).mp
      (Functor.congr_hom hFsrc ψ₀))
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt Y₀) (Functor.congr_obj hFtgt Z₀)).mp
      (Functor.congr_hom hFtgt ψ₀))
    (mapOfCommCell_heq hFsrc hFtgt φ₀).symm (mapOfCommCell_heq hFsrc hFtgt ψ₀).symm
    rfl rfl rfl rfl

/-- Cell transport helper for functoriality of `mapOfComm` under composition. -/
theorem mapOfComm_comp_cell_heq
    {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
    {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    {G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₃, v₃, w₃, x₃} K}
    {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {M : C₁ ⥤ C₂}
    {π₁ : C₁ ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D} {π₂ : C₂ ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hM : M ⋙ π₂ = π₁ ⋙ F₁)
    {X Y : C₁} (φ : X ⟶ Y)
    {a b c d : K} {m₁ : Loose a b} {n₁ : Loose c d} {f₁ : a ⟶ c} {g₁ : b ⟶ d}
    {a' b' c' d' : K} {m₂ : Loose a' b'} {n₂ : Loose c' d'} {f₂ : a' ⟶ c'} {g₂ : b' ⟶ d'}
    {c₁ : Cell m₁ n₁ f₁ g₁} {c₂ : Cell m₂ n₂ f₂ g₂}
    (hc₁ : c₁ ≍ (G₁.map (π₂.map (M.map φ))).cell)
    (hc₂ : c₂ ≍ ((F₁ ⋙ G₁).map (π₁.map φ)).cell) :
    c₁ ≍ c₂ := by
  have hG := congrArg G₁.map (Functor.congr_hom hM φ)
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hG
  have hcell := hom_cell_heq_of_heq
    (congrArg G₁.obj (Functor.congr_obj hM X))
    (congrArg G₁.obj (Functor.congr_obj hM Y))
    ((conj_eqToHom_iff_heq' _ _ _ _).mp hG)
  exact (hc₁.trans hcell).trans hc₂.symm

/-- Transport the cell of `τ₁.app X₀` to frames `(τ₀.app X₀.src, τ₀.app X₀.tgt)` along
`src`/`tgt` lift witnesses. -/
def natTransOfCommCell
    {F₀ F₀' : D ⥤ E}
    {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
    (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))
    (X₀ : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    Cell
      ((F₁.obj X₀).loose.cast (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀))
      ((F₁'.obj X₀).loose.cast (Functor.congr_obj hFsrc' X₀) (Functor.congr_obj hFtgt' X₀))
      (τ₀.app X₀.src) (τ₀.app X₀.tgt) :=
  (τ₁.app X₀).cell.castEndpoints
    (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀)
    (Functor.congr_obj hFsrc' X₀) (Functor.congr_obj hFtgt' X₀)
    ((conj_eqToHom_iff_heq _ _
        (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc' X₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app X₀.src) (τ₁.app X₀) (hτsrc X₀)))
    ((conj_eqToHom_iff_heq _ _
        (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt' X₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app X₀.tgt) (τ₁.app X₀) (hτtgt X₀)))

/-- `natTransOfCommCell` agrees heterogeneously with `(τ₁.app X₀).cell`. -/
theorem natTransOfCommCell_heq
    {F₀ F₀' : D ⥤ E}
    {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
    (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))
    (X₀ : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    natTransOfCommCell hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X₀ ≍ (τ₁.app X₀).cell :=
  Cell.castEndpoints_heq _ _ _ _ _ _ _

/-- Naturality helper for cells transported by `natTransOfComm`. -/
theorem natTransOfComm_cell_naturality
    {F₀ F₀' : D ⥤ E}
    {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
    (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))
    {X₀ Y₀ : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ₀ : X₀ ⟶ Y₀) :
    vcomp (mapOfCommCell hFsrc hFtgt φ₀)
        (natTransOfCommCell hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt Y₀) rfl rfl ≍
      vcomp (natTransOfCommCell hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X₀)
        (mapOfCommCell hFsrc' hFtgt' φ₀) rfl rfl := by
  have hL := vcomp_heq_vcomp_of_heq
    (Functor.congr_obj hFsrc X₀).symm (Functor.congr_obj hFtgt X₀).symm
    (Functor.congr_obj hFsrc Y₀).symm (Functor.congr_obj hFtgt Y₀).symm
    (Functor.congr_obj hFsrc' Y₀).symm (Functor.congr_obj hFtgt' Y₀).symm
    (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc Y₀)).mp
      (Functor.congr_hom hFsrc φ₀)).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt Y₀)).mp
      (Functor.congr_hom hFtgt φ₀)).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFsrc' Y₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app Y₀.src) (τ₁.app Y₀) (hτsrc Y₀))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt Y₀) (Functor.congr_obj hFtgt' Y₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app Y₀.tgt) (τ₁.app Y₀) (hτtgt Y₀))).symm
    (mapOfCommCell_heq hFsrc hFtgt φ₀)
    (natTransOfCommCell_heq hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt Y₀)
    rfl rfl rfl rfl
  have hR := vcomp_heq_vcomp_of_heq
    (Functor.congr_obj hFsrc X₀).symm (Functor.congr_obj hFtgt X₀).symm
    (Functor.congr_obj hFsrc' X₀).symm (Functor.congr_obj hFtgt' X₀).symm
    (Functor.congr_obj hFsrc' Y₀).symm (Functor.congr_obj hFtgt' Y₀).symm
    (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc' X₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app X₀.src) (τ₁.app X₀) (hτsrc X₀))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt' X₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app X₀.tgt) (τ₁.app X₀) (hτtgt X₀))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc' X₀) (Functor.congr_obj hFsrc' Y₀)).mp
      (Functor.congr_hom hFsrc' φ₀)).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt' X₀) (Functor.congr_obj hFtgt' Y₀)).mp
      (Functor.congr_hom hFtgt' φ₀)).symm
    (natTransOfCommCell_heq hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X₀)
    (mapOfCommCell_heq hFsrc' hFtgt' φ₀)
    rfl rfl rfl rfl
  have hnat : (F₁.map φ₀ ≫ τ₁.app Y₀).cell ≍ (τ₁.app X₀ ≫ F₁'.map φ₀).cell := by
    rw [τ₁.naturality φ₀]
  exact (hL.trans hnat).trans hR.symm

end Internal

/-! ### Induced functors and natural transformations on composable pairs -/

section Pair

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

section Map

variable {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
  (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)

/-- Functor on `ComposablePair` induced by functors `F₀ : D ⥤ E` and
`F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with `src` and `tgt`. -/
@[expose]
def ComposablePair.mapOfComm :
    ComposablePair.{u₁, v₁, w₁, x₁} D ⥤ ComposablePair.{u₂, v₂, w₂, x₂} E where
  obj X :=
    { left := F₀.obj X.left
      mid := F₀.obj X.mid
      right := F₀.obj X.right
      fstLoose := (F₁.obj ((ComposablePair.fst D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
      sndLoose := (F₁.obj ((ComposablePair.snd D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _) }
  map φ :=
    { left := F₀.map φ.left
      mid := F₀.map φ.mid
      right := F₀.map φ.right
      fstCell := Internal.mapOfCommCell hFsrc hFtgt ((ComposablePair.fst D).map φ)
      sndCell := Internal.mapOfCommCell hFsrc hFtgt ((ComposablePair.snd D).map φ) }
  map_id X :=
    ComposablePair.Hom.ext' (F₀.map_id X.left) (F₀.map_id X.mid) (F₀.map_id X.right)
      (Internal.mapOfCommCell_id_heq hFsrc hFtgt ((ComposablePair.fst D).obj X))
      (Internal.mapOfCommCell_id_heq hFsrc hFtgt ((ComposablePair.snd D).obj X))
  map_comp := fun {_ _ _} φ ψ =>
    ComposablePair.Hom.ext'
      (F₀.map_comp φ.left ψ.left) (F₀.map_comp φ.mid ψ.mid) (F₀.map_comp φ.right ψ.right)
      (Internal.mapOfComm_cell_comp hFsrc hFtgt
        ((ComposablePair.fst D).map φ) ((ComposablePair.fst D).map ψ))
      (Internal.mapOfComm_cell_comp hFsrc hFtgt
        ((ComposablePair.snd D).map φ) ((ComposablePair.snd D).map ψ))

@[simp]
theorem ComposablePair.mapOfComm_obj_left (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).left = F₀.obj X.left := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_obj_mid (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).mid = F₀.obj X.mid := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_obj_right (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).right = F₀.obj X.right := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_map_left {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).left = F₀.map φ.left := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_map_mid {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).mid = F₀.map φ.mid := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_map_right {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).right = F₀.map φ.right := (rfl)

/-- The first loose arrow of `(ComposablePair.mapOfComm hFsrc hFtgt).obj X` agrees
heterogeneously with that of `F₁.obj ((ComposablePair.fst D).obj X)`. -/
theorem ComposablePair.mapOfComm_obj_fstLoose_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).fstLoose ≍
      (F₁.obj ((ComposablePair.fst D).obj X)).loose := by
  dsimp only [ComposablePair.mapOfComm]
  exact Loose.cast_heq _ _ _

/-- The second loose arrow of `(ComposablePair.mapOfComm hFsrc hFtgt).obj X` agrees
heterogeneously with that of `F₁.obj ((ComposablePair.snd D).obj X)`. -/
theorem ComposablePair.mapOfComm_obj_sndLoose_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).sndLoose ≍
      (F₁.obj ((ComposablePair.snd D).obj X)).loose := by
  dsimp only [ComposablePair.mapOfComm]
  exact Loose.cast_heq _ _ _

/-- The first cell of `(ComposablePair.mapOfComm hFsrc hFtgt).map φ` agrees heterogeneously with
that of `F₁.map ((ComposablePair.fst D).map φ)`. -/
theorem ComposablePair.mapOfComm_map_fstCell_heq {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).fstCell ≍
      (F₁.map ((ComposablePair.fst D).map φ)).cell :=
  Internal.mapOfCommCell_heq hFsrc hFtgt ((ComposablePair.fst D).map φ)

/-- The second cell of `(ComposablePair.mapOfComm hFsrc hFtgt).map φ` agrees heterogeneously with
that of `F₁.map ((ComposablePair.snd D).map φ)`. -/
theorem ComposablePair.mapOfComm_map_sndCell_heq {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).sndCell ≍
      (F₁.map ((ComposablePair.snd D).map φ)).cell :=
  Internal.mapOfCommCell_heq hFsrc hFtgt ((ComposablePair.snd D).map φ)

/-- `ComposablePair.mapOfComm` commutes strictly with `fst`. -/
theorem ComposablePair.mapOfComm_comp_fst :
    ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.fst E =
      ComposablePair.fst D ⋙ F₁ := by
  have hobj : ∀ X : ComposablePair D,
      (ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.fst E).obj X =
        (ComposablePair.fst D ⋙ F₁).obj X := fun X =>
    LooseArrow.ext'
      (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj X)).symm
      (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj X)).symm
      (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact LooseArrow.hom_hext (hobj X) (hobj Y)
    ((conj_eqToHom_iff_heq _ _
        (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj X))
        (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj Y))).mp
      (Functor.congr_hom hFsrc ((ComposablePair.fst D).map φ))).symm
    ((conj_eqToHom_iff_heq _ _
        (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj X))
        (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj Y))).mp
      (Functor.congr_hom hFtgt ((ComposablePair.fst D).map φ))).symm
    (ComposablePair.mapOfComm_map_fstCell_heq hFsrc hFtgt φ)

/-- `ComposablePair.mapOfComm` commutes strictly with `snd`. -/
theorem ComposablePair.mapOfComm_comp_snd :
    ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.snd E =
      ComposablePair.snd D ⋙ F₁ := by
  have hobj : ∀ X : ComposablePair D,
      (ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.snd E).obj X =
        (ComposablePair.snd D ⋙ F₁).obj X := fun X =>
    LooseArrow.ext'
      (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj X)).symm
      (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj X)).symm
      (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact LooseArrow.hom_hext (hobj X) (hobj Y)
    ((conj_eqToHom_iff_heq _ _
        (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj X))
        (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj Y))).mp
      (Functor.congr_hom hFsrc ((ComposablePair.snd D).map φ))).symm
    ((conj_eqToHom_iff_heq _ _
        (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj X))
        (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj Y))).mp
      (Functor.congr_hom hFtgt ((ComposablePair.snd D).map φ))).symm
    (ComposablePair.mapOfComm_map_sndCell_heq hFsrc hFtgt φ)

end Map

section IdComp

/-- `ComposablePair.mapOfComm` on identity functors is the identity functor. -/
theorem ComposablePair.mapOfComm_id (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    ComposablePair.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl =
      𝟭 (ComposablePair D) := by
  have hobj : ∀ X : ComposablePair D,
      (ComposablePair.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D)
        (F₁ := 𝟭 (LooseArrow D)) rfl rfl).obj X = X := fun X =>
    ComposablePair.ext' rfl rfl rfl
      (ComposablePair.mapOfComm_obj_fstLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
      (ComposablePair.mapOfComm_obj_sndLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposablePair.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl
    (ComposablePair.mapOfComm_map_fstCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)
    (ComposablePair.mapOfComm_map_sndCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)

/-- `ComposablePair.mapOfComm` respects composition of commuting functor pairs. -/
theorem ComposablePair.mapOfComm_comp
    {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
    {F₀ : D ⥤ E} {F₁ : LooseArrow D ⥤ LooseArrow E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {G₀ : E ⥤ K} {G₁ : LooseArrow E ⥤ LooseArrow K}
    (hGsrc : G₁ ⋙ PseudoDoubleCategory.src K = PseudoDoubleCategory.src E ⋙ G₀)
    (hGtgt : G₁ ⋙ PseudoDoubleCategory.tgt K = PseudoDoubleCategory.tgt E ⋙ G₀) :
    ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.mapOfComm hGsrc hGtgt =
      ComposablePair.mapOfComm (D := D) (E := K) (F₀ := F₀ ⋙ G₀) (F₁ := F₁ ⋙ G₁)
        (by rw [Functor.assoc, hGsrc, ← Functor.assoc, hFsrc, Functor.assoc])
        (by rw [Functor.assoc, hGtgt, ← Functor.assoc, hFtgt, Functor.assoc]) := by
  have hsrc : (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.src K =
      PseudoDoubleCategory.src D ⋙ (F₀ ⋙ G₀) := by
    rw [Functor.assoc, hGsrc, ← Functor.assoc, hFsrc, Functor.assoc]
  have htgt : (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.tgt K =
      PseudoDoubleCategory.tgt D ⋙ (F₀ ⋙ G₀) := by
    rw [Functor.assoc, hGtgt, ← Functor.assoc, hFtgt, Functor.assoc]
  have hobj : ∀ X : ComposablePair D,
      (ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.mapOfComm hGsrc hGtgt).obj X =
        (ComposablePair.mapOfComm hsrc htgt).obj X := fun X =>
    ComposablePair.ext' rfl rfl rfl
      (((ComposablePair.mapOfComm_obj_fstLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X)))).trans
        (ComposablePair.mapOfComm_obj_fstLoose_heq hsrc htgt X).symm)
      (((ComposablePair.mapOfComm_obj_sndLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X)))).trans
        (ComposablePair.mapOfComm_obj_sndLoose_heq hsrc htgt X).symm)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposablePair.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl
    (Internal.mapOfComm_comp_cell_heq (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) φ
      (ComposablePair.mapOfComm_map_fstCell_heq hGsrc hGtgt _)
      (ComposablePair.mapOfComm_map_fstCell_heq hsrc htgt φ))
    (Internal.mapOfComm_comp_cell_heq (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) φ
      (ComposablePair.mapOfComm_map_sndCell_heq hGsrc hGtgt _)
      (ComposablePair.mapOfComm_map_sndCell_heq hsrc htgt φ))

end IdComp

section NatTrans

variable {F₀ F₀' : D ⥤ E}
  {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
  (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
  (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
  (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')

/-- Natural transformation between `ComposablePair.mapOfComm` functors induced by
`τ₀ : F₀ ⟶ F₀'` and `τ₁ : F₁ ⟶ F₁'` whose components lift `τ₀` along `src` and `tgt`. -/
def ComposablePair.natTransOfComm (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X)) :
    ComposablePair.mapOfComm hFsrc hFtgt ⟶ ComposablePair.mapOfComm hFsrc' hFtgt' where
  app X :=
    { left := τ₀.app X.left
      mid := τ₀.app X.mid
      right := τ₀.app X.right
      fstCell := Internal.natTransOfCommCell
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposablePair.fst D).obj X)
      sndCell := Internal.natTransOfCommCell
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposablePair.snd D).obj X) }
  naturality := fun {_ _} φ =>
    ComposablePair.Hom.ext'
      (τ₀.naturality φ.left) (τ₀.naturality φ.mid) (τ₀.naturality φ.right)
      (Internal.natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposablePair.fst D).map φ))
      (Internal.natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposablePair.snd D).map φ))

section

variable (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
  (hτsrc : ∀ X : LooseArrow D, (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
  (hτtgt : ∀ X : LooseArrow D, (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))

@[simp]
theorem ComposablePair.natTransOfComm_app_left (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).left =
      τ₀.app X.left := (rfl)

@[simp]
theorem ComposablePair.natTransOfComm_app_mid (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).mid =
      τ₀.app X.mid := (rfl)

@[simp]
theorem ComposablePair.natTransOfComm_app_right (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).right =
      τ₀.app X.right := (rfl)

/-- The first cell of `(ComposablePair.natTransOfComm ...).app X` agrees heterogeneously with
that of `τ₁.app ((ComposablePair.fst D).obj X)`. -/
theorem ComposablePair.natTransOfComm_app_fstCell_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).fstCell ≍
      (τ₁.app ((ComposablePair.fst D).obj X)).cell :=
  Internal.natTransOfCommCell_heq
    hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposablePair.fst D).obj X)

/-- The second cell of `(ComposablePair.natTransOfComm ...).app X` agrees heterogeneously with
that of `τ₁.app ((ComposablePair.snd D).obj X)`. -/
theorem ComposablePair.natTransOfComm_app_sndCell_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).sndCell ≍
      (τ₁.app ((ComposablePair.snd D).obj X)).cell :=
  Internal.natTransOfCommCell_heq
    hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposablePair.snd D).obj X)

/-- The `fst` projection of `ComposablePair.natTransOfComm` at `X` is `τ₁` at the first loose
arrow, conjugated by the canonical `eqToHom`s. -/
theorem ComposablePair.fst_map_natTransOfComm_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.fst E).map
        ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X) =
      eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X) ≫
        τ₁.app ((ComposablePair.fst D).obj X) ≫
        eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc' hFtgt') X).symm := by
  rw [conj_eqToHom_iff_heq']
  refine LooseArrow.hom_hext
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X)
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc' hFtgt') X)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app ((ComposablePair.fst D).obj X).src)
        (τ₁.app ((ComposablePair.fst D).obj X))
        (hτsrc ((ComposablePair.fst D).obj X)))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app ((ComposablePair.fst D).obj X).tgt)
        (τ₁.app ((ComposablePair.fst D).obj X))
        (hτtgt ((ComposablePair.fst D).obj X)))).symm
    (ComposablePair.natTransOfComm_app_fstCell_heq hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X)

/-- The `snd` projection of `ComposablePair.natTransOfComm` at `X` is `τ₁` at the second loose
arrow, conjugated by the canonical `eqToHom`s. -/
theorem ComposablePair.snd_map_natTransOfComm_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.snd E).map
        ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X) =
      eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X) ≫
        τ₁.app ((ComposablePair.snd D).obj X) ≫
        eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc' hFtgt') X).symm := by
  rw [conj_eqToHom_iff_heq']
  refine LooseArrow.hom_hext
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X)
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc' hFtgt') X)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app ((ComposablePair.snd D).obj X).src)
        (τ₁.app ((ComposablePair.snd D).obj X))
        (hτsrc ((ComposablePair.snd D).obj X)))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app ((ComposablePair.snd D).obj X).tgt)
        (τ₁.app ((ComposablePair.snd D).obj X))
        (hτtgt ((ComposablePair.snd D).obj X)))).symm
    (ComposablePair.natTransOfComm_app_sndCell_heq hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X)

/-- `ComposablePair.natTransOfComm` is an isomorphism whenever `τ₁` is an isomorphism. -/
theorem ComposablePair.isIso_natTransOfComm [IsIso τ₁] :
    IsIso (ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt) := by
  have : IsIso τ₀ := isIso_of_isHomLift_src τ₀ τ₁ hτsrc
  refine ⟨⟨ComposablePair.natTransOfComm hFsrc' hFtgt' hFsrc hFtgt (inv τ₀) (inv τ₁)
    (fun X => by
      rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app]
      have := hτsrc X
      infer_instance)
    (fun X => by
      rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app]
      have := hτtgt X
      infer_instance), ?_, ?_⟩⟩
  · refine NatTrans.ext (funext fun X => ComposablePair.hom_ext_of_fst_snd E ?_ ?_)
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.fst_map_natTransOfComm_app, ComposablePair.fst_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.snd_map_natTransOfComm_app, ComposablePair.snd_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]
  · refine NatTrans.ext (funext fun X => ComposablePair.hom_ext_of_fst_snd E ?_ ?_)
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.fst_map_natTransOfComm_app, ComposablePair.fst_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.snd_map_natTransOfComm_app, ComposablePair.snd_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]

end

end NatTrans

end Pair

end TauCeti.LooseArrow
