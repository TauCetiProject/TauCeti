/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Composable.Pair

/-!
# Composable triples of loose arrows under commuting functors

Given functors `F₀ : D ⥤ E` and `F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with the
source and target functors (`F₁ ⋙ src E = src D ⋙ F₀` and `F₁ ⋙ tgt E = tgt D ⋙ F₀`), the
category `ComposableTriple D` of composable triples of loose arrows inherits an induced functor
`ComposableTriple.mapOfComm`, natural transformations `ComposableTriple.natTransOfComm` from
compatible lifts along `src` and `tgt`, and isomorphism preservation
`ComposableTriple.isIso_natTransOfComm`.

## Main declarations

* `TauCeti.LooseArrow.ComposableTriple.mapOfComm`, `ComposableTriple.natTransOfComm`,
  `ComposableTriple.isIso_natTransOfComm`: functoriality, naturality, and isomorphism preservation
  for composable triples.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and §8.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Induced functors and natural transformations on composable triples -/

section Triple

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

section Map

variable {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
  (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)

/-- Functor on `ComposableTriple` induced by functors `F₀ : D ⥤ E` and
`F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with `src` and `tgt`. -/
@[expose]
def ComposableTriple.mapOfComm :
    ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ ComposableTriple.{u₂, v₂, w₂, x₂} E where
  obj X :=
    { obj₀ := F₀.obj X.obj₀
      obj₁ := F₀.obj X.obj₁
      obj₂ := F₀.obj X.obj₂
      obj₃ := F₀.obj X.obj₃
      fstLoose := (F₁.obj ((ComposableTriple.fst D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
      sndLoose := (F₁.obj ((ComposableTriple.snd D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
      thdLoose := (F₁.obj ((ComposableTriple.thd D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _) }
  map φ :=
    { f₀ := F₀.map φ.f₀
      f₁ := F₀.map φ.f₁
      f₂ := F₀.map φ.f₂
      f₃ := F₀.map φ.f₃
      fstCell := Internal.mapOfCommCell hFsrc hFtgt ((ComposableTriple.fst D).map φ)
      sndCell := Internal.mapOfCommCell hFsrc hFtgt ((ComposableTriple.snd D).map φ)
      thdCell := Internal.mapOfCommCell hFsrc hFtgt ((ComposableTriple.thd D).map φ) }
  map_id X :=
    ComposableTriple.Hom.ext' (F₀.map_id _) (F₀.map_id _) (F₀.map_id _) (F₀.map_id _)
      (Internal.mapOfCommCell_id_heq hFsrc hFtgt ((ComposableTriple.fst D).obj X))
      (Internal.mapOfCommCell_id_heq hFsrc hFtgt ((ComposableTriple.snd D).obj X))
      (Internal.mapOfCommCell_id_heq hFsrc hFtgt ((ComposableTriple.thd D).obj X))
  map_comp := fun {_ _ _} φ ψ =>
    ComposableTriple.Hom.ext' (F₀.map_comp _ _) (F₀.map_comp _ _)
      (F₀.map_comp _ _) (F₀.map_comp _ _)
      (Internal.mapOfComm_cell_comp hFsrc hFtgt
        ((ComposableTriple.fst D).map φ) ((ComposableTriple.fst D).map ψ))
      (Internal.mapOfComm_cell_comp hFsrc hFtgt
        ((ComposableTriple.snd D).map φ) ((ComposableTriple.snd D).map ψ))
      (Internal.mapOfComm_cell_comp hFsrc hFtgt
        ((ComposableTriple.thd D).map φ) ((ComposableTriple.thd D).map ψ))

@[simp]
theorem ComposableTriple.mapOfComm_obj_obj₀ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).obj₀ = F₀.obj X.obj₀ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_obj_obj₁ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).obj₁ = F₀.obj X.obj₁ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_obj_obj₂ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).obj₂ = F₀.obj X.obj₂ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_obj_obj₃ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).obj₃ = F₀.obj X.obj₃ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_map_f₀ {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).f₀ = F₀.map φ.f₀ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_map_f₁ {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).f₁ = F₀.map φ.f₁ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_map_f₂ {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).f₂ = F₀.map φ.f₂ := (rfl)

@[simp]
theorem ComposableTriple.mapOfComm_map_f₃ {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).f₃ = F₀.map φ.f₃ := (rfl)

/-- The first loose arrow of `(ComposableTriple.mapOfComm hFsrc hFtgt).obj X` agrees
heterogeneously with that of `F₁.obj ((ComposableTriple.fst D).obj X)`. -/
theorem ComposableTriple.mapOfComm_obj_fstLoose_heq (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).fstLoose ≍
      (F₁.obj ((ComposableTriple.fst D).obj X)).loose := by
  dsimp only [ComposableTriple.mapOfComm]; exact Loose.cast_heq _ _ _

/-- The second loose arrow of `(ComposableTriple.mapOfComm hFsrc hFtgt).obj X` agrees
heterogeneously with that of `F₁.obj ((ComposableTriple.snd D).obj X)`. -/
theorem ComposableTriple.mapOfComm_obj_sndLoose_heq (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).sndLoose ≍
      (F₁.obj ((ComposableTriple.snd D).obj X)).loose := by
  dsimp only [ComposableTriple.mapOfComm]; exact Loose.cast_heq _ _ _

/-- The third loose arrow of `(ComposableTriple.mapOfComm hFsrc hFtgt).obj X` agrees
heterogeneously with that of `F₁.obj ((ComposableTriple.thd D).obj X)`. -/
theorem ComposableTriple.mapOfComm_obj_thdLoose_heq (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).thdLoose ≍
      (F₁.obj ((ComposableTriple.thd D).obj X)).loose := by
  dsimp only [ComposableTriple.mapOfComm]; exact Loose.cast_heq _ _ _

/-- The first cell of `(ComposableTriple.mapOfComm hFsrc hFtgt).map φ` agrees heterogeneously with
that of `F₁.map ((ComposableTriple.fst D).map φ)`. -/
theorem ComposableTriple.mapOfComm_map_fstCell_heq {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).fstCell ≍
      (F₁.map ((ComposableTriple.fst D).map φ)).cell :=
  Internal.mapOfCommCell_heq hFsrc hFtgt ((ComposableTriple.fst D).map φ)

/-- The second cell of `(ComposableTriple.mapOfComm hFsrc hFtgt).map φ` agrees heterogeneously with
that of `F₁.map ((ComposableTriple.snd D).map φ)`. -/
theorem ComposableTriple.mapOfComm_map_sndCell_heq {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).sndCell ≍
      (F₁.map ((ComposableTriple.snd D).map φ)).cell :=
  Internal.mapOfCommCell_heq hFsrc hFtgt ((ComposableTriple.snd D).map φ)

/-- The third cell of `(ComposableTriple.mapOfComm hFsrc hFtgt).map φ` agrees heterogeneously with
that of `F₁.map ((ComposableTriple.thd D).map φ)`. -/
theorem ComposableTriple.mapOfComm_map_thdCell_heq {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).thdCell ≍
      (F₁.map ((ComposableTriple.thd D).map φ)).cell :=
  Internal.mapOfCommCell_heq hFsrc hFtgt ((ComposableTriple.thd D).map φ)

/-- `ComposableTriple.mapOfComm` commutes strictly with `fstSnd`. -/
theorem ComposableTriple.mapOfComm_comp_fstSnd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.fstSnd E =
      ComposableTriple.fstSnd D ⋙ ComposablePair.mapOfComm hFsrc hFtgt := by
  have hobj : ∀ X : ComposableTriple D,
      (ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.fstSnd E).obj X =
        (ComposableTriple.fstSnd D ⋙ ComposablePair.mapOfComm hFsrc hFtgt).obj X := fun X =>
    ComposablePair.ext' rfl rfl rfl
      ((ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
          ((ComposableTriple.fstSnd D).obj X)).symm)
      ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
          ((ComposableTriple.fstSnd D).obj X)).symm)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposablePair.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl
    ((ComposableTriple.mapOfComm_map_fstCell_heq hFsrc hFtgt φ).trans
      (ComposablePair.mapOfComm_map_fstCell_heq hFsrc hFtgt
        ((ComposableTriple.fstSnd D).map φ)).symm)
    ((ComposableTriple.mapOfComm_map_sndCell_heq hFsrc hFtgt φ).trans
      (ComposablePair.mapOfComm_map_sndCell_heq hFsrc hFtgt
        ((ComposableTriple.fstSnd D).map φ)).symm)

/-- `ComposableTriple.mapOfComm` commutes strictly with `sndThd`. -/
theorem ComposableTriple.mapOfComm_comp_sndThd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.sndThd E =
      ComposableTriple.sndThd D ⋙ ComposablePair.mapOfComm hFsrc hFtgt := by
  have hobj : ∀ X : ComposableTriple D,
      (ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.sndThd E).obj X =
        (ComposableTriple.sndThd D ⋙ ComposablePair.mapOfComm hFsrc hFtgt).obj X := fun X =>
    ComposablePair.ext' rfl rfl rfl
      ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
          ((ComposableTriple.sndThd D).obj X)).symm)
      ((ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
          ((ComposableTriple.sndThd D).obj X)).symm)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposablePair.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl
    ((ComposableTriple.mapOfComm_map_sndCell_heq hFsrc hFtgt φ).trans
      (ComposablePair.mapOfComm_map_fstCell_heq hFsrc hFtgt
        ((ComposableTriple.sndThd D).map φ)).symm)
    ((ComposableTriple.mapOfComm_map_thdCell_heq hFsrc hFtgt φ).trans
      (ComposablePair.mapOfComm_map_sndCell_heq hFsrc hFtgt
        ((ComposableTriple.sndThd D).map φ)).symm)

/-- `ComposableTriple.mapOfComm` commutes strictly with `fst`. -/
theorem ComposableTriple.mapOfComm_comp_fst :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.fst E =
      ComposableTriple.fst D ⋙ F₁ := by
  rw [← ComposableTriple.fstSnd_comp_fst, ← Functor.assoc,
    ComposableTriple.mapOfComm_comp_fstSnd, Functor.assoc, ComposablePair.mapOfComm_comp_fst,
    ← Functor.assoc, ComposableTriple.fstSnd_comp_fst]

/-- `ComposableTriple.mapOfComm` commutes strictly with `snd`. -/
theorem ComposableTriple.mapOfComm_comp_snd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.snd E =
      ComposableTriple.snd D ⋙ F₁ := by
  rw [← ComposableTriple.fstSnd_comp_snd, ← Functor.assoc,
    ComposableTriple.mapOfComm_comp_fstSnd, Functor.assoc, ComposablePair.mapOfComm_comp_snd,
    ← Functor.assoc, ComposableTriple.fstSnd_comp_snd]

/-- `ComposableTriple.mapOfComm` commutes strictly with `thd`. -/
theorem ComposableTriple.mapOfComm_comp_thd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.thd E =
      ComposableTriple.thd D ⋙ F₁ := by
  rw [← ComposableTriple.sndThd_comp_snd, ← Functor.assoc,
    ComposableTriple.mapOfComm_comp_sndThd, Functor.assoc, ComposablePair.mapOfComm_comp_snd,
    ← Functor.assoc, ComposableTriple.sndThd_comp_snd]

end Map

section IdComp

/-- `ComposableTriple.mapOfComm` on identity functors is the identity functor. -/
theorem ComposableTriple.mapOfComm_id (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    ComposableTriple.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl =
      𝟭 (ComposableTriple D) := by
  have hobj : ∀ X : ComposableTriple D,
      (ComposableTriple.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D)
        (F₁ := 𝟭 (LooseArrow D)) rfl rfl).obj X = X := fun X =>
    ComposableTriple.ext' rfl rfl rfl rfl
      (ComposableTriple.mapOfComm_obj_fstLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
      (ComposableTriple.mapOfComm_obj_sndLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
      (ComposableTriple.mapOfComm_obj_thdLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposableTriple.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (ComposableTriple.mapOfComm_map_fstCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)
    (ComposableTriple.mapOfComm_map_sndCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)
    (ComposableTriple.mapOfComm_map_thdCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)

/-- `ComposableTriple.mapOfComm` respects composition of commuting functor pairs. -/
theorem ComposableTriple.mapOfComm_comp
    {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
    {F₀ : D ⥤ E} {F₁ : LooseArrow D ⥤ LooseArrow E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {G₀ : E ⥤ K} {G₁ : LooseArrow E ⥤ LooseArrow K}
    (hGsrc : G₁ ⋙ PseudoDoubleCategory.src K = PseudoDoubleCategory.src E ⋙ G₀)
    (hGtgt : G₁ ⋙ PseudoDoubleCategory.tgt K = PseudoDoubleCategory.tgt E ⋙ G₀) :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.mapOfComm hGsrc hGtgt =
      ComposableTriple.mapOfComm (D := D) (E := K) (F₀ := F₀ ⋙ G₀) (F₁ := F₁ ⋙ G₁)
        (by rw [Functor.assoc, hGsrc, ← Functor.assoc, hFsrc, Functor.assoc])
        (by rw [Functor.assoc, hGtgt, ← Functor.assoc, hFtgt, Functor.assoc]) := by
  have hsrc : (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.src K =
      PseudoDoubleCategory.src D ⋙ (F₀ ⋙ G₀) := by
    rw [Functor.assoc, hGsrc, ← Functor.assoc, hFsrc, Functor.assoc]
  have htgt : (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.tgt K =
      PseudoDoubleCategory.tgt D ⋙ (F₀ ⋙ G₀) := by
    rw [Functor.assoc, hGtgt, ← Functor.assoc, hFtgt, Functor.assoc]
  have hobj : ∀ X : ComposableTriple D,
      (ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.mapOfComm hGsrc hGtgt).obj X =
        (ComposableTriple.mapOfComm hsrc htgt).obj X := fun X =>
    ComposableTriple.ext' rfl rfl rfl rfl
      (((ComposableTriple.mapOfComm_obj_fstLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fst hFsrc hFtgt) X)))).trans
        (ComposableTriple.mapOfComm_obj_fstLoose_heq hsrc htgt X).symm)
      (((ComposableTriple.mapOfComm_obj_sndLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_snd hFsrc hFtgt) X)))).trans
        (ComposableTriple.mapOfComm_obj_sndLoose_heq hsrc htgt X).symm)
      (((ComposableTriple.mapOfComm_obj_thdLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_thd hFsrc hFtgt) X)))).trans
        (ComposableTriple.mapOfComm_obj_thdLoose_heq hsrc htgt X).symm)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposableTriple.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (Internal.mapOfComm_comp_cell_heq (ComposableTriple.mapOfComm_comp_fst hFsrc hFtgt) φ
      (ComposableTriple.mapOfComm_map_fstCell_heq hGsrc hGtgt _)
      (ComposableTriple.mapOfComm_map_fstCell_heq hsrc htgt φ))
    (Internal.mapOfComm_comp_cell_heq (ComposableTriple.mapOfComm_comp_snd hFsrc hFtgt) φ
      (ComposableTriple.mapOfComm_map_sndCell_heq hGsrc hGtgt _)
      (ComposableTriple.mapOfComm_map_sndCell_heq hsrc htgt φ))
    (Internal.mapOfComm_comp_cell_heq (ComposableTriple.mapOfComm_comp_thd hFsrc hFtgt) φ
      (ComposableTriple.mapOfComm_map_thdCell_heq hGsrc hGtgt _)
      (ComposableTriple.mapOfComm_map_thdCell_heq hsrc htgt φ))

end IdComp

section NatTrans

variable {F₀ F₀' : D ⥤ E}
  {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
  (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
  (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
  (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')

/-- Natural transformation between `ComposableTriple.mapOfComm` functors induced by
`τ₀ : F₀ ⟶ F₀'` and `τ₁ : F₁ ⟶ F₁'` whose components lift `τ₀` along `src` and `tgt`. -/
def ComposableTriple.natTransOfComm (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X)) :
    ComposableTriple.mapOfComm hFsrc hFtgt ⟶ ComposableTriple.mapOfComm hFsrc' hFtgt' where
  app X :=
    { f₀ := τ₀.app X.obj₀
      f₁ := τ₀.app X.obj₁
      f₂ := τ₀.app X.obj₂
      f₃ := τ₀.app X.obj₃
      fstCell := Internal.natTransOfCommCell
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.fst D).obj X)
      sndCell := Internal.natTransOfCommCell
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.snd D).obj X)
      thdCell := Internal.natTransOfCommCell
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.thd D).obj X) }
  naturality := fun {_ _} φ =>
    ComposableTriple.Hom.ext'
      (τ₀.naturality φ.f₀) (τ₀.naturality φ.f₁) (τ₀.naturality φ.f₂) (τ₀.naturality φ.f₃)
      (Internal.natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposableTriple.fst D).map φ))
      (Internal.natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposableTriple.snd D).map φ))
      (Internal.natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposableTriple.thd D).map φ))

section

variable (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
  (hτsrc : ∀ X : LooseArrow D, (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
  (hτtgt : ∀ X : LooseArrow D, (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))

@[simp]
theorem ComposableTriple.natTransOfComm_app_f₀ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).f₀ =
      τ₀.app X.obj₀ := (rfl)

@[simp]
theorem ComposableTriple.natTransOfComm_app_f₁ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).f₁ =
      τ₀.app X.obj₁ := (rfl)

@[simp]
theorem ComposableTriple.natTransOfComm_app_f₂ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).f₂ =
      τ₀.app X.obj₂ := (rfl)

@[simp]
theorem ComposableTriple.natTransOfComm_app_f₃ (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).f₃ =
      τ₀.app X.obj₃ := (rfl)

/-- The first cell of `(ComposableTriple.natTransOfComm ...).app X` agrees heterogeneously with
that of `τ₁.app ((ComposableTriple.fst D).obj X)`. -/
theorem ComposableTriple.natTransOfComm_app_fstCell_heq
    (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).fstCell ≍
      (τ₁.app ((ComposableTriple.fst D).obj X)).cell :=
  Internal.natTransOfCommCell_heq
    hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.fst D).obj X)

/-- The second cell of `(ComposableTriple.natTransOfComm ...).app X` agrees heterogeneously with
that of `τ₁.app ((ComposableTriple.snd D).obj X)`. -/
theorem ComposableTriple.natTransOfComm_app_sndCell_heq
    (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).sndCell ≍
      (τ₁.app ((ComposableTriple.snd D).obj X)).cell :=
  Internal.natTransOfCommCell_heq
    hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.snd D).obj X)

/-- The third cell of `(ComposableTriple.natTransOfComm ...).app X` agrees heterogeneously with
that of `τ₁.app ((ComposableTriple.thd D).obj X)`. -/
theorem ComposableTriple.natTransOfComm_app_thdCell_heq
    (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).thdCell ≍
      (τ₁.app ((ComposableTriple.thd D).obj X)).cell :=
  Internal.natTransOfCommCell_heq
    hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.thd D).obj X)

/-- The `fstSnd` projection of `ComposableTriple.natTransOfComm` at `X` is
`ComposablePair.natTransOfComm` at `(fstSnd D).obj X`, conjugated by the canonical `eqToHom`s. -/
theorem ComposableTriple.fstSnd_map_natTransOfComm_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fstSnd E).map
        ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X) =
      eqToHom (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fstSnd hFsrc hFtgt) X) ≫
        (ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app
          ((ComposableTriple.fstSnd D).obj X) ≫
        eqToHom
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fstSnd hFsrc' hFtgt') X).symm := by
  rw [conj_eqToHom_iff_heq']
  refine ComposablePair.hom_hext
    (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fstSnd hFsrc hFtgt) X)
    (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fstSnd hFsrc' hFtgt') X)
    (by rw [ComposablePair.natTransOfComm_app_left]; rfl)
    (by rw [ComposablePair.natTransOfComm_app_mid]; rfl)
    (by rw [ComposablePair.natTransOfComm_app_right]; rfl)
    ((ComposableTriple.natTransOfComm_app_fstCell_heq
      hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X).trans
      (ComposablePair.natTransOfComm_app_fstCell_heq
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.fstSnd D).obj X)).symm)
    ((ComposableTriple.natTransOfComm_app_sndCell_heq
      hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X).trans
      (ComposablePair.natTransOfComm_app_sndCell_heq
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.fstSnd D).obj X)).symm)

/-- The `sndThd` projection of `ComposableTriple.natTransOfComm` at `X` is
`ComposablePair.natTransOfComm` at `(sndThd D).obj X`, conjugated by the canonical `eqToHom`s. -/
theorem ComposableTriple.sndThd_map_natTransOfComm_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.sndThd E).map
        ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X) =
      eqToHom (Functor.congr_obj (ComposableTriple.mapOfComm_comp_sndThd hFsrc hFtgt) X) ≫
        (ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app
          ((ComposableTriple.sndThd D).obj X) ≫
        eqToHom
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_sndThd hFsrc' hFtgt') X).symm := by
  rw [conj_eqToHom_iff_heq']
  refine ComposablePair.hom_hext
    (Functor.congr_obj (ComposableTriple.mapOfComm_comp_sndThd hFsrc hFtgt) X)
    (Functor.congr_obj (ComposableTriple.mapOfComm_comp_sndThd hFsrc' hFtgt') X)
    (by rw [ComposablePair.natTransOfComm_app_left]; rfl)
    (by rw [ComposablePair.natTransOfComm_app_mid]; rfl)
    (by rw [ComposablePair.natTransOfComm_app_right]; rfl)
    ((ComposableTriple.natTransOfComm_app_sndCell_heq
      hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X).trans
      (ComposablePair.natTransOfComm_app_fstCell_heq
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.sndThd D).obj X)).symm)
    ((ComposableTriple.natTransOfComm_app_thdCell_heq
      hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X).trans
      (ComposablePair.natTransOfComm_app_sndCell_heq
        hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt ((ComposableTriple.sndThd D).obj X)).symm)

private theorem pair_natTransOfComm_comp
    {F₀ F₀' : D ⥤ E}
    {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
    (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁') (σ₀ : F₀' ⟶ F₀) (σ₁ : F₁' ⟶ F₁)
    (h₁ : ∀ X, τ₁.app X ≫ σ₁.app X = 𝟙 _)
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))
    (hσsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (σ₀.app X.src) (σ₁.app X))
    (hσtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (σ₀.app X.tgt) (σ₁.app X))
    (P : ComposablePair.{u₁, v₁, w₁, x₁} D) {X₀ : ComposablePair.{u₂, v₂, w₂, x₂} E}
    (hX : X₀ = (ComposablePair.mapOfComm hFsrc hFtgt).obj P) :
    eqToHom hX ≫
      (ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app P ≫
      (ComposablePair.natTransOfComm hFsrc' hFtgt' hFsrc hFtgt σ₀ σ₁ hσsrc hσtgt).app P ≫
      eqToHom hX.symm = 𝟙 X₀ := by
  refine ComposablePair.hom_ext_of_fst_snd E ?_ ?_
  · simp only [Functor.map_comp, Functor.map_id, eqToHom_map]
    rw [ComposablePair.fst_map_natTransOfComm_app, ComposablePair.fst_map_natTransOfComm_app]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (τ₁.app _), h₁]
    simp
  · simp only [Functor.map_comp, Functor.map_id, eqToHom_map]
    rw [ComposablePair.snd_map_natTransOfComm_app, ComposablePair.snd_map_natTransOfComm_app]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (τ₁.app _), h₁]
    simp

/-- `ComposableTriple.natTransOfComm` is an isomorphism whenever `τ₁` is an isomorphism. -/
theorem ComposableTriple.isIso_natTransOfComm [IsIso τ₁] :
    IsIso (ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt) := by
  have : IsIso τ₀ := isIso_of_isHomLift_src τ₀ τ₁ hτsrc
  have hσsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift ((inv τ₀).app X.src) ((inv τ₁).app X) := fun X => by
    rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app]; have := hτsrc X; infer_instance
  have hσtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift ((inv τ₀).app X.tgt) ((inv τ₁).app X) := fun X => by
    rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app]; have := hτtgt X; infer_instance
  refine ⟨⟨ComposableTriple.natTransOfComm hFsrc' hFtgt' hFsrc hFtgt (inv τ₀) (inv τ₁)
    hσsrc hσtgt, ?_, ?_⟩⟩
  · refine NatTrans.ext (funext fun X => ComposableTriple.hom_ext_of_fstSnd_sndThd E ?_ ?_)
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposableTriple.fstSnd_map_natTransOfComm_app,
        ComposableTriple.fstSnd_map_natTransOfComm_app]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pair_natTransOfComm_comp hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ (inv τ₀) (inv τ₁)
        (fun Y => by simp [NatIso.isIso_inv_app]) hτsrc hτtgt hσsrc hσtgt _ _
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposableTriple.sndThd_map_natTransOfComm_app,
        ComposableTriple.sndThd_map_natTransOfComm_app]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pair_natTransOfComm_comp hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ (inv τ₀) (inv τ₁)
        (fun Y => by simp [NatIso.isIso_inv_app]) hτsrc hτtgt hσsrc hσtgt _ _
  · refine NatTrans.ext (funext fun X => ComposableTriple.hom_ext_of_fstSnd_sndThd E ?_ ?_)
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposableTriple.fstSnd_map_natTransOfComm_app,
        ComposableTriple.fstSnd_map_natTransOfComm_app]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pair_natTransOfComm_comp hFsrc' hFtgt' hFsrc hFtgt (inv τ₀) (inv τ₁) τ₀ τ₁
        (fun Y => by simp [NatIso.isIso_inv_app]) hσsrc hσtgt hτsrc hτtgt _ _
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposableTriple.sndThd_map_natTransOfComm_app,
        ComposableTriple.sndThd_map_natTransOfComm_app]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pair_natTransOfComm_comp hFsrc' hFtgt' hFsrc hFtgt (inv τ₀) (inv τ₁) τ₀ τ₁
        (fun Y => by simp [NatIso.isIso_inv_app]) hσsrc hσtgt hτsrc hτtgt _ _

end

end NatTrans

end Triple

end TauCeti.LooseArrow
