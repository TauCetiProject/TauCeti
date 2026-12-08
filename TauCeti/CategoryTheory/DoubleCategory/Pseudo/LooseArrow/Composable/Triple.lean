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
category `ComposableTriple D` of composable triples of loose arrows inherits projection functors,
an induced functor `ComposableTriple.mapOfComm`, natural transformations
`ComposableTriple.natTransOfComm` from compatible lifts along `src` and `tgt`, and strict
projection compatibilities with `pairLeft` and `pairRight`.

## Main declarations

* `TauCeti.LooseArrow.ComposableTriple.fst`, `snd`, `thd`, `fstSnd`, `sndThd`: projection
  functors from composable triples of loose arrows.
* `TauCeti.LooseArrow.ComposableTriple.hom_ext_of_proj`: projection extensionality for morphisms of
  composable triples.
* `TauCeti.LooseArrow.ComposableTriple.mapOfComm`, `ComposableTriple.natTransOfComm`:
  functoriality and naturality for composable triples.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and §8.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Projections and extensionality for composable triples -/

section Projections

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]

/-- Two objects of `ComposableTriple D` are equal when their endpoints agree and their loose
arrows are heterogeneously equal. -/
theorem ComposableTriple.ext' {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (h₀ : X.obj₀ = Y.obj₀) (h₁ : X.obj₁ = Y.obj₁) (h₂ : X.obj₂ = Y.obj₂) (h₃ : X.obj₃ = Y.obj₃)
    (hf : X.fstLoose ≍ Y.fstLoose) (hs : X.sndLoose ≍ Y.sndLoose)
    (ht : X.thdLoose ≍ Y.thdLoose) : X = Y := by
  cases X; cases Y; cases h₀; cases h₁; cases h₂; cases h₃; cases hf; cases hs; cases ht; rfl

/-- Morphisms in `ComposableTriple D` are heterogeneously equal when their objects, tight frames,
and cells agree. -/
theorem ComposableTriple.hom_hext {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {X Y X' Y' : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (h₀ : φ.f₀ ≍ ψ.f₀) (h₁ : φ.f₁ ≍ ψ.f₁) (h₂ : φ.f₂ ≍ ψ.f₂) (h₃ : φ.f₃ ≍ ψ.f₃)
    (hf : φ.fstCell ≍ ψ.fstCell) (hs : φ.sndCell ≍ ψ.sndCell)
    (ht : φ.thdCell ≍ ψ.thdCell) : φ ≍ ψ := by
  subst hX hY
  exact heq_of_eq (ComposableTriple.Hom.ext' (eq_of_heq h₀) (eq_of_heq h₁)
    (eq_of_heq h₂) (eq_of_heq h₃) hf hs ht)

/-- First projection from composable triples of loose arrows to `LooseArrow D`. -/
@[expose]
def ComposableTriple.fst :
    ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D where
  obj X := ⟨X.obj₀, X.obj₁, X.fstLoose⟩
  map φ := ⟨φ.f₀, φ.f₁, φ.fstCell⟩

/-- Second projection from composable triples of loose arrows to `LooseArrow D`. -/
@[expose]
def ComposableTriple.snd :
    ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D where
  obj X := ⟨X.obj₁, X.obj₂, X.sndLoose⟩
  map φ := ⟨φ.f₁, φ.f₂, φ.sndCell⟩

/-- Third projection from composable triples of loose arrows to `LooseArrow D`. -/
@[expose]
def ComposableTriple.thd :
    ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D where
  obj X := ⟨X.obj₂, X.obj₃, X.thdLoose⟩
  map φ := ⟨φ.f₂, φ.f₃, φ.thdCell⟩

/-- Projection from composable triples `(m, n, p)` to composable pairs `(m, n)`. -/
@[expose]
def ComposableTriple.fstSnd :
    ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ ComposablePair.{u₁, v₁, w₁, x₁} D where
  obj X := ⟨X.obj₀, X.obj₁, X.obj₂, X.fstLoose, X.sndLoose⟩
  map φ := ⟨φ.f₀, φ.f₁, φ.f₂, φ.fstCell, φ.sndCell⟩

/-- Projection from composable triples `(m, n, p)` to composable pairs `(n, p)`. -/
@[expose]
def ComposableTriple.sndThd :
    ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ ComposablePair.{u₁, v₁, w₁, x₁} D where
  obj X := ⟨X.obj₁, X.obj₂, X.obj₃, X.sndLoose, X.thdLoose⟩
  map φ := ⟨φ.f₁, φ.f₂, φ.f₃, φ.sndCell, φ.thdCell⟩

@[simp]
theorem ComposableTriple.fst_obj (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fst D).obj X = ⟨X.obj₀, X.obj₁, X.fstLoose⟩ := (rfl)

@[simp]
theorem ComposableTriple.fst_map {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    (ComposableTriple.fst D).map φ = ⟨φ.f₀, φ.f₁, φ.fstCell⟩ := (rfl)

@[simp]
theorem ComposableTriple.snd_obj (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.snd D).obj X = ⟨X.obj₁, X.obj₂, X.sndLoose⟩ := (rfl)

@[simp]
theorem ComposableTriple.snd_map {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    (ComposableTriple.snd D).map φ = ⟨φ.f₁, φ.f₂, φ.sndCell⟩ := (rfl)

@[simp]
theorem ComposableTriple.thd_obj (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.thd D).obj X = ⟨X.obj₂, X.obj₃, X.thdLoose⟩ := (rfl)

@[simp]
theorem ComposableTriple.thd_map {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    (ComposableTriple.thd D).map φ = ⟨φ.f₂, φ.f₃, φ.thdCell⟩ := (rfl)

@[simp]
theorem ComposableTriple.fstSnd_obj (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fstSnd D).obj X = ⟨X.obj₀, X.obj₁, X.obj₂, X.fstLoose, X.sndLoose⟩ := (rfl)

@[simp]
theorem ComposableTriple.fstSnd_map {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    (ComposableTriple.fstSnd D).map φ = ⟨φ.f₀, φ.f₁, φ.f₂, φ.fstCell, φ.sndCell⟩ := (rfl)

@[simp]
theorem ComposableTriple.sndThd_obj (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.sndThd D).obj X = ⟨X.obj₁, X.obj₂, X.obj₃, X.sndLoose, X.thdLoose⟩ := (rfl)

@[simp]
theorem ComposableTriple.sndThd_map {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    (ComposableTriple.sndThd D).map φ = ⟨φ.f₁, φ.f₂, φ.f₃, φ.sndCell, φ.thdCell⟩ := (rfl)

/-- Morphisms in `ComposableTriple D` are equal when their three projections agree. -/
theorem ComposableTriple.hom_ext_of_proj {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    {φ ψ : X ⟶ Y}
    (hfst : (ComposableTriple.fst D).map φ = (ComposableTriple.fst D).map ψ)
    (hsnd : (ComposableTriple.snd D).map φ = (ComposableTriple.snd D).map ψ)
    (hthd : (ComposableTriple.thd D).map φ = (ComposableTriple.thd D).map ψ) :
    φ = ψ :=
  ComposableTriple.hom_ext
    (congrArg LooseArrow.Hom.left hfst) (congrArg LooseArrow.Hom.right hfst)
    (congrArg LooseArrow.Hom.right hsnd) (congrArg LooseArrow.Hom.right hthd)
    (LooseArrow.cell_cast_eq_of_eq hfst)
    (LooseArrow.cell_cast_eq_of_eq hsnd)
    (LooseArrow.cell_cast_eq_of_eq hthd)

theorem pairLeft_comp_fst :
    pairLeft.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.fst D =
      ComposableTriple.fstSnd D ⋙ hcompFunctor D := rfl

theorem pairLeft_comp_snd :
    pairLeft.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.snd D = ComposableTriple.thd D := rfl

theorem pairRight_comp_fst :
    pairRight.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.fst D = ComposableTriple.fst D := rfl

theorem pairRight_comp_snd :
    pairRight.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.snd D =
      ComposableTriple.sndThd D ⋙ hcompFunctor D := rfl

end Projections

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
  map {X Y} φ :=
    { f₀ := F₀.map φ.f₀
      f₁ := F₀.map φ.f₁
      f₂ := F₀.map φ.f₂
      f₃ := F₀.map φ.f₃
      fstCell := (F₁.map ((ComposableTriple.fst D).map φ)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc _)).mp
          (Functor.congr_hom hFsrc ((ComposableTriple.fst D).map φ)))
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt _)).mp
          (Functor.congr_hom hFtgt ((ComposableTriple.fst D).map φ)))
      sndCell := (F₁.map ((ComposableTriple.snd D).map φ)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc _)).mp
          (Functor.congr_hom hFsrc ((ComposableTriple.snd D).map φ)))
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt _)).mp
          (Functor.congr_hom hFtgt ((ComposableTriple.snd D).map φ)))
      thdCell := (F₁.map ((ComposableTriple.thd D).map φ)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc _)).mp
          (Functor.congr_hom hFsrc ((ComposableTriple.thd D).map φ)))
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt _)).mp
          (Functor.congr_hom hFtgt ((ComposableTriple.thd D).map φ))) }
  map_id X := by
    refine ComposableTriple.Hom.ext' (F₀.map_id _) (F₀.map_id _) (F₀.map_id _) (F₀.map_id _)
      ?_ ?_ ?_
    · refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
      rw [Functor.map_id, Functor.map_id]; exact (cellId_cast_heq _ _ _).symm
    · refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
      rw [Functor.map_id, Functor.map_id]; exact (cellId_cast_heq _ _ _).symm
    · refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
      rw [Functor.map_id, Functor.map_id]; exact (cellId_cast_heq _ _ _).symm
  map_comp {X Y Z} φ ψ := by
    refine ComposableTriple.Hom.ext' (F₀.map_comp _ _) (F₀.map_comp _ _)
      (F₀.map_comp _ _) (F₀.map_comp _ _) ?_ ?_ ?_
    · rw [ComposableTriple.comp_fstCell]
      exact mapOfComm_cell_comp hFsrc hFtgt ((ComposableTriple.fst D).map φ)
        ((ComposableTriple.fst D).map ψ) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
        (Loose.cast_heq _ _ _) _ _ (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
    · rw [ComposableTriple.comp_sndCell]
      exact mapOfComm_cell_comp hFsrc hFtgt ((ComposableTriple.snd D).map φ)
        ((ComposableTriple.snd D).map ψ) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
        (Loose.cast_heq _ _ _) _ _ (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
    · rw [ComposableTriple.comp_thdCell]
      exact mapOfComm_cell_comp hFsrc hFtgt ((ComposableTriple.thd D).map φ)
        ((ComposableTriple.thd D).map ψ) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
        (Loose.cast_heq _ _ _) _ _ (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)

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

theorem ComposableTriple.mapOfComm_obj_fstLoose_heq (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).fstLoose ≍
      (F₁.obj ((ComposableTriple.fst D).obj X)).loose := by
  dsimp only [ComposableTriple.mapOfComm]; exact Loose.cast_heq _ _ _

theorem ComposableTriple.mapOfComm_obj_sndLoose_heq (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).sndLoose ≍
      (F₁.obj ((ComposableTriple.snd D).obj X)).loose := by
  dsimp only [ComposableTriple.mapOfComm]; exact Loose.cast_heq _ _ _

theorem ComposableTriple.mapOfComm_obj_thdLoose_heq (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).obj X).thdLoose ≍
      (F₁.obj ((ComposableTriple.thd D).obj X)).loose := by
  dsimp only [ComposableTriple.mapOfComm]; exact Loose.cast_heq _ _ _

theorem ComposableTriple.mapOfComm_map_fstCell_heq {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).fstCell ≍
      (F₁.map ((ComposableTriple.fst D).map φ)).cell := by
  dsimp only [ComposableTriple.mapOfComm]; exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposableTriple.mapOfComm_map_sndCell_heq {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).sndCell ≍
      (F₁.map ((ComposableTriple.snd D).map φ)).cell := by
  dsimp only [ComposableTriple.mapOfComm]; exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposableTriple.mapOfComm_map_thdCell_heq {X Y : ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposableTriple.mapOfComm hFsrc hFtgt).map φ).thdCell ≍
      (F₁.map ((ComposableTriple.thd D).map φ)).cell := by
  dsimp only [ComposableTriple.mapOfComm]; exact Cell.castEndpoints_heq _ _ _ _ _ _ _

/-- `ComposableTriple.mapOfComm` commutes strictly with `fstSnd`. -/
theorem ComposableTriple.mapOfComm_comp_fstSnd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.fstSnd E =
      ComposableTriple.fstSnd D ⋙ ComposablePair.mapOfComm hFsrc hFtgt := by
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · exact ComposablePair.ext' rfl rfl rfl
      ((ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
          ((ComposableTriple.fstSnd D).obj X)).symm)
      ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
          ((ComposableTriple.fstSnd D).obj X)).symm)
  · exact ComposablePair.hom_hext
      (ComposablePair.ext' rfl rfl rfl
        ((ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X).trans
          (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
            ((ComposableTriple.fstSnd D).obj X)).symm)
        ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X).trans
          (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
            ((ComposableTriple.fstSnd D).obj X)).symm))
      (ComposablePair.ext' rfl rfl rfl
        ((ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc hFtgt Y).trans
          (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
            ((ComposableTriple.fstSnd D).obj Y)).symm)
        ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt Y).trans
          (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
            ((ComposableTriple.fstSnd D).obj Y)).symm))
      HEq.rfl HEq.rfl HEq.rfl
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
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · exact ComposablePair.ext' rfl rfl rfl
      ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
          ((ComposableTriple.sndThd D).obj X)).symm)
      ((ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc hFtgt X).trans
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
          ((ComposableTriple.sndThd D).obj X)).symm)
  · exact ComposablePair.hom_hext
      (ComposablePair.ext' rfl rfl rfl
        ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X).trans
          (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
            ((ComposableTriple.sndThd D).obj X)).symm)
        ((ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc hFtgt X).trans
          (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
            ((ComposableTriple.sndThd D).obj X)).symm))
      (ComposablePair.ext' rfl rfl rfl
        ((ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt Y).trans
          (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt
            ((ComposableTriple.sndThd D).obj Y)).symm)
        ((ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc hFtgt Y).trans
          (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt
            ((ComposableTriple.sndThd D).obj Y)).symm))
      HEq.rfl HEq.rfl HEq.rfl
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
  have h : ComposableTriple.fst E = ComposableTriple.fstSnd E ⋙ ComposablePair.fst E := rfl
  rw [h, ← Functor.assoc, ComposableTriple.mapOfComm_comp_fstSnd, Functor.assoc,
    ComposablePair.mapOfComm_comp_fst]
  rfl

/-- `ComposableTriple.mapOfComm` commutes strictly with `snd`. -/
theorem ComposableTriple.mapOfComm_comp_snd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.snd E =
      ComposableTriple.snd D ⋙ F₁ := by
  have h : ComposableTriple.snd E = ComposableTriple.fstSnd E ⋙ ComposablePair.snd E := rfl
  rw [h, ← Functor.assoc, ComposableTriple.mapOfComm_comp_fstSnd, Functor.assoc,
    ComposablePair.mapOfComm_comp_snd]
  rfl

/-- `ComposableTriple.mapOfComm` commutes strictly with `thd`. -/
theorem ComposableTriple.mapOfComm_comp_thd :
    ComposableTriple.mapOfComm hFsrc hFtgt ⋙ ComposableTriple.thd E =
      ComposableTriple.thd D ⋙ F₁ := by
  have h : ComposableTriple.thd E = ComposableTriple.sndThd E ⋙ ComposablePair.snd E := rfl
  rw [h, ← Functor.assoc, ComposableTriple.mapOfComm_comp_sndThd, Functor.assoc,
    ComposablePair.mapOfComm_comp_snd]
  rfl

end Map

section IdComp

/-- `ComposableTriple.mapOfComm` on identity functors is the identity functor. -/
theorem ComposableTriple.mapOfComm_id (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    ComposableTriple.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl =
      𝟭 (ComposableTriple D) := by
  have hobj : ∀ X : ComposableTriple D,
      (ComposableTriple.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D)
        (F₁ := 𝟭 (LooseArrow D)) rfl rfl).obj X = X := by
    intro X
    exact ComposableTriple.ext' rfl rfl rfl rfl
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
        (ComposableTriple.mapOfComm hsrc htgt).obj X := by
    intro X
    refine ComposableTriple.ext' rfl rfl rfl rfl ?_ ?_ ?_
    · exact ((ComposableTriple.mapOfComm_obj_fstLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fst hFsrc hFtgt) X)))).trans
        (ComposableTriple.mapOfComm_obj_fstLoose_heq hsrc htgt X).symm
    · exact ((ComposableTriple.mapOfComm_obj_sndLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_snd hFsrc hFtgt) X)))).trans
        (ComposableTriple.mapOfComm_obj_sndLoose_heq hsrc htgt X).symm
    · exact ((ComposableTriple.mapOfComm_obj_thdLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj
          (Functor.congr_obj (ComposableTriple.mapOfComm_comp_thd hFsrc hFtgt) X)))).trans
        (ComposableTriple.mapOfComm_obj_thdLoose_heq hsrc htgt X).symm
  refine Functor.hext hobj (fun X Y φ => ?_)
  refine ComposableTriple.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ ?_
  · have hG := congrArg G₁.map
      (Functor.congr_hom (ComposableTriple.mapOfComm_comp_fst hFsrc hFtgt) φ)
    simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hG
    have hcell := hom_cell_heq_of_heq
      (congrArg G₁.obj (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fst hFsrc hFtgt) X))
      (congrArg G₁.obj (Functor.congr_obj (ComposableTriple.mapOfComm_comp_fst hFsrc hFtgt) Y))
      ((conj_eqToHom_iff_heq' _ _ _ _).mp hG)
    exact ((ComposableTriple.mapOfComm_map_fstCell_heq hGsrc hGtgt _).trans hcell).trans
      (ComposableTriple.mapOfComm_map_fstCell_heq hsrc htgt φ).symm
  · have hG := congrArg G₁.map
      (Functor.congr_hom (ComposableTriple.mapOfComm_comp_snd hFsrc hFtgt) φ)
    simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hG
    have hcell := hom_cell_heq_of_heq
      (congrArg G₁.obj (Functor.congr_obj (ComposableTriple.mapOfComm_comp_snd hFsrc hFtgt) X))
      (congrArg G₁.obj (Functor.congr_obj (ComposableTriple.mapOfComm_comp_snd hFsrc hFtgt) Y))
      ((conj_eqToHom_iff_heq' _ _ _ _).mp hG)
    exact ((ComposableTriple.mapOfComm_map_sndCell_heq hGsrc hGtgt _).trans hcell).trans
      (ComposableTriple.mapOfComm_map_sndCell_heq hsrc htgt φ).symm
  · have hG := congrArg G₁.map
      (Functor.congr_hom (ComposableTriple.mapOfComm_comp_thd hFsrc hFtgt) φ)
    simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hG
    have hcell := hom_cell_heq_of_heq
      (congrArg G₁.obj (Functor.congr_obj (ComposableTriple.mapOfComm_comp_thd hFsrc hFtgt) X))
      (congrArg G₁.obj (Functor.congr_obj (ComposableTriple.mapOfComm_comp_thd hFsrc hFtgt) Y))
      ((conj_eqToHom_iff_heq' _ _ _ _).mp hG)
    exact ((ComposableTriple.mapOfComm_map_thdCell_heq hGsrc hGtgt _).trans hcell).trans
      (ComposableTriple.mapOfComm_map_thdCell_heq hsrc htgt φ).symm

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
      fstCell := (τ₁.app ((ComposableTriple.fst D).obj X)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc' _) (Functor.congr_obj hFtgt' _)
        ((conj_eqToHom_iff_heq _ _
            (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
          (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
            (τ₀.app X.obj₀) (τ₁.app ((ComposableTriple.fst D).obj X))
            (hτsrc ((ComposableTriple.fst D).obj X))))
        ((conj_eqToHom_iff_heq _ _
            (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
          (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
            (τ₀.app X.obj₁) (τ₁.app ((ComposableTriple.fst D).obj X))
            (hτtgt ((ComposableTriple.fst D).obj X))))
      sndCell := (τ₁.app ((ComposableTriple.snd D).obj X)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc' _) (Functor.congr_obj hFtgt' _)
        ((conj_eqToHom_iff_heq _ _
            (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
          (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
            (τ₀.app X.obj₁) (τ₁.app ((ComposableTriple.snd D).obj X))
            (hτsrc ((ComposableTriple.snd D).obj X))))
        ((conj_eqToHom_iff_heq _ _
            (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
          (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
            (τ₀.app X.obj₂) (τ₁.app ((ComposableTriple.snd D).obj X))
            (hτtgt ((ComposableTriple.snd D).obj X))))
      thdCell := (τ₁.app ((ComposableTriple.thd D).obj X)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc' _) (Functor.congr_obj hFtgt' _)
        ((conj_eqToHom_iff_heq _ _
            (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
          (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
            (τ₀.app X.obj₂) (τ₁.app ((ComposableTriple.thd D).obj X))
            (hτsrc ((ComposableTriple.thd D).obj X))))
        ((conj_eqToHom_iff_heq _ _
            (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
          (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
            (τ₀.app X.obj₃) (τ₁.app ((ComposableTriple.thd D).obj X))
            (hτtgt ((ComposableTriple.thd D).obj X)))) }
  naturality {X Y} φ := by
    refine ComposableTriple.Hom.ext'
      (τ₀.naturality φ.f₀) (τ₀.naturality φ.f₁) (τ₀.naturality φ.f₂) (τ₀.naturality φ.f₃)
      ?_ ?_ ?_
    · exact natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposableTriple.fst D).map φ)
        (ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X)
        (ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc hFtgt Y)
        (ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc' hFtgt' X)
        (ComposableTriple.mapOfComm_obj_fstLoose_heq hFsrc' hFtgt' Y)
        _ _ _ _
        (ComposableTriple.mapOfComm_map_fstCell_heq hFsrc hFtgt φ)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (ComposableTriple.mapOfComm_map_fstCell_heq hFsrc' hFtgt' φ)
    · exact natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposableTriple.snd D).map φ)
        (ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X)
        (ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc hFtgt Y)
        (ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc' hFtgt' X)
        (ComposableTriple.mapOfComm_obj_sndLoose_heq hFsrc' hFtgt' Y)
        _ _ _ _
        (ComposableTriple.mapOfComm_map_sndCell_heq hFsrc hFtgt φ)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (ComposableTriple.mapOfComm_map_sndCell_heq hFsrc' hFtgt' φ)
    · exact natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposableTriple.thd D).map φ)
        (ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc hFtgt X)
        (ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc hFtgt Y)
        (ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc' hFtgt' X)
        (ComposableTriple.mapOfComm_obj_thdLoose_heq hFsrc' hFtgt' Y)
        _ _ _ _
        (ComposableTriple.mapOfComm_map_thdCell_heq hFsrc hFtgt φ)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (ComposableTriple.mapOfComm_map_thdCell_heq hFsrc' hFtgt' φ)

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

theorem ComposableTriple.natTransOfComm_app_fstCell_heq
    (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).fstCell ≍
      (τ₁.app ((ComposableTriple.fst D).obj X)).cell := by
  dsimp only [ComposableTriple.natTransOfComm]; exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposableTriple.natTransOfComm_app_sndCell_heq
    (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).sndCell ≍
      (τ₁.app ((ComposableTriple.snd D).obj X)).cell := by
  dsimp only [ComposableTriple.natTransOfComm]; exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposableTriple.natTransOfComm_app_thdCell_heq
    (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((ComposableTriple.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).thdCell ≍
      (τ₁.app ((ComposableTriple.thd D).obj X)).cell := by
  dsimp only [ComposableTriple.natTransOfComm]; exact Cell.castEndpoints_heq _ _ _ _ _ _ _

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

end

end NatTrans

end Triple

end TauCeti.LooseArrow
