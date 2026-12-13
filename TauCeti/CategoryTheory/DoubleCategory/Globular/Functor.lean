/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Strict double functors on globular cells

A strict double functor induces functors between the horizontal and vertical globular
hom-categories. The image of a globular cell is its image square, transported along
preservation of the identity edges. Thus arbitrary and invertible globular cells map to
corresponding globular cells, and acting on any boundary of a square commutes with its image.

These operations let comparison isomorphisms for path representations be mapped using
ordinary functors and `Functor.mapIso`. Both directions are obtained from the horizontal
construction by transposing strict double functors.

The globular presentation follows A. D. Fairbanks and M. Shulman, *Doubly weak double
categories*, Applied Categorical Structures **34** (2026), article 26, Definitions 3.1–3.3.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti.StrictDoubleFunctor

open CategoryTheory DoubleCategoryStruct StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Category.{h₃} O₃} {V₃ : Category.{v₃} O₃}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}

/-- The functor on vertical globular cells, obtained by transposing both directions. -/
-- Exposure makes the vertical boundary endpoints of mapped cells compute.
@[expose]
def verticalGlobularFunctor (F : StrictDoubleFunctor D₁ D₂) (a b : O₁) :
    D₁.VerticalGlobular a b ⥤ D₂.VerticalGlobular (F.obj a) (F.obj b) :=
  F.transpose.horizontalGlobularFunctor a b

@[simp]
theorem verticalGlobularFunctor_obj_edge (F : StrictDoubleFunctor D₁ D₂) {a b : O₁}
    (p : D₁.VerticalGlobular a b) :
    ((F.verticalGlobularFunctor a b).obj p).edge = F.vMap p.edge := (rfl)

@[simp]
theorem verticalGlobularFunctor_map_cell (F : StrictDoubleFunctor D₁ D₂) {a b : O₁}
    {p q : D₁.VerticalGlobular a b} (α : p ⟶ q) :
    ((F.verticalGlobularFunctor a b).map α).cell =
      (F.map α.cell).cast (F.hMap_id a) (F.hMap_id b) rfl rfl := by
  -- Transposition swaps the order of the four equality eliminations in Cell.cast.
  simp only [verticalGlobularFunctor, horizontalGlobularFunctor, transpose,
    StrictDoubleCategory.transpose, DoubleCategoryStruct.transpose, Cell.cast]

/-- The identity double functor acts identically on vertical globular cells. -/
@[simp]
theorem id_verticalGlobularFunctor (a b : O₁) :
    (id D₁).verticalGlobularFunctor a b = 𝟭 (D₁.VerticalGlobular a b) := (rfl)

/-- Vertical globular action preserves composition of strict double functors. -/
@[simp]
theorem comp_verticalGlobularFunctor (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₃) (a b : O₁) :
    (F.comp G).verticalGlobularFunctor a b =
      F.verticalGlobularFunctor a b ⋙ G.verticalGlobularFunctor (F.obj a) (F.obj b) := by
  -- The transposed functors have the same data; their preservation proofs are irrelevant.
  have h := comp_horizontalGlobularFunctor F.transpose G.transpose a b
  convert h using 1
  rfl

/-- The edge-composition equality of a strict double functor, as a natural comparison
between horizontal pasting before and after applying its globular action. -/
def horizontalCompComparison (F : StrictDoubleFunctor D₁ D₂) (a b c : O₁) :
    D₁.hCompFunctor ⋙ F.horizontalGlobularFunctor a c ≅
      (F.horizontalGlobularFunctor a b).prod (F.horizontalGlobularFunctor b c) ⋙
        D₂.hCompFunctor :=
  NatIso.ofComponents (fun pq ↦ eqToIso (HorizontalGlobular.ext
    (F.hMap_comp pq.1.edge pq.2.edge))) (by
      intro pq rs α
      dsimp only [Functor.comp_map, Functor.prod_map]
      apply (eqToIso (HorizontalGlobular.ext
        (F.hMap_comp pq.1.edge pq.2.edge))).inv_comp_eq.mp
      apply HorizontalGlobular.hom_ext
      dsimp only [horizontalGlobularFunctor, hCompFunctor, eqToIso]
      erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
      simp)

/-- The comparison on a pair of edges is the equality morphism supplied by preservation
of horizontal composition. -/
@[simp]
theorem horizontalCompComparison_hom_app (F : StrictDoubleFunctor D₁ D₂) {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalCompComparison a b c).hom.app (p, q) =
      eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)) := (rfl)

@[simp]
theorem horizontalCompComparison_inv_app (F : StrictDoubleFunctor D₁ D₂) {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalCompComparison a b c).inv.app (p, q) =
      eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)).symm := (rfl)

/-- The natural comparison for vertical pasting of vertical globular cells. The pasting
bifunctors are the horizontal pasting bifunctors of the transposed double categories. -/
def verticalCompComparison (F : StrictDoubleFunctor D₁ D₂) (a b c : O₁) :
    D₁.transpose.hCompFunctor ⋙ F.verticalGlobularFunctor a c ≅
      (F.verticalGlobularFunctor a b).prod (F.verticalGlobularFunctor b c) ⋙
        D₂.transpose.hCompFunctor :=
  F.transpose.horizontalCompComparison a b c

/-- The vertical comparison on a pair of edges is the equality morphism supplied by
preservation of vertical composition. -/
@[simp]
theorem verticalCompComparison_hom_app (F : StrictDoubleFunctor D₁ D₂) {a b c : O₁}
    (p : D₁.VerticalGlobular a b) (q : D₁.VerticalGlobular b c) :
    (F.verticalCompComparison a b c).hom.app (p, q) =
      eqToHom (HorizontalGlobular.ext (F.vMap_comp p.edge q.edge)) := (rfl)

@[simp]
theorem verticalCompComparison_inv_app (F : StrictDoubleFunctor D₁ D₂) {a b c : O₁}
    (p : D₁.VerticalGlobular a b) (q : D₁.VerticalGlobular b c) :
    (F.verticalCompComparison a b c).inv.app (p, q) =
      eqToHom (HorizontalGlobular.ext (F.vMap_comp p.edge q.edge)).symm := (rfl)

/-- Applying a strict double functor's horizontal globular action to a pasted horizontal
globular cell equals pasting the mapped cells, conjugated by `horizontalCompComparison`. -/
theorem horizontalGlobularFunctor_map_hCompHom (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (σp : (⟨p⟩ : D₁.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D₁.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    (F.horizontalGlobularFunctor a c).map (D₁.hCompHom σp σq) =
      (F.horizontalCompComparison a b c).hom.app (⟨p⟩, ⟨q⟩) ≫
        D₂.hCompHom ((F.horizontalGlobularFunctor a b).map σp)
          ((F.horizontalGlobularFunctor b c).map σq) ≫
        (F.horizontalCompComparison a b c).inv.app (⟨p'⟩, ⟨q'⟩) := by
  refine (congrArg (F.horizontalGlobularFunctor a c).map (D₁.hCompHom_def σp σq)).trans ?_
  refine (NatIso.naturality_2 (F.horizontalCompComparison a b c)
    ((σp, σq) : (⟨p⟩, ⟨q⟩) ⟶ (⟨p'⟩, ⟨q'⟩))).symm.trans ?_
  -- `hCompFunctor.map` of a pair is `hCompHom` (`hCompHom` is not `@[expose]`).
  exact congrArg (fun f ↦ (F.horizontalCompComparison a b c).hom.app (⟨p⟩, ⟨q⟩) ≫
    f ≫ (F.horizontalCompComparison a b c).inv.app (⟨p'⟩, ⟨q'⟩))
    (D₂.hCompHom_def ((F.horizontalGlobularFunctor a b).map σp)
      ((F.horizontalGlobularFunctor b c).map σq)).symm

/-- Applying a strict double functor's vertical globular action to a pasted vertical globular
cell equals pasting the mapped cells, conjugated by `verticalCompComparison`. -/
theorem verticalGlobularFunctor_map_hCompHom (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {l l' : Edge V₁ a b} {r r' : Edge V₁ b c}
    (σl : (⟨l⟩ : D₁.VerticalGlobular a b) ⟶ ⟨l'⟩)
    (σr : (⟨r⟩ : D₁.VerticalGlobular b c) ⟶ ⟨r'⟩) :
    (F.verticalGlobularFunctor a c).map (D₁.transpose.hCompHom σl σr) =
      (F.verticalCompComparison a b c).hom.app (⟨l⟩, ⟨r⟩) ≫
        D₂.transpose.hCompHom ((F.verticalGlobularFunctor a b).map σl)
          ((F.verticalGlobularFunctor b c).map σr) ≫
        (F.verticalCompComparison a b c).inv.app (⟨l'⟩, ⟨r'⟩) :=
  F.transpose.horizontalGlobularFunctor_map_hCompHom σl σr

/-- Applying a strict double functor's horizontal globular action to a pasted horizontal
globular cell is heterogeneously equal to pasting the mapped cells. -/
theorem horizontalGlobularFunctor_map_hCompHom_heq (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (σp : (⟨p⟩ : D₁.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D₁.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    HEq ((F.horizontalGlobularFunctor a c).map (D₁.hCompHom σp σq))
      (D₂.hCompHom ((F.horizontalGlobularFunctor a b).map σp)
        ((F.horizontalGlobularFunctor b c).map σq)) := by
  rw [F.horizontalGlobularFunctor_map_hCompHom σp σq]
  -- Reduce the comparison endpoints to `eqToHom` before cancelling by heterogeneous equality.
  change eqToHom (HorizontalGlobular.ext (F.hMap_comp p q)) ≫
      D₂.hCompHom ((F.horizontalGlobularFunctor a b).map σp)
        ((F.horizontalGlobularFunctor b c).map σq) ≫
      eqToHom (HorizontalGlobular.ext (F.hMap_comp p' q')).symm ≍
    D₂.hCompHom ((F.horizontalGlobularFunctor a b).map σp)
      ((F.horizontalGlobularFunctor b c).map σq)
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Applying a strict double functor's vertical globular action to a pasted vertical globular
cell is heterogeneously equal to pasting the mapped cells. -/
theorem verticalGlobularFunctor_map_hCompHom_heq (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {l l' : Edge V₁ a b} {r r' : Edge V₁ b c}
    (σl : (⟨l⟩ : D₁.VerticalGlobular a b) ⟶ ⟨l'⟩)
    (σr : (⟨r⟩ : D₁.VerticalGlobular b c) ⟶ ⟨r'⟩) :
    HEq ((F.verticalGlobularFunctor a c).map (D₁.transpose.hCompHom σl σr))
      (D₂.transpose.hCompHom ((F.verticalGlobularFunctor a b).map σl)
        ((F.verticalGlobularFunctor b c).map σr)) :=
  F.transpose.horizontalGlobularFunctor_map_hCompHom_heq σl σr

/-- Applying a strict double functor's horizontal globular action to a pasted horizontal
globular isomorphism equals pasting the mapped isomorphisms, conjugated by
`horizontalCompComparison`. -/
theorem horizontalGlobularFunctor_mapIso_hCompIso (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (ep : D₁.HorizontalIso p p') (eq : D₁.HorizontalIso q q') :
    (F.horizontalGlobularFunctor a c).mapIso (D₁.hCompIso ep eq) =
      (F.horizontalCompComparison a b c).app (⟨p⟩, ⟨q⟩) ≪≫
        D₂.hCompIso ((F.horizontalGlobularFunctor a b).mapIso ep)
          ((F.horizontalGlobularFunctor b c).mapIso eq) ≪≫
        ((F.horizontalCompComparison a b c).app (⟨p'⟩, ⟨q'⟩)).symm := by
  apply Iso.ext
  let ep' : D₂.HorizontalIso (F.hMap p) (F.hMap p') := (F.horizontalGlobularFunctor a b).mapIso ep
  let eq' : D₂.HorizontalIso (F.hMap q) (F.hMap q') := (F.horizontalGlobularFunctor b c).mapIso eq
  -- Align the mapped globular isomorphism endpoints with `F.hMap` before rewriting `hCompIso`.
  change (F.horizontalGlobularFunctor a c).map (D₁.hCompIso ep eq).hom =
    (F.horizontalCompComparison a b c).hom.app (⟨p⟩, ⟨q⟩) ≫
      (D₂.hCompIso ep' eq').hom ≫
      (F.horizontalCompComparison a b c).inv.app (⟨p'⟩, ⟨q'⟩)
  rw [hCompIso_hom, hCompIso_hom]
  exact F.horizontalGlobularFunctor_map_hCompHom ep.hom eq.hom

/-- Applying a strict double functor's vertical globular action to a pasted vertical globular
isomorphism equals pasting the mapped isomorphisms, conjugated by `verticalCompComparison`. -/
theorem verticalGlobularFunctor_mapIso_hCompIso (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {l l' : Edge V₁ a b} {r r' : Edge V₁ b c}
    (el : D₁.VerticalIso l l') (er : D₁.VerticalIso r r') :
    (F.verticalGlobularFunctor a c).mapIso (D₁.transpose.hCompIso el er) =
      (F.verticalCompComparison a b c).app (⟨l⟩, ⟨r⟩) ≪≫
        D₂.transpose.hCompIso ((F.verticalGlobularFunctor a b).mapIso el)
          ((F.verticalGlobularFunctor b c).mapIso er) ≪≫
        ((F.verticalCompComparison a b c).app (⟨l'⟩, ⟨r'⟩)).symm :=
  F.transpose.horizontalGlobularFunctor_mapIso_hCompIso el er

/-- Applying a strict double functor's horizontal globular action to a pasted horizontal
globular isomorphism is heterogeneously equal to pasting the mapped isomorphisms. -/
theorem horizontalGlobularFunctor_mapIso_hCompIso_heq (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (ep : D₁.HorizontalIso p p') (eq : D₁.HorizontalIso q q') :
    HEq ((F.horizontalGlobularFunctor a c).mapIso (D₁.hCompIso ep eq))
      (D₂.hCompIso ((F.horizontalGlobularFunctor a b).mapIso ep)
        ((F.horizontalGlobularFunctor b c).mapIso eq)) := by
  refine Iso.hext _ _ (HorizontalGlobular.ext (F.hMap_comp p q))
    (HorizontalGlobular.ext (F.hMap_comp p' q')) ?_
  let ep' : D₂.HorizontalIso (F.hMap p) (F.hMap p') := (F.horizontalGlobularFunctor a b).mapIso ep
  let eq' : D₂.HorizontalIso (F.hMap q) (F.hMap q') := (F.horizontalGlobularFunctor b c).mapIso eq
  -- Align the mapped globular isomorphism endpoints with `F.hMap` before rewriting `hCompIso`.
  change HEq ((F.horizontalGlobularFunctor a c).map (D₁.hCompIso ep eq).hom)
    (D₂.hCompIso ep' eq').hom
  rw [hCompIso_hom, hCompIso_hom]
  exact F.horizontalGlobularFunctor_map_hCompHom_heq ep.hom eq.hom

/-- Applying a strict double functor's vertical globular action to a pasted vertical globular
isomorphism is heterogeneously equal to pasting the mapped isomorphisms. -/
theorem verticalGlobularFunctor_mapIso_hCompIso_heq (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {l l' : Edge V₁ a b} {r r' : Edge V₁ b c}
    (el : D₁.VerticalIso l l') (er : D₁.VerticalIso r r') :
    HEq ((F.verticalGlobularFunctor a c).mapIso (D₁.transpose.hCompIso el er))
      (D₂.transpose.hCompIso ((F.verticalGlobularFunctor a b).mapIso el)
        ((F.verticalGlobularFunctor b c).mapIso er)) :=
  F.transpose.horizontalGlobularFunctor_mapIso_hCompIso_heq el er

/-- Mapping a horizontal globular cell along two strict double functors whose composite
is the identity recovers the original cell up to heterogeneous equality of endpoints. -/
theorem horizontalGlobularFunctor_map_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (h : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {p q : D₁.HorizontalGlobular a b} (σ : p ⟶ q) :
    HEq ((G.horizontalGlobularFunctor (F.obj a) (F.obj b)).map
        ((F.horizontalGlobularFunctor a b).map σ)) σ := by
  have hcomp : HEq (((F.comp G).horizontalGlobularFunctor a b).map σ)
      (((StrictDoubleFunctor.id D₁).horizontalGlobularFunctor a b).map σ) := by
    rw [h]
  exact (congr_arg_heq (fun H ↦ H.map σ)
    (comp_horizontalGlobularFunctor F G a b).symm).trans hcomp

/-- Mapping a vertical globular cell along two strict double functors whose composite
is the identity recovers the original cell up to heterogeneous equality of endpoints. -/
theorem verticalGlobularFunctor_map_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (h : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {l r : D₁.VerticalGlobular a b} (τ : l ⟶ r) :
    HEq ((G.verticalGlobularFunctor (F.obj a) (F.obj b)).map
        ((F.verticalGlobularFunctor a b).map τ)) τ :=
  horizontalGlobularFunctor_map_cancel_heq F.transpose G.transpose
    ((transpose_comp F G).symm.trans ((congrArg transpose h).trans transpose_id)) τ

/-- Mapping a horizontal globular isomorphism along two strict double functors whose composite
is the identity recovers the original isomorphism up to heterogeneous equality of endpoints. -/
theorem horizontalGlobularFunctor_mapIso_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (h : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {p q : Edge H₁ a b} (α : D₁.HorizontalIso p q) :
    HEq ((G.horizontalGlobularFunctor (F.obj a) (F.obj b)).mapIso
        ((F.horizontalGlobularFunctor a b).mapIso α)) α := by
  have aux : ∀ {a' b' : O₁} {x' y' : D₁.HorizontalGlobular a' b'}
      {x y : D₁.HorizontalGlobular a b} (e' : x' ≅ y') (e : x ≅ y),
      a' = a → b' = b → HEq x' x → HEq y' y → HEq e'.hom e.hom → HEq e' e := by
    rintro a' b' x' y' x y e' e rfl rfl hx hy hhom
    exact Iso.hext e' e (eq_of_heq hx) (eq_of_heq hy) hhom
  exact aux _ α (congrArg (fun H ↦ H.obj a) h) (congrArg (fun H ↦ H.obj b) h)
    (congr_arg_heq (fun H ↦ (H.horizontalGlobularFunctor a b).obj ⟨p⟩) h)
    (congr_arg_heq (fun H ↦ (H.horizontalGlobularFunctor a b).obj ⟨q⟩) h)
    (horizontalGlobularFunctor_map_cancel_heq F G h α.hom)

/-- Mapping a vertical globular isomorphism along two strict double functors whose composite
is the identity recovers the original isomorphism up to heterogeneous equality of endpoints. -/
theorem verticalGlobularFunctor_mapIso_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (h : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {l r : Edge V₁ a b} (α : D₁.VerticalIso l r) :
    HEq ((G.verticalGlobularFunctor (F.obj a) (F.obj b)).mapIso
        ((F.verticalGlobularFunctor a b).mapIso α)) α :=
  horizontalGlobularFunctor_mapIso_cancel_heq F.transpose G.transpose
    ((transpose_comp F G).symm.trans ((congrArg transpose h).trans transpose_id)) α

section BoundaryChange

variable (F : StrictDoubleFunctor D₁ D₂) {a b c d : O₁}
  {p p' : Edge H₁ a b} {q q' : Edge H₁ c d}
  {l l' : Edge V₁ a c} {r r' : Edge V₁ b d}

/-- Mapping a square commutes with prepending a globular cell on its top boundary. -/
@[simp]
theorem map_prependTop (σ : (⟨p'⟩ : D₁.HorizontalGlobular a b) ⟶ ⟨p⟩) (α : D₁.Cell p q l r) :
    F.map (D₁.prependTop σ α) =
      D₂.prependTop ((F.horizontalGlobularFunctor a b).map σ) (F.map α) := by
  dsimp only [horizontalGlobularFunctor]
  simp [prependTop_def]

/-- Mapping a square commutes with appending a globular cell on its bottom boundary. -/
@[simp]
theorem map_appendBottom (σ : (⟨q⟩ : D₁.HorizontalGlobular c d) ⟶ ⟨q'⟩) (α : D₁.Cell p q l r) :
    F.map (D₁.appendBottom σ α) =
      D₂.appendBottom ((F.horizontalGlobularFunctor c d).map σ) (F.map α) := by
  dsimp only [horizontalGlobularFunctor]
  simp [appendBottom_def]

/-- Mapping a square commutes with prepending a globular cell on its left boundary. -/
@[simp]
theorem map_prependLeft (τ : (⟨l'⟩ : D₁.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D₁.Cell p q l r) :
    F.map (D₁.prependLeft τ α) =
      D₂.prependLeft ((F.verticalGlobularFunctor a c).map τ) (F.map α) := by
  rw [D₁.prependLeft_eq_transpose_prependTop]
  erw [D₂.prependLeft_eq_transpose_prependTop]
  exact F.transpose.map_prependTop τ α

/-- Mapping a square commutes with appending a globular cell on its right boundary. -/
@[simp]
theorem map_appendRight (τ : (⟨r⟩ : D₁.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D₁.Cell p q l r) :
    F.map (D₁.appendRight τ α) =
      D₂.appendRight ((F.verticalGlobularFunctor b d).map τ) (F.map α) := by
  rw [D₁.appendRight_eq_transpose_appendBottom]
  erw [D₂.appendRight_eq_transpose_appendBottom]
  exact F.transpose.map_appendBottom τ α

/-- Mapping a square commutes with changing its top boundary by a globular isomorphism. -/
@[simp]
theorem map_changeTop (e : D₁.HorizontalIso p p') (α : D₁.Cell p q l r) :
    F.map (D₁.changeTop e α) =
      D₂.changeTop ((F.horizontalGlobularFunctor a b).mapIso e) (F.map α) := by
  dsimp only [horizontalGlobularFunctor, Functor.mapIso]
  rw [D₁.changeTop_eq_prependTop, D₂.changeTop_eq_prependTop]
  exact F.map_prependTop e.inv α

/-- Mapping a square commutes with changing its bottom boundary by a globular isomorphism. -/
@[simp]
theorem map_changeBottom (e : D₁.HorizontalIso q q') (α : D₁.Cell p q l r) :
    F.map (D₁.changeBottom e α) =
      D₂.changeBottom ((F.horizontalGlobularFunctor c d).mapIso e) (F.map α) := by
  dsimp only [horizontalGlobularFunctor, Functor.mapIso]
  rw [D₁.changeBottom_eq_appendBottom, D₂.changeBottom_eq_appendBottom]
  exact F.map_appendBottom e.hom α

/-- Mapping a square commutes with changing its left boundary by a globular isomorphism. -/
@[simp]
theorem map_changeLeft (e : D₁.VerticalIso l l') (α : D₁.Cell p q l r) :
    F.map (D₁.changeLeft e α) =
      D₂.changeLeft ((F.verticalGlobularFunctor a c).mapIso e) (F.map α) := by
  rw [D₁.changeLeft_eq_transpose_changeTop]
  erw [D₂.changeLeft_eq_transpose_changeTop]
  exact F.transpose.map_changeTop e α

/-- Mapping a square commutes with changing its right boundary by a globular isomorphism. -/
@[simp]
theorem map_changeRight (e : D₁.VerticalIso r r') (α : D₁.Cell p q l r) :
    F.map (D₁.changeRight e α) =
      D₂.changeRight ((F.verticalGlobularFunctor b d).mapIso e) (F.map α) := by
  rw [D₁.changeRight_eq_transpose_changeBottom]
  erw [D₂.changeRight_eq_transpose_changeBottom]
  exact F.transpose.map_changeBottom e α

end BoundaryChange

end TauCeti.StrictDoubleFunctor
