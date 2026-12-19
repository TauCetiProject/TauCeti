/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting

/-!
# Strict double functors on globular cells

A strict double functor induces functors between the horizontal and vertical globular
hom-categories. The image of a globular cell is its image square, transported along
preservation of the identity edges. Thus arbitrary and invertible globular cells map to
corresponding globular cells, and acting on any boundary of a square commutes with its image.

These operations let comparison isomorphisms for path representations be mapped using
ordinary functors and `Functor.mapIso`. They also transport globular pasting along
`horizontalCompComparison` and `verticalCompComparison`, and cancel heterogeneously for
strict double functors whose composite is the identity. Both directions are obtained from
the horizontal construction by transposing strict double functors.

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

section PastingAndCancellation

/-- Horizontal globular action transports pasting of horizontal globular cells along the
natural comparison `horizontalCompComparison`. -/
theorem horizontalGlobularFunctor_map_hCompHom (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (σp : (⟨p⟩ : D₁.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D₁.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    (F.horizontalGlobularFunctor a c).map (D₁.hCompHom σp σq) =
      (F.horizontalCompComparison a b c).hom.app (⟨p⟩, ⟨q⟩) ≫
        D₂.hCompHom ((F.horizontalGlobularFunctor a b).map σp)
          ((F.horizontalGlobularFunctor b c).map σq) ≫
        (F.horizontalCompComparison a b c).inv.app (⟨p'⟩, ⟨q'⟩) := by
  -- `hCompHom` and `horizontalGlobularFunctor` wrap `hCompFunctor.map` and `F.hMap`.
  erw [D₁.hCompHom_def, D₂.hCompHom_def]
  exact (NatIso.naturality_2 (F.horizontalCompComparison a b c)
    ((σp, σq) : (⟨p⟩, ⟨q⟩) ⟶ (⟨p'⟩, ⟨q'⟩))).symm

/-- Horizontal globular action preserves pasting of horizontal globular cells up to
heterogeneous equality across the edge-composition transports. -/
theorem horizontalGlobularFunctor_map_hCompHom_heq (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (σp : (⟨p⟩ : D₁.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D₁.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    HEq ((F.horizontalGlobularFunctor a c).map (D₁.hCompHom σp σq))
      (D₂.hCompHom ((F.horizontalGlobularFunctor a b).map σp)
        ((F.horizontalGlobularFunctor b c).map σq)) :=
  (conj_eqToHom_iff_heq' _ _ (HorizontalGlobular.ext (F.hMap_comp p q))
    (HorizontalGlobular.ext (F.hMap_comp p' q')).symm).mp
    (F.horizontalGlobularFunctor_map_hCompHom σp σq)

/-- Horizontal globular action transports pasting of horizontal globular isomorphisms
along the edge-composition equality isomorphisms. -/
theorem horizontalGlobularFunctor_mapIso_hCompIso (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ b c}
    (ep : D₁.HorizontalIso p p') (eq : D₁.HorizontalIso q q') :
    (F.horizontalGlobularFunctor a c).mapIso (D₁.hCompIso ep eq) =
      eqToIso (HorizontalGlobular.ext (F.hMap_comp p q)) ≪≫
        D₂.hCompIso ((F.horizontalGlobularFunctor a b).mapIso ep)
          ((F.horizontalGlobularFunctor b c).mapIso eq) ≪≫
        eqToIso (HorizontalGlobular.ext (F.hMap_comp p' q')).symm := by
  apply Iso.ext
  have h := F.horizontalGlobularFunctor_map_hCompHom ep.hom eq.hom
  simp only [horizontalCompComparison_hom_app, horizontalCompComparison_inv_app] at h
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom, D₁.hCompIso_hom]
  -- `D₂.hCompIso_hom` does not match `horizontalGlobularFunctor.obj` syntactically.
  erw [D₂.hCompIso_hom]
  simp only [Functor.mapIso_hom]
  exact h

/-- Vertical globular action transports pasting of vertical globular cells along the
natural comparison `verticalCompComparison`. -/
theorem verticalGlobularFunctor_map_hCompHom (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge V₁ a b} {q q' : Edge V₁ b c}
    (τp : (⟨p⟩ : D₁.VerticalGlobular a b) ⟶ ⟨p'⟩)
    (τq : (⟨q⟩ : D₁.VerticalGlobular b c) ⟶ ⟨q'⟩) :
    (F.verticalGlobularFunctor a c).map (D₁.transpose.hCompHom τp τq) =
      (F.verticalCompComparison a b c).hom.app (⟨p⟩, ⟨q⟩) ≫
        D₂.transpose.hCompHom ((F.verticalGlobularFunctor a b).map τp)
          ((F.verticalGlobularFunctor b c).map τq) ≫
        (F.verticalCompComparison a b c).inv.app (⟨p'⟩, ⟨q'⟩) :=
  F.transpose.horizontalGlobularFunctor_map_hCompHom τp τq

/-- Vertical globular action preserves pasting of vertical globular cells up to
heterogeneous equality across the vertical edge-composition transports. -/
theorem verticalGlobularFunctor_map_hCompHom_heq (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge V₁ a b} {q q' : Edge V₁ b c}
    (τp : (⟨p⟩ : D₁.VerticalGlobular a b) ⟶ ⟨p'⟩)
    (τq : (⟨q⟩ : D₁.VerticalGlobular b c) ⟶ ⟨q'⟩) :
    HEq ((F.verticalGlobularFunctor a c).map (D₁.transpose.hCompHom τp τq))
      (D₂.transpose.hCompHom ((F.verticalGlobularFunctor a b).map τp)
        ((F.verticalGlobularFunctor b c).map τq)) :=
  F.transpose.horizontalGlobularFunctor_map_hCompHom_heq τp τq

/-- Vertical globular action transports pasting of vertical globular isomorphisms along the
vertical edge-composition equality isomorphisms. -/
theorem verticalGlobularFunctor_mapIso_hCompIso (F : StrictDoubleFunctor D₁ D₂)
    {a b c : O₁} {p p' : Edge V₁ a b} {q q' : Edge V₁ b c}
    (ep : D₁.VerticalIso p p') (eq : D₁.VerticalIso q q') :
    (F.verticalGlobularFunctor a c).mapIso (D₁.transpose.hCompIso ep eq) =
      eqToIso (HorizontalGlobular.ext (F.vMap_comp p q)) ≪≫
        D₂.transpose.hCompIso ((F.verticalGlobularFunctor a b).mapIso ep)
          ((F.verticalGlobularFunctor b c).mapIso eq) ≪≫
        eqToIso (HorizontalGlobular.ext (F.vMap_comp p' q')).symm :=
  F.transpose.horizontalGlobularFunctor_mapIso_hCompIso ep eq

private theorem horizontalGlobularFunctor_comp_eq_id_apply_heq
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₁)
    (hFG : F.comp G = StrictDoubleFunctor.id D₁) (a b : O₁)
    {α : ∀ {a' b' : O₁}, (D₁.HorizontalGlobular a b ⥤ D₁.HorizontalGlobular a' b') → Sort*}
    (f : ∀ {a' b' : O₁} (K : D₁.HorizontalGlobular a b ⥤ D₁.HorizontalGlobular a' b'), α K) :
    HEq (f (F.horizontalGlobularFunctor a b ⋙
        G.horizontalGlobularFunctor (F.obj a) (F.obj b)))
      (f (𝟭 (D₁.HorizontalGlobular a b))) := by
  have hK : HEq (F.horizontalGlobularFunctor a b ⋙
      G.horizontalGlobularFunctor (F.obj a) (F.obj b))
      (𝟭 (D₁.HorizontalGlobular a b)) := by
    rw [← comp_horizontalGlobularFunctor, ← id_horizontalGlobularFunctor]
    exact congr_arg_heq
      (fun K : StrictDoubleFunctor D₁ D₁ ↦ K.horizontalGlobularFunctor a b) hFG
  have ha : G.obj (F.obj a) = a := congrArg (fun K ↦ K.obj a) hFG
  have hb : G.obj (F.obj b) = b := congrArg (fun K ↦ K.obj b) hFG
  have aux : ∀ {a' b' : O₁}, a' = a → b' = b →
      ∀ (K : D₁.HorizontalGlobular a b ⥤ D₁.HorizontalGlobular a' b'),
        HEq K (𝟭 (D₁.HorizontalGlobular a b)) →
        HEq (f K) (f (𝟭 (D₁.HorizontalGlobular a b))) := by
    rintro _ _ rfl rfl K hK'
    cases eq_of_heq hK'
    rfl
  exact aux ha hb _ hK

/-- Applying two strict double functors whose composite is the identity recovers every
horizontal globular morphism heterogeneously. -/
theorem horizontalGlobularFunctor_map_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (hFG : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {p q : D₁.HorizontalGlobular a b} (σ : p ⟶ q) :
    HEq ((G.horizontalGlobularFunctor (F.obj a) (F.obj b)).map
        ((F.horizontalGlobularFunctor a b).map σ))
      σ :=
  horizontalGlobularFunctor_comp_eq_id_apply_heq F G hFG a b (fun K ↦ K.map σ)

/-- Applying two strict double functors whose composite is the identity recovers every
horizontal globular isomorphism heterogeneously. -/
theorem horizontalGlobularFunctor_mapIso_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (hFG : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {p q : D₁.HorizontalGlobular a b} (e : p ≅ q) :
    HEq ((G.horizontalGlobularFunctor (F.obj a) (F.obj b)).mapIso
        ((F.horizontalGlobularFunctor a b).mapIso e))
      e :=
  horizontalGlobularFunctor_comp_eq_id_apply_heq F G hFG a b (fun K ↦ K.mapIso e)

private theorem transpose_comp_eq_id_of_comp_eq_id (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (hFG : F.comp G = StrictDoubleFunctor.id D₁) :
    F.transpose.comp G.transpose = StrictDoubleFunctor.id D₁.transpose := by
  rw [← transpose_comp, hFG, transpose_id]

/-- Applying two strict double functors whose composite is the identity recovers every
vertical globular morphism heterogeneously. -/
theorem verticalGlobularFunctor_map_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (hFG : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {p q : D₁.VerticalGlobular a b} (τ : p ⟶ q) :
    HEq ((G.verticalGlobularFunctor (F.obj a) (F.obj b)).map
        ((F.verticalGlobularFunctor a b).map τ))
      τ :=
  F.transpose.horizontalGlobularFunctor_map_cancel_heq G.transpose
    (transpose_comp_eq_id_of_comp_eq_id F G hFG) τ

/-- Applying two strict double functors whose composite is the identity recovers every
vertical globular isomorphism heterogeneously. -/
theorem verticalGlobularFunctor_mapIso_cancel_heq (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₁) (hFG : F.comp G = StrictDoubleFunctor.id D₁)
    {a b : O₁} {p q : D₁.VerticalGlobular a b} (e : p ≅ q) :
    HEq ((G.verticalGlobularFunctor (F.obj a) (F.obj b)).mapIso
        ((F.verticalGlobularFunctor a b).mapIso e))
      e :=
  F.transpose.horizontalGlobularFunctor_mapIso_cancel_heq G.transpose
    (transpose_comp_eq_id_of_comp_eq_id F G hFG) e

end PastingAndCancellation

end TauCeti.StrictDoubleFunctor
