/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Prelax
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Prelax adjunctions of pseudo double categories

A prelax adjunction `PrelaxAdjunction F G` between prelax double functors
`F : PrelaxDoubleFunctor D E` and `G : PrelaxDoubleFunctor E D` consists of a pair of ordinary
adjunctions `F.toFunctor ⊣ G.toFunctor` on tight categories and
`F.mapLooseArrow ⊣ G.mapLooseArrow` on categories of loose arrows, whose units and counits have
their tight frames given by the tight unit and counit via `src` and `tgt`.

Such a prelax adjunction packages its unit and counit as prelax tight transformations, induces
adjunctions on composable pairs and composable triples of loose arrows, and can be reconstructed
either from prelax tight transformations satisfying the triangle identities or from raw adjunctions
whose loose-arrow functors commute strictly with `src` and `tgt` and whose units (resp. counits)
agree with the tight unit (resp. counit) over `src` and `tgt`.

## Main declarations

* `TauCeti.PrelaxAdjunction`: compatible tight and loose-arrow adjunctions between prelax double
  functors, with `unit`, `counit`, and extensionality (`ext`).
* `TauCeti.PrelaxAdjunction.ofPrelaxTightTrans`: constructor from prelax tight transformations
  satisfying the tight and loose triangle identities.
* `TauCeti.PrelaxAdjunction.ofLooseArrowLeft` and `TauCeti.PrelaxAdjunction.ofLooseArrowRight`:
  constructors from tight and loose-arrow adjunctions strictly commuting with `src` and `tgt`
  whose units (resp. counits) agree with the tight unit (resp. counit) over `src` and `tgt`.
* `TauCeti.PrelaxAdjunction.adjPair` and `TauCeti.PrelaxAdjunction.adjTriple`: induced adjunctions
  on composable pairs and composable triples of loose arrows.

## References

* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §§3–4.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §§7–8.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A prelax adjunction between prelax double functors `F` and `G`: ordinary adjunctions on tight
categories and on categories of loose arrows whose units and counits have matching tight frames
under `src` and `tgt`. -/
structure PrelaxAdjunction (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E D) where
  /-- The adjunction on tight categories. -/
  adj₀ : F.toFunctor ⊣ G.toFunctor
  /-- The adjunction on loose-arrow categories. -/
  adj₁ : F.mapLooseArrow ⊣ G.mapLooseArrow
  /-- Left frame compatibility for the unit. -/
  unit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left = adj₀.unit.app X.src
  /-- Right frame compatibility for the unit. -/
  unit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right = adj₀.unit.app X.tgt
  /-- Left frame compatibility for the counit. -/
  counit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left = adj₀.counit.app Y.src
  /-- Right frame compatibility for the counit. -/
  counit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right = adj₀.counit.app Y.tgt

namespace PrelaxAdjunction

/-- Two prelax adjunctions with equal tight and loose-arrow adjunctions are equal. -/
@[ext]
theorem ext {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D}
    {adj adj' : PrelaxAdjunction F G} (h₀ : adj.adj₀ = adj'.adj₀) (h₁ : adj.adj₁ = adj'.adj₁) :
    adj = adj' := by
  cases adj
  cases adj'
  subst h₀ h₁
  rfl

section UnitCounit

variable {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D} (adj : PrelaxAdjunction F G)

/-- The unit of a prelax adjunction, as a prelax tight transformation. -/
-- Exposed so `adj.unit.app` reduces in the dependent `Cell` types of `unit_appLoose` and
-- `left_triangle_appLoose`/`right_triangle_appLoose`.
@[expose] def unit : PrelaxDoubleFunctor.id D ⟶ F.comp G where
  __ := adj.adj₀.unit
  appLoose {a b} m :=
    (adj.adj₁.unit.app ⟨a, b, m⟩).cell.cast (adj.unit_left ⟨a, b, m⟩) (adj.unit_right ⟨a, b, m⟩)
  naturality_cell {a b c d m n f g} α := by
    let φ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩ := ⟨f, g, α⟩
    have h := adj.adj₁.unit.naturality φ
    simp only [Functor.id_map] at h
    have hnat : (φ ≫ adj.adj₁.unit.app ⟨c, d, n⟩).cell ≍
        (adj.adj₁.unit.app ⟨a, b, m⟩ ≫ (F.mapLooseArrow ⋙ G.mapLooseArrow).map φ).cell := by
      rw [h]
    have hlhs : vcomp α ((adj.adj₁.unit.app ⟨c, d, n⟩).cell.cast
          (adj.unit_left ⟨c, d, n⟩) (adj.unit_right ⟨c, d, n⟩))
          (adj.adj₀.unit.naturality f) (adj.adj₀.unit.naturality g) ≍
        (φ ≫ adj.adj₁.unit.app ⟨c, d, n⟩).cell := by
      rw [LooseArrow.comp_cell]
      dsimp only [φ]
      exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl
        (adj.unit_left ⟨c, d, n⟩).symm (adj.unit_right ⟨c, d, n⟩).symm HEq.rfl
        (Cell.cast_heq _ _ _) (adj.adj₀.unit.naturality f) (adj.adj₀.unit.naturality g) rfl rfl
    have hrhs : (adj.adj₁.unit.app ⟨a, b, m⟩ ≫ (F.mapLooseArrow ⋙ G.mapLooseArrow).map φ).cell ≍
        vcomp ((adj.adj₁.unit.app ⟨a, b, m⟩).cell.cast
          (adj.unit_left ⟨a, b, m⟩) (adj.unit_right ⟨a, b, m⟩)) (G.mapCell (F.mapCell α))
          rfl rfl := by
      rw [Functor.comp_map, PrelaxDoubleFunctor.mapLooseArrow_map,
        PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_cell]
      dsimp only [φ]
      exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl
        (adj.unit_left ⟨a, b, m⟩) (adj.unit_right ⟨a, b, m⟩) rfl rfl
        (Cell.cast_heq _ _ _).symm HEq.rfl rfl rfl rfl rfl
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell]
    exact eq_of_heq ((hlhs.trans hnat).trans hrhs)

@[simp]
theorem unit_toNatTrans : adj.unit.toNatTrans = adj.adj₀.unit :=
  (rfl)

theorem unit_app (a : D) : adj.unit.app a = adj.adj₀.unit.app a :=
  (rfl)

@[simp]
theorem unit_appLoose {a b : D} (m : Loose a b) :
    adj.unit.appLoose m =
      (adj.adj₁.unit.app ⟨a, b, m⟩).cell.cast
        (adj.unit_left ⟨a, b, m⟩) (adj.unit_right ⟨a, b, m⟩) :=
  (rfl)

@[simp]
theorem unit_toLooseArrowNatTrans :
    adj.unit.toLooseArrowNatTrans = adj.adj₁.unit := by
  apply NatTrans.ext
  funext X
  rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact LooseArrow.Hom.ext' (adj.unit_left X).symm (adj.unit_right X).symm
    (Cell.cast_heq _ _ _)

/-- The counit of a prelax adjunction, as a prelax tight transformation. -/
-- Exposed so `adj.counit.app` reduces in the dependent `Cell` types of `counit_appLoose` and
-- `left_triangle_appLoose`/`right_triangle_appLoose`.
@[expose] def counit : G.comp F ⟶ PrelaxDoubleFunctor.id E where
  __ := adj.adj₀.counit
  appLoose {c d} n :=
    (adj.adj₁.counit.app ⟨c, d, n⟩).cell.cast
      (adj.counit_left ⟨c, d, n⟩) (adj.counit_right ⟨c, d, n⟩)
  naturality_cell {a b c d m n f g} α := by
    let ψ : (⟨a, b, m⟩ : LooseArrow E) ⟶ ⟨c, d, n⟩ := ⟨f, g, α⟩
    have h := adj.adj₁.counit.naturality ψ
    simp only [Functor.id_map] at h
    have hnat : ((G.mapLooseArrow ⋙ F.mapLooseArrow).map ψ ≫ adj.adj₁.counit.app ⟨c, d, n⟩).cell ≍
        (adj.adj₁.counit.app ⟨a, b, m⟩ ≫ ψ).cell := by
      rw [h]
    have hlhs : vcomp (F.mapCell (G.mapCell α)) ((adj.adj₁.counit.app ⟨c, d, n⟩).cell.cast
          (adj.counit_left ⟨c, d, n⟩) (adj.counit_right ⟨c, d, n⟩))
          (adj.adj₀.counit.naturality f) (adj.adj₀.counit.naturality g) ≍
        ((G.mapLooseArrow ⋙ F.mapLooseArrow).map ψ ≫ adj.adj₁.counit.app ⟨c, d, n⟩).cell := by
      rw [Functor.comp_map, PrelaxDoubleFunctor.mapLooseArrow_map,
        PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_cell]
      dsimp only [ψ]
      exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl
        (adj.counit_left ⟨c, d, n⟩).symm (adj.counit_right ⟨c, d, n⟩).symm HEq.rfl
        (Cell.cast_heq _ _ _) (adj.adj₀.counit.naturality f)
        (adj.adj₀.counit.naturality g) rfl rfl
    have hrhs : (adj.adj₁.counit.app ⟨a, b, m⟩ ≫ ψ).cell ≍
        vcomp ((adj.adj₁.counit.app ⟨a, b, m⟩).cell.cast
          (adj.counit_left ⟨a, b, m⟩) (adj.counit_right ⟨a, b, m⟩)) α rfl rfl := by
      rw [LooseArrow.comp_cell]
      dsimp only [ψ]
      exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl
        (adj.counit_left ⟨a, b, m⟩) (adj.counit_right ⟨a, b, m⟩) rfl rfl
        (Cell.cast_heq _ _ _).symm HEq.rfl rfl rfl rfl rfl
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell]
    exact eq_of_heq ((hlhs.trans hnat).trans hrhs)

@[simp]
theorem counit_toNatTrans : adj.counit.toNatTrans = adj.adj₀.counit :=
  (rfl)

theorem counit_app (b : E) : adj.counit.app b = adj.adj₀.counit.app b :=
  (rfl)

@[simp]
theorem counit_appLoose {c d : E} (n : Loose c d) :
    adj.counit.appLoose n =
      (adj.adj₁.counit.app ⟨c, d, n⟩).cell.cast
        (adj.counit_left ⟨c, d, n⟩) (adj.counit_right ⟨c, d, n⟩) :=
  (rfl)

@[simp]
theorem counit_toLooseArrowNatTrans :
    adj.counit.toLooseArrowNatTrans = adj.adj₁.counit := by
  apply NatTrans.ext
  funext Y
  rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact LooseArrow.Hom.ext' (adj.counit_left Y).symm (adj.counit_right Y).symm
    (Cell.cast_heq _ _ _)

/-- The left triangle identity on a loose arrow `m : Loose a b` expressed in terms of
`adj.unit.appLoose` and `adj.counit.appLoose`. -/
theorem left_triangle_appLoose {a b : D} (m : Loose a b) :
    vcomp (F.mapCell (adj.unit.appLoose m)) (adj.counit.appLoose (F.mapLoose m))
      (adj.adj₀.left_triangle_components a) (adj.adj₀.left_triangle_components b) =
      cellId (F.mapLoose m) := by
  have h := adj.adj₁.left_triangle_components ⟨a, b, m⟩
  have hcell : (F.mapLooseArrow.map (adj.adj₁.unit.app ⟨a, b, m⟩) ≫
      adj.adj₁.counit.app (F.mapLooseArrow.obj ⟨a, b, m⟩)).cell ≍
      (𝟙 (F.mapLooseArrow.obj ⟨a, b, m⟩) : _ ⟶ _).cell := by
    rw [h]
  rw [LooseArrow.comp_cell, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_cell] at hcell
  dsimp only [PrelaxDoubleFunctor.mapLooseArrow_obj] at hcell
  have hα : F.mapCell (adj.unit.appLoose m) ≍
      F.mapCell (adj.adj₁.unit.app ⟨a, b, m⟩).cell :=
    (heq_of_eq (F.mapCell_cast _ _ _)).trans (Cell.cast_heq _ _ _)
  have hβ : adj.counit.appLoose (F.mapLoose m) ≍
      (adj.adj₁.counit.app ⟨F.obj a, F.obj b, F.mapLoose m⟩).cell :=
    Cell.cast_heq _ _ _
  have hlhs : vcomp (F.mapCell (adj.unit.appLoose m)) (adj.counit.appLoose (F.mapLoose m))
        (adj.adj₀.left_triangle_components a) (adj.adj₀.left_triangle_components b) ≍
      vcomp (F.mapCell (adj.adj₁.unit.app ⟨a, b, m⟩).cell)
        (adj.adj₁.counit.app ⟨F.obj a, F.obj b, F.mapLoose m⟩).cell rfl rfl :=
    PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl
      (congrArg F.map (adj.unit_left ⟨a, b, m⟩).symm)
      (congrArg F.map (adj.unit_right ⟨a, b, m⟩).symm)
      (adj.counit_left ⟨F.obj a, F.obj b, F.mapLoose m⟩).symm
      (adj.counit_right ⟨F.obj a, F.obj b, F.mapLoose m⟩).symm
      hα hβ (adj.adj₀.left_triangle_components a) (adj.adj₀.left_triangle_components b) rfl rfl
  exact eq_of_heq (hlhs.trans hcell)

/-- The right triangle identity on a loose arrow `n : Loose c d` expressed in terms of
`adj.unit.appLoose` and `adj.counit.appLoose`. -/
theorem right_triangle_appLoose {c d : E} (n : Loose c d) :
    vcomp (adj.unit.appLoose (G.mapLoose n)) (G.mapCell (adj.counit.appLoose n))
      (adj.adj₀.right_triangle_components c) (adj.adj₀.right_triangle_components d) =
      cellId (G.mapLoose n) := by
  have h := adj.adj₁.right_triangle_components ⟨c, d, n⟩
  have hcell : (adj.adj₁.unit.app (G.mapLooseArrow.obj ⟨c, d, n⟩) ≫
      G.mapLooseArrow.map (adj.adj₁.counit.app ⟨c, d, n⟩)).cell ≍
      (𝟙 (G.mapLooseArrow.obj ⟨c, d, n⟩) : _ ⟶ _).cell := by
    rw [h]
  rw [LooseArrow.comp_cell, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_cell] at hcell
  dsimp only [PrelaxDoubleFunctor.mapLooseArrow_obj] at hcell
  have hα : adj.unit.appLoose (G.mapLoose n) ≍
      (adj.adj₁.unit.app ⟨G.obj c, G.obj d, G.mapLoose n⟩).cell :=
    Cell.cast_heq _ _ _
  have hβ : G.mapCell (adj.counit.appLoose n) ≍
      G.mapCell (adj.adj₁.counit.app ⟨c, d, n⟩).cell :=
    (heq_of_eq (G.mapCell_cast _ _ _)).trans (Cell.cast_heq _ _ _)
  have hlhs : vcomp (adj.unit.appLoose (G.mapLoose n)) (G.mapCell (adj.counit.appLoose n))
        (adj.adj₀.right_triangle_components c) (adj.adj₀.right_triangle_components d) ≍
      vcomp (adj.adj₁.unit.app ⟨G.obj c, G.obj d, G.mapLoose n⟩).cell
        (G.mapCell (adj.adj₁.counit.app ⟨c, d, n⟩).cell) rfl rfl :=
    PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl
      (adj.unit_left ⟨G.obj c, G.obj d, G.mapLoose n⟩).symm
      (adj.unit_right ⟨G.obj c, G.obj d, G.mapLoose n⟩).symm
      (congrArg G.map (adj.counit_left ⟨c, d, n⟩).symm)
      (congrArg G.map (adj.counit_right ⟨c, d, n⟩).symm)
      hα hβ (adj.adj₀.right_triangle_components c) (adj.adj₀.right_triangle_components d) rfl rfl
  exact eq_of_heq (hlhs.trans hcell)

end UnitCounit

/-- Construct a prelax adjunction from prelax tight transformations `η` and `ε` satisfying the
tight and loose triangle identities. -/
def ofPrelaxTightTrans (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (η : PrelaxDoubleFunctor.id D ⟶ F.comp G)
    (ε : G.comp F ⟶ PrelaxDoubleFunctor.id E)
    (hleft₀ : ∀ a : D, F.map (η.app a) ≫ ε.app (F.obj a) = 𝟙 (F.obj a))
    (hright₀ : ∀ b : E, η.app (G.obj b) ≫ G.map (ε.app b) = 𝟙 (G.obj b))
    (hleft₁ : ∀ {a b : D} (m : Loose a b),
      vcomp (F.mapCell (η.appLoose m)) (ε.appLoose (F.mapLoose m)) (hleft₀ a) (hleft₀ b) =
        cellId (F.mapLoose m))
    (hright₁ : ∀ {c d : E} (n : Loose c d),
      vcomp (η.appLoose (G.mapLoose n)) (G.mapCell (ε.appLoose n)) (hright₀ c) (hright₀ d) =
        cellId (G.mapLoose n)) :
    PrelaxAdjunction F G where
  adj₀ :=
    { unit := η.toNatTrans, counit := ε.toNatTrans
      left_triangle_components := hleft₀, right_triangle_components := hright₀ }
  adj₁ :=
    { unit := η.toLooseArrowNatTrans
      counit := ε.toLooseArrowNatTrans
      left_triangle_components X := by
        refine LooseArrow.Hom.ext' ?_ ?_ ?_
        · rw [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_left,
            PrelaxTightTrans.toLooseArrowNatTrans_app, PrelaxTightTrans.toLooseArrowNatTrans_app]
          exact hleft₀ X.src
        · rw [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_right,
            PrelaxTightTrans.toLooseArrowNatTrans_app, PrelaxTightTrans.toLooseArrowNatTrans_app]
          exact hleft₀ X.tgt
        · rw [LooseArrow.comp_cell, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_cell,
            PrelaxTightTrans.toLooseArrowNatTrans_app, PrelaxTightTrans.toLooseArrowNatTrans_app]
          exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
            (hleft₀ X.src) (hleft₀ X.tgt)).trans (heq_of_eq (hleft₁ X.loose))
      right_triangle_components Y := by
        refine LooseArrow.Hom.ext' ?_ ?_ ?_
        · rw [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_left,
            PrelaxTightTrans.toLooseArrowNatTrans_app, PrelaxTightTrans.toLooseArrowNatTrans_app]
          exact hright₀ Y.src
        · rw [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_right,
            PrelaxTightTrans.toLooseArrowNatTrans_app, PrelaxTightTrans.toLooseArrowNatTrans_app]
          exact hright₀ Y.tgt
        · rw [LooseArrow.comp_cell, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_cell,
            PrelaxTightTrans.toLooseArrowNatTrans_app, PrelaxTightTrans.toLooseArrowNatTrans_app]
          exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
            (hright₀ Y.src) (hright₀ Y.tgt)).trans (heq_of_eq (hright₁ Y.loose)) }
  unit_left _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  unit_right _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  counit_left _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  counit_right _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]

section OfPrelaxTightTrans

variable (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
  (η : PrelaxDoubleFunctor.id D ⟶ F.comp G) (ε : G.comp F ⟶ PrelaxDoubleFunctor.id E)
  (hleft₀ : ∀ a : D, F.map (η.app a) ≫ ε.app (F.obj a) = 𝟙 (F.obj a))
  (hright₀ : ∀ b : E, η.app (G.obj b) ≫ G.map (ε.app b) = 𝟙 (G.obj b))
  (hleft₁ : ∀ {a b : D} (m : Loose a b),
    vcomp (F.mapCell (η.appLoose m)) (ε.appLoose (F.mapLoose m)) (hleft₀ a) (hleft₀ b) =
      cellId (F.mapLoose m))
  (hright₁ : ∀ {c d : E} (n : Loose c d),
    vcomp (η.appLoose (G.mapLoose n)) (G.mapCell (ε.appLoose n)) (hright₀ c) (hright₀ d) =
      cellId (G.mapLoose n))

@[simp]
theorem ofPrelaxTightTrans_adj₀_unit :
    (ofPrelaxTightTrans F G η ε hleft₀ hright₀ hleft₁ hright₁).adj₀.unit = η.toNatTrans :=
  (rfl)

@[simp]
theorem ofPrelaxTightTrans_adj₀_counit :
    (ofPrelaxTightTrans F G η ε hleft₀ hright₀ hleft₁ hright₁).adj₀.counit = ε.toNatTrans :=
  (rfl)

@[simp]
theorem ofPrelaxTightTrans_adj₁_unit :
    (ofPrelaxTightTrans F G η ε hleft₀ hright₀ hleft₁ hright₁).adj₁.unit =
      η.toLooseArrowNatTrans :=
  (rfl)

@[simp]
theorem ofPrelaxTightTrans_adj₁_counit :
    (ofPrelaxTightTrans F G η ε hleft₀ hright₀ hleft₁ hright₁).adj₁.counit =
      ε.toLooseArrowNatTrans :=
  (rfl)

@[simp]
theorem ofPrelaxTightTrans_unit :
    (ofPrelaxTightTrans F G η ε hleft₀ hright₀ hleft₁ hright₁).unit = η := by
  refine PrelaxTightTrans.ext' (fun _ => rfl) (fun m => ?_)
  rw [unit_appLoose]
  refine (Cell.cast_heq _ _ _).trans ?_
  rw [ofPrelaxTightTrans_adj₁_unit, PrelaxTightTrans.toLooseArrowNatTrans_app]
  rfl

@[simp]
theorem ofPrelaxTightTrans_counit :
    (ofPrelaxTightTrans F G η ε hleft₀ hright₀ hleft₁ hright₁).counit = ε := by
  refine PrelaxTightTrans.ext' (fun _ => rfl) (fun n => ?_)
  rw [counit_appLoose]
  refine (Cell.cast_heq _ _ _).trans ?_
  rw [ofPrelaxTightTrans_adj₁_counit, PrelaxTightTrans.toLooseArrowNatTrans_app]
  rfl

end OfPrelaxTightTrans

section OfLooseArrow

private theorem eq_counit_of_unit_comp_eq {F : PrelaxDoubleFunctor D E}
    {G : PrelaxDoubleFunctor E D} (adj₀ : F.toFunctor ⊣ G.toFunctor) {b : E}
    (f : F.obj (G.obj b) ⟶ b) (h : adj₀.unit.app (G.obj b) ≫ G.map f = 𝟙 (G.obj b)) :
    f = adj₀.counit.app b :=
  (adj₀.homEquiv (G.obj b) b).injective <| by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj₀.right_triangle_components, h]

private theorem eq_unit_of_comp_counit_eq {F : PrelaxDoubleFunctor D E}
    {G : PrelaxDoubleFunctor E D} (adj₀ : F.toFunctor ⊣ G.toFunctor) {a : D}
    (f : a ⟶ G.obj (F.obj a)) (h : F.map f ≫ adj₀.counit.app (F.obj a) = 𝟙 (F.obj a)) :
    f = adj₀.unit.app a :=
  (adj₀.homEquiv a (F.obj a)).symm.injective <| by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, adj₀.left_triangle_components, h]

/-- Build a prelax adjunction `ofLooseArrow F₀ F₁ hsrc htgt ⊣ G` from tight and loose-arrow
adjunctions whose units agree over `src` and `tgt`; counit frame compatibility is derived from
the triangle identities. -/
def ofLooseArrowLeft (G : PrelaxDoubleFunctor E D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₀ : F₀ ⊣ G.toFunctor) (adj₁ : F₁ ⊣ G.mapLooseArrow)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt) :
    PrelaxAdjunction (PrelaxDoubleFunctor.ofLooseArrow F₀ F₁ hsrc htgt) G :=
  let hF := PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt
  let adj₁' := adj₁.ofNatIsoLeft (eqToIso hF.symm)
  let hunit_left' (X : LooseArrow D) : (adj₁'.unit.app X).left = adj₀.unit.app X.src :=
    eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.hom, eqToHom_map, eqToHom_app]
      have hG := Functor.congr_obj hF.symm X
      exact (LooseArrow.Hom.comp_eqToHom_left_heq (adj₁.unit.app X)
        (congrArg G.mapLooseArrow.obj hG)).trans (hunit_left X)
  let hunit_right' (X : LooseArrow D) : (adj₁'.unit.app X).right = adj₀.unit.app X.tgt :=
    eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.hom, eqToHom_map, eqToHom_app]
      have hG := Functor.congr_obj hF.symm X
      exact (LooseArrow.Hom.comp_eqToHom_right_heq (adj₁.unit.app X)
        (congrArg G.mapLooseArrow.obj hG)).trans (hunit_right X)
  { adj₀ := adj₀
    adj₁ := adj₁'
    unit_left := hunit_left'
    unit_right := hunit_right'
    counit_left Y := eq_counit_of_unit_comp_eq adj₀ (adj₁'.counit.app Y).left <| by
      have h := congrArg LooseArrow.Hom.left (adj₁'.right_triangle_components Y)
      rw [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_left,
        hunit_left' (G.mapLooseArrow.obj Y)] at h
      exact h
    counit_right Y := eq_counit_of_unit_comp_eq adj₀ (adj₁'.counit.app Y).right <| by
      have h := congrArg LooseArrow.Hom.right (adj₁'.right_triangle_components Y)
      rw [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_right,
        hunit_right' (G.mapLooseArrow.obj Y)] at h
      exact h }

@[simp]
theorem ofLooseArrowLeft_adj₀ (G : PrelaxDoubleFunctor E D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₀ : F₀ ⊣ G.toFunctor) (adj₁ : F₁ ⊣ G.mapLooseArrow)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt) :
    (ofLooseArrowLeft G F₀ F₁ hsrc htgt adj₀ adj₁ hunit_left hunit_right).adj₀ = adj₀ :=
  (rfl)

@[simp]
theorem ofLooseArrowLeft_adj₁ (G : PrelaxDoubleFunctor E D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₀ : F₀ ⊣ G.toFunctor) (adj₁ : F₁ ⊣ G.mapLooseArrow)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt) :
    (ofLooseArrowLeft G F₀ F₁ hsrc htgt adj₀ adj₁ hunit_left hunit_right).adj₁ =
      adj₁.ofNatIsoLeft (eqToIso
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt).symm) :=
  (rfl)

/-- Componentwise description of the loose-arrow unit of `ofLooseArrowLeft`. -/
theorem ofLooseArrowLeft_adj₁_unit_app (G : PrelaxDoubleFunctor E D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₀ : F₀ ⊣ G.toFunctor) (adj₁ : F₁ ⊣ G.mapLooseArrow)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt)
    (X : LooseArrow D) :
    (ofLooseArrowLeft G F₀ F₁ hsrc htgt adj₀ adj₁ hunit_left hunit_right).adj₁.unit.app X =
      adj₁.unit.app X ≫ G.mapLooseArrow.map (eqToHom (Functor.congr_obj
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt).symm X)) := by
  simp [ofLooseArrowLeft_adj₁, Adjunction.ofNatIsoLeft]

/-- Build a prelax adjunction `F ⊣ ofLooseArrow G₀ G₁ hsrc htgt` from tight and loose-arrow
adjunctions whose counits agree over `src` and `tgt`; unit frame compatibility is derived from
the triangle identities. -/
def ofLooseArrowRight (F : PrelaxDoubleFunctor D E) (G₀ : E ⥤ D)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D)
    (hsrc : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (htgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (adj₀ : F.toFunctor ⊣ G₀) (adj₁ : F.mapLooseArrow ⊣ G₁)
    (hcounit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left ≍ adj₀.counit.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right ≍ adj₀.counit.app Y.tgt) :
    PrelaxAdjunction F (PrelaxDoubleFunctor.ofLooseArrow G₀ G₁ hsrc htgt) :=
  let hG := PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow G₀ G₁ hsrc htgt
  let adj₁' := adj₁.ofNatIsoRight (eqToIso hG.symm)
  let hcounit_left' (Y : LooseArrow E) : (adj₁'.counit.app Y).left = adj₀.counit.app Y.src :=
    eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.inv, eqToHom_map, eqToHom_app]
      have hF := Functor.congr_obj hG Y
      exact (LooseArrow.Hom.eqToHom_comp_left_heq (congrArg F.mapLooseArrow.obj hF)
        (adj₁.counit.app Y)).trans (hcounit_left Y)
  let hcounit_right' (Y : LooseArrow E) : (adj₁'.counit.app Y).right = adj₀.counit.app Y.tgt :=
    eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.inv, eqToHom_map, eqToHom_app]
      have hF := Functor.congr_obj hG Y
      exact (LooseArrow.Hom.eqToHom_comp_right_heq (congrArg F.mapLooseArrow.obj hF)
        (adj₁.counit.app Y)).trans (hcounit_right Y)
  { adj₀ := adj₀
    adj₁ := adj₁'
    unit_left X := eq_unit_of_comp_counit_eq adj₀ (adj₁'.unit.app X).left <| by
      have h := congrArg LooseArrow.Hom.left (adj₁'.left_triangle_components X)
      rw [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_left,
        hcounit_left' (F.mapLooseArrow.obj X)] at h
      exact h
    unit_right X := eq_unit_of_comp_counit_eq adj₀ (adj₁'.unit.app X).right <| by
      have h := congrArg LooseArrow.Hom.right (adj₁'.left_triangle_components X)
      rw [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_right,
        hcounit_right' (F.mapLooseArrow.obj X)] at h
      exact h
    counit_left := hcounit_left'
    counit_right := hcounit_right' }

@[simp]
theorem ofLooseArrowRight_adj₀ (F : PrelaxDoubleFunctor D E) (G₀ : E ⥤ D)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D)
    (hsrc : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (htgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (adj₀ : F.toFunctor ⊣ G₀) (adj₁ : F.mapLooseArrow ⊣ G₁)
    (hcounit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left ≍ adj₀.counit.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right ≍ adj₀.counit.app Y.tgt) :
    (ofLooseArrowRight F G₀ G₁ hsrc htgt adj₀ adj₁ hcounit_left hcounit_right).adj₀ = adj₀ :=
  (rfl)

@[simp]
theorem ofLooseArrowRight_adj₁ (F : PrelaxDoubleFunctor D E) (G₀ : E ⥤ D)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D)
    (hsrc : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (htgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (adj₀ : F.toFunctor ⊣ G₀) (adj₁ : F.mapLooseArrow ⊣ G₁)
    (hcounit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left ≍ adj₀.counit.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right ≍ adj₀.counit.app Y.tgt) :
    (ofLooseArrowRight F G₀ G₁ hsrc htgt adj₀ adj₁ hcounit_left hcounit_right).adj₁ =
      adj₁.ofNatIsoRight (eqToIso
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow G₀ G₁ hsrc htgt).symm) :=
  (rfl)

/-- Componentwise description of the loose-arrow counit of `ofLooseArrowRight`. -/
theorem ofLooseArrowRight_adj₁_counit_app (F : PrelaxDoubleFunctor D E) (G₀ : E ⥤ D)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D)
    (hsrc : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (htgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (adj₀ : F.toFunctor ⊣ G₀) (adj₁ : F.mapLooseArrow ⊣ G₁)
    (hcounit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left ≍ adj₀.counit.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right ≍ adj₀.counit.app Y.tgt)
    (Y : LooseArrow E) :
    (ofLooseArrowRight F G₀ G₁ hsrc htgt adj₀ adj₁ hcounit_left hcounit_right).adj₁.counit.app Y =
      F.mapLooseArrow.map (eqToHom (Functor.congr_obj
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow G₀ G₁ hsrc htgt) Y)) ≫
        adj₁.counit.app Y := by
  simp [ofLooseArrowRight_adj₁, Adjunction.ofNatIsoRight]

end OfLooseArrow

section Composable

variable {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D} (adj : PrelaxAdjunction F G)

private theorem left_triangle_vcomp_heq {a b : D} (m : Loose a b) :
    vcomp (F.mapCell (adj.unit.appLoose m)) (adj.counit.appLoose (F.mapLoose m)) rfl rfl ≍
      cellId (F.mapLoose m) :=
  (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
    (adj.adj₀.left_triangle_components a) (adj.adj₀.left_triangle_components b)).trans
    (heq_of_eq (adj.left_triangle_appLoose m))

private theorem right_triangle_vcomp_heq {c d : E} (n : Loose c d) :
    vcomp (adj.unit.appLoose (G.mapLoose n)) (G.mapCell (adj.counit.appLoose n)) rfl rfl ≍
      cellId (G.mapLoose n) :=
  (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
    (adj.adj₀.right_triangle_components c) (adj.adj₀.right_triangle_components d)).trans
    (heq_of_eq (adj.right_triangle_appLoose n))

/-- The induced adjunction `F.mapComposablePair ⊣ G.mapComposablePair` on composable pairs of
loose arrows. -/
def adjPair : F.mapComposablePair ⊣ G.mapComposablePair where
  unit := adj.unit.toComposablePairNatTrans
  counit := adj.counit.toComposablePairNatTrans
  left_triangle_components X := by
    refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
    · rw [LooseArrow.ComposablePair.comp_left, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_left, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposablePair.comp_mid, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_mid, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposablePair.comp_right, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_right, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposablePair.comp_fstCell, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_fstCell, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact left_triangle_vcomp_heq adj _
    · rw [LooseArrow.ComposablePair.comp_sndCell, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_sndCell, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact left_triangle_vcomp_heq adj _
  right_triangle_components Y := by
    refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
    · rw [LooseArrow.ComposablePair.comp_left, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_left, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposablePair.comp_mid, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_mid, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposablePair.comp_right, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_right, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposablePair.comp_fstCell, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_fstCell, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact right_triangle_vcomp_heq adj _
    · rw [LooseArrow.ComposablePair.comp_sndCell, PrelaxDoubleFunctor.mapComposablePair_map,
        LooseArrow.ComposablePair.id_sndCell, PrelaxTightTrans.toComposablePairNatTrans_app,
        PrelaxTightTrans.toComposablePairNatTrans_app]
      exact right_triangle_vcomp_heq adj _

theorem adjPair_unit : adj.adjPair.unit = adj.unit.toComposablePairNatTrans :=
  (rfl)

theorem adjPair_counit : adj.adjPair.counit = adj.counit.toComposablePairNatTrans :=
  (rfl)

@[simp]
theorem adjPair_unit_app (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    adj.adjPair.unit.app X = ⟨adj.unit.app X.left, adj.unit.app X.mid, adj.unit.app X.right,
      adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose⟩ :=
  PrelaxTightTrans.toComposablePairNatTrans_app _ _

@[simp]
theorem adjPair_counit_app (Y : LooseArrow.ComposablePair.{u₂, v₂, w₂, x₂} E) :
    adj.adjPair.counit.app Y = ⟨adj.counit.app Y.left, adj.counit.app Y.mid,
      adj.counit.app Y.right, adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose⟩ :=
  PrelaxTightTrans.toComposablePairNatTrans_app _ _

/-- The induced adjunction on composable triples of loose arrows. -/
def adjTriple : F.mapComposableTriple ⊣ G.mapComposableTriple where
  unit := adj.unit.toComposableTripleNatTrans
  counit := adj.counit.toComposableTripleNatTrans
  left_triangle_components X := by
    refine LooseArrow.ComposableTriple.Hom.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [LooseArrow.ComposableTriple.comp_f₀, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₀, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_f₁, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₁, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_f₂, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₂, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_f₃, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₃, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.left_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_fstCell, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_fstCell, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact left_triangle_vcomp_heq adj _
    · rw [LooseArrow.ComposableTriple.comp_sndCell, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_sndCell, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact left_triangle_vcomp_heq adj _
    · rw [LooseArrow.ComposableTriple.comp_thdCell, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_thdCell, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact left_triangle_vcomp_heq adj _
  right_triangle_components Y := by
    refine LooseArrow.ComposableTriple.Hom.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [LooseArrow.ComposableTriple.comp_f₀, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₀, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_f₁, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₁, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_f₂, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₂, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_f₃, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_f₃, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact adj.adj₀.right_triangle_components _
    · rw [LooseArrow.ComposableTriple.comp_fstCell, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_fstCell, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact right_triangle_vcomp_heq adj _
    · rw [LooseArrow.ComposableTriple.comp_sndCell, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_sndCell, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact right_triangle_vcomp_heq adj _
    · rw [LooseArrow.ComposableTriple.comp_thdCell, PrelaxDoubleFunctor.mapComposableTriple_map,
        LooseArrow.ComposableTriple.id_thdCell, PrelaxTightTrans.toComposableTripleNatTrans_app,
        PrelaxTightTrans.toComposableTripleNatTrans_app]
      exact right_triangle_vcomp_heq adj _

theorem adjTriple_unit : adj.adjTriple.unit = adj.unit.toComposableTripleNatTrans :=
  (rfl)

theorem adjTriple_counit : adj.adjTriple.counit = adj.counit.toComposableTripleNatTrans :=
  (rfl)

@[simp]
theorem adjTriple_unit_app (X : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    adj.adjTriple.unit.app X = ⟨adj.unit.app X.obj₀, adj.unit.app X.obj₁, adj.unit.app X.obj₂,
      adj.unit.app X.obj₃, adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose,
      adj.unit.appLoose X.thdLoose⟩ :=
  PrelaxTightTrans.toComposableTripleNatTrans_app _ _

@[simp]
theorem adjTriple_counit_app (Y : LooseArrow.ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    adj.adjTriple.counit.app Y = ⟨adj.counit.app Y.obj₀, adj.counit.app Y.obj₁,
      adj.counit.app Y.obj₂, adj.counit.app Y.obj₃, adj.counit.appLoose Y.fstLoose,
      adj.counit.appLoose Y.sndLoose, adj.counit.appLoose Y.thdLoose⟩ :=
  PrelaxTightTrans.toComposableTripleNatTrans_app _ _

end Composable

section IsIso

variable {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D} (adj : PrelaxAdjunction F G)

/-- When the loose-arrow unit of a prelax adjunction is an isomorphism, the packaged prelax
tight transformation unit is also an isomorphism. -/
theorem isIso_unit_of_isIso_adj₁_unit [h : IsIso adj.adj₁.unit] : IsIso adj.unit := by
  rw [← PrelaxTightTrans.isIso_toLooseArrowNatTrans_iff, unit_toLooseArrowNatTrans]
  exact h

/-- When the loose-arrow counit of a prelax adjunction is an isomorphism, the packaged prelax
tight transformation counit is also an isomorphism. -/
theorem isIso_counit_of_isIso_adj₁_counit [h : IsIso adj.adj₁.counit] : IsIso adj.counit := by
  rw [← PrelaxTightTrans.isIso_toLooseArrowNatTrans_iff, counit_toLooseArrowNatTrans]
  exact h

/-- When the loose-arrow unit of a prelax adjunction is an isomorphism, so is the tight unit. -/
theorem isIso_adj₀_unit_of_isIso_adj₁_unit [IsIso adj.adj₁.unit] : IsIso adj.adj₀.unit := by
  have : IsIso adj.unit := adj.isIso_unit_of_isIso_adj₁_unit
  exact PrelaxTightTrans.isIso_toNatTrans adj.unit

/-- When the loose-arrow counit of a prelax adjunction is an isomorphism, so is the tight
counit. -/
theorem isIso_adj₀_counit_of_isIso_adj₁_counit [IsIso adj.adj₁.counit] :
    IsIso adj.adj₀.counit := by
  have : IsIso adj.counit := adj.isIso_counit_of_isIso_adj₁_counit
  exact PrelaxTightTrans.isIso_toNatTrans adj.counit

/-- When the loose-arrow unit of a prelax adjunction is an isomorphism, so is the unit on
composable pairs. -/
theorem isIso_adjPair_unit [IsIso adj.adj₁.unit] : IsIso adj.adjPair.unit := by
  have : IsIso adj.unit := adj.isIso_unit_of_isIso_adj₁_unit
  rw [adjPair_unit]
  exact PrelaxTightTrans.isIso_toComposablePairNatTrans adj.unit

/-- When the loose-arrow counit of a prelax adjunction is an isomorphism, so is the counit on
composable pairs. -/
theorem isIso_adjPair_counit [IsIso adj.adj₁.counit] : IsIso adj.adjPair.counit := by
  have : IsIso adj.counit := adj.isIso_counit_of_isIso_adj₁_counit
  rw [adjPair_counit]
  exact PrelaxTightTrans.isIso_toComposablePairNatTrans adj.counit

end IsIso

end PrelaxAdjunction

end

end TauCeti
