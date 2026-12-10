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
whose loose-arrow functors commute strictly with `src` and `tgt`.

## Main declarations

* `TauCeti.PrelaxAdjunction`: compatible tight and loose-arrow adjunctions between prelax double
  functors, with `unit`, `counit`, and extensionality (`ext`).
* `TauCeti.PrelaxAdjunction.ofPrelaxTightTrans`: constructor from prelax tight transformations
  satisfying the tight and loose triangle identities.
* `TauCeti.PrelaxAdjunction.ofLooseArrowLeft` and `TauCeti.PrelaxAdjunction.ofLooseArrowRight`:
  constructors from tight and loose-arrow adjunctions strictly commuting with `src` and `tgt`.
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
-- Exposed so `unit_toNatTrans`, `unit_app`, and `unit_appLoose` hold definitionally.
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
-- Exposed so `counit_toNatTrans`, `counit_app`, and `counit_appLoose` hold definitionally.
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

private theorem mapCell_cast_heq (F : PrelaxDoubleFunctor D E) {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    F.mapCell (α.cast hf hg) ≍ F.mapCell α := by
  subst hf hg
  rw [Cell.cast_rfl]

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
    mapCell_cast_heq F (adj.adj₁.unit.app ⟨a, b, m⟩).cell
      (adj.unit_left ⟨a, b, m⟩) (adj.unit_right ⟨a, b, m⟩)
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
    mapCell_cast_heq G (adj.adj₁.counit.app ⟨c, d, n⟩).cell
      (adj.counit_left ⟨c, d, n⟩) (adj.counit_right ⟨c, d, n⟩)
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

private theorem ofPrelaxTightTrans_unit_nat {F : PrelaxDoubleFunctor D E}
    {G : PrelaxDoubleFunctor E D} (η : PrelaxDoubleFunctor.id D ⟶ F.comp G)
    {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    φ ≫ (⟨η.app Y.src, η.app Y.tgt, η.appLoose Y.loose⟩ :
        Y ⟶ (F.mapLooseArrow ⋙ G.mapLooseArrow).obj Y) =
      (⟨η.app X.src, η.app X.tgt, η.appLoose X.loose⟩ :
        X ⟶ (F.mapLooseArrow ⋙ G.mapLooseArrow).obj X) ≫
        (F.mapLooseArrow ⋙ G.mapLooseArrow).map φ := by
  refine LooseArrow.Hom.ext' (η.naturality φ.left) (η.naturality φ.right) ?_
  rw [Functor.comp_map, PrelaxDoubleFunctor.mapLooseArrow_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_cell, LooseArrow.comp_cell]
  dsimp only
  have h := η.naturality_cell φ.cell
  rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell] at h
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)

private theorem ofPrelaxTightTrans_counit_nat {F : PrelaxDoubleFunctor D E}
    {G : PrelaxDoubleFunctor E D} (ε : G.comp F ⟶ PrelaxDoubleFunctor.id E)
    {X Y : LooseArrow.{u₂, v₂, w₂, x₂} E} (ψ : X ⟶ Y) :
    (G.mapLooseArrow ⋙ F.mapLooseArrow).map ψ ≫
        ⟨ε.app Y.src, ε.app Y.tgt, ε.appLoose Y.loose⟩ =
      (⟨ε.app X.src, ε.app X.tgt, ε.appLoose X.loose⟩ :
        (G.mapLooseArrow ⋙ F.mapLooseArrow).obj X ⟶ X) ≫ ψ := by
  refine LooseArrow.Hom.ext' (ε.naturality ψ.left) (ε.naturality ψ.right) ?_
  rw [Functor.comp_map, PrelaxDoubleFunctor.mapLooseArrow_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_cell, LooseArrow.comp_cell]
  dsimp only
  have h := ε.naturality_cell ψ.cell
  rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell] at h
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)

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
    { unit :=
        { app X := ⟨η.app X.src, η.app X.tgt, η.appLoose X.loose⟩
          naturality {_ _} φ := ofPrelaxTightTrans_unit_nat η φ }
      counit :=
        { app Y := ⟨ε.app Y.src, ε.app Y.tgt, ε.appLoose Y.loose⟩
          naturality {_ _} ψ := ofPrelaxTightTrans_counit_nat ε ψ }
      left_triangle_components X := LooseArrow.Hom.ext' (hleft₀ X.src) (hleft₀ X.tgt) <| by
        rw [PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_cell, LooseArrow.id_cell]
        dsimp only [PrelaxDoubleFunctor.mapLooseArrow_obj]
        exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
          (hleft₀ X.src) (hleft₀ X.tgt)).trans (heq_of_eq (hleft₁ X.loose))
      right_triangle_components Y := LooseArrow.Hom.ext' (hright₀ Y.src) (hright₀ Y.tgt) <| by
        rw [PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_cell, LooseArrow.id_cell]
        dsimp only [PrelaxDoubleFunctor.mapLooseArrow_obj]
        exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
          (hright₀ Y.src) (hright₀ Y.tgt)).trans (heq_of_eq (hright₁ Y.loose)) }
  unit_left _ := rfl
  unit_right _ := rfl
  counit_left _ := rfl
  counit_right _ := rfl

section OfLooseArrow

private theorem hom_left_comp_eqToHom_heq {X Y Y' : LooseArrow D} (φ : X ⟶ Y) (hY : Y = Y') :
    (φ ≫ eqToHom hY).left ≍ φ.left := by
  subst hY
  rw [eqToHom_refl, Category.comp_id]

private theorem eqToHom_comp_hom_left_heq {X X' Y : LooseArrow D} (hX : X' = X) (φ : X ⟶ Y) :
    (eqToHom hX ≫ φ).left ≍ φ.left := by
  subst hX
  rw [eqToHom_refl, Category.id_comp]

private theorem hom_right_comp_eqToHom_heq {X Y Y' : LooseArrow D} (φ : X ⟶ Y) (hY : Y = Y') :
    (φ ≫ eqToHom hY).right ≍ φ.right := by
  subst hY
  rw [eqToHom_refl, Category.comp_id]

private theorem eqToHom_comp_hom_right_heq {X X' Y : LooseArrow D} (hX : X' = X) (φ : X ⟶ Y) :
    (eqToHom hX ≫ φ).right ≍ φ.right := by
  subst hX
  rw [eqToHom_refl, Category.id_comp]

/-- Build a prelax adjunction `ofLooseArrow F₀ F₁ hsrc htgt ⊣ G` from tight and loose-arrow
adjunctions whose units and counits agree over `src` and `tgt`. -/
@[expose] def ofLooseArrowLeft (G : PrelaxDoubleFunctor E D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₀ : F₀ ⊣ G.toFunctor) (adj₁ : F₁ ⊣ G.mapLooseArrow)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt)
    (hcounit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left ≍ adj₀.counit.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right ≍ adj₀.counit.app Y.tgt) :
    PrelaxAdjunction (PrelaxDoubleFunctor.ofLooseArrow F₀ F₁ hsrc htgt) G :=
  let hF := PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt
  let adj₁' := adj₁.ofNatIsoLeft (eqToIso hF.symm)
  { adj₀ := adj₀
    adj₁ := adj₁'
    unit_left X := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.hom, eqToHom_map, eqToHom_app]
      have hG := Functor.congr_obj hF.symm X
      exact (hom_left_comp_eqToHom_heq (adj₁.unit.app X) (congrArg G.mapLooseArrow.obj hG)).trans
        (hunit_left X)
    unit_right X := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.hom, eqToHom_map, eqToHom_app]
      have hG := Functor.congr_obj hF.symm X
      exact (hom_right_comp_eqToHom_heq (adj₁.unit.app X)
        (congrArg G.mapLooseArrow.obj hG)).trans (hunit_right X)
    counit_left Y := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerLeft_app,
        eqToIso.inv, eqToHom_app]
      exact (eqToHom_comp_hom_left_heq (Functor.congr_obj hF (G.mapLooseArrow.obj Y))
        (adj₁.counit.app Y)).trans (hcounit_left Y)
    counit_right Y := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerLeft_app,
        eqToIso.inv, eqToHom_app]
      exact (eqToHom_comp_hom_right_heq (Functor.congr_obj hF (G.mapLooseArrow.obj Y))
        (adj₁.counit.app Y)).trans (hcounit_right Y) }

/-- Build a prelax adjunction `F ⊣ ofLooseArrow G₀ G₁ hsrc htgt` from tight and loose-arrow
adjunctions whose units and counits agree over `src` and `tgt`. -/
def ofLooseArrowRight (F : PrelaxDoubleFunctor D E) (G₀ : E ⥤ D)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D)
    (hsrc : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (htgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (adj₀ : F.toFunctor ⊣ G₀) (adj₁ : F.mapLooseArrow ⊣ G₁)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt)
    (hcounit_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left ≍ adj₀.counit.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right ≍ adj₀.counit.app Y.tgt) :
    PrelaxAdjunction F (PrelaxDoubleFunctor.ofLooseArrow G₀ G₁ hsrc htgt) :=
  let hG := PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow G₀ G₁ hsrc htgt
  let adj₁' := adj₁.ofNatIsoRight (eqToIso hG.symm)
  { adj₀ := adj₀
    adj₁ := adj₁'
    unit_left X := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerLeft_app,
        eqToIso.hom, eqToHom_app]
      exact (hom_left_comp_eqToHom_heq (adj₁.unit.app X)
        (Functor.congr_obj hG.symm (F.mapLooseArrow.obj X))).trans (hunit_left X)
    unit_right X := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerLeft_app,
        eqToIso.hom, eqToHom_app]
      exact (hom_right_comp_eqToHom_heq (adj₁.unit.app X)
        (Functor.congr_obj hG.symm (F.mapLooseArrow.obj X))).trans (hunit_right X)
    counit_left Y := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.inv, eqToHom_map, eqToHom_app]
      have hF := Functor.congr_obj hG Y
      exact (eqToHom_comp_hom_left_heq (congrArg F.mapLooseArrow.obj hF)
        (adj₁.counit.app Y)).trans (hcounit_left Y)
    counit_right Y := eq_of_heq <| by
      simp only [adj₁', Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerRight_app,
        eqToIso.inv, eqToHom_map, eqToHom_app]
      have hF := Functor.congr_obj hG Y
      exact (eqToHom_comp_hom_right_heq (congrArg F.mapLooseArrow.obj hF)
        (adj₁.counit.app Y)).trans (hcounit_right Y) }

end OfLooseArrow

section Composable

variable {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D} (adj : PrelaxAdjunction F G)

private theorem adjPair_unit_nat {X Y : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    φ ≫ (⟨adj.unit.app Y.left, adj.unit.app Y.mid, adj.unit.app Y.right,
        adj.unit.appLoose Y.fstLoose, adj.unit.appLoose Y.sndLoose⟩ :
        Y ⟶ (F.mapComposablePair ⋙ G.mapComposablePair).obj Y) =
      (⟨adj.unit.app X.left, adj.unit.app X.mid, adj.unit.app X.right,
        adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose⟩ :
        X ⟶ (F.mapComposablePair ⋙ G.mapComposablePair).obj X) ≫
        (F.mapComposablePair ⋙ G.mapComposablePair).map φ := by
  refine LooseArrow.ComposablePair.Hom.ext' (adj.adj₀.unit.naturality φ.left)
    (adj.adj₀.unit.naturality φ.mid) (adj.adj₀.unit.naturality φ.right) ?_ ?_
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposablePair_map,
      PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_fstCell,
      LooseArrow.ComposablePair.comp_fstCell]
    dsimp only
    have h := adj.unit.naturality_cell φ.fstCell
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposablePair_map,
      PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_sndCell,
      LooseArrow.ComposablePair.comp_sndCell]
    dsimp only
    have h := adj.unit.naturality_cell φ.sndCell
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)

private theorem adjPair_counit_nat
    {X Y : LooseArrow.ComposablePair.{u₂, v₂, w₂, x₂} E} (ψ : X ⟶ Y) :
    (G.mapComposablePair ⋙ F.mapComposablePair).map ψ ≫
        ⟨adj.counit.app Y.left, adj.counit.app Y.mid, adj.counit.app Y.right,
          adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose⟩ =
      (⟨adj.counit.app X.left, adj.counit.app X.mid, adj.counit.app X.right,
          adj.counit.appLoose X.fstLoose, adj.counit.appLoose X.sndLoose⟩ :
          (G.mapComposablePair ⋙ F.mapComposablePair).obj X ⟶ X) ≫ ψ := by
  refine LooseArrow.ComposablePair.Hom.ext' (adj.adj₀.counit.naturality ψ.left)
    (adj.adj₀.counit.naturality ψ.mid) (adj.adj₀.counit.naturality ψ.right) ?_ ?_
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposablePair_map,
      PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_fstCell,
      LooseArrow.ComposablePair.comp_fstCell]
    dsimp only
    have h := adj.counit.naturality_cell ψ.fstCell
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposablePair_map,
      PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_sndCell,
      LooseArrow.ComposablePair.comp_sndCell]
    dsimp only
    have h := adj.counit.naturality_cell ψ.sndCell
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)

private theorem adjPair_left_tri (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    F.mapComposablePair.map (⟨adj.unit.app X.left, adj.unit.app X.mid, adj.unit.app X.right,
        adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose⟩ :
        X ⟶ (F.mapComposablePair ⋙ G.mapComposablePair).obj X) ≫
      (⟨adj.counit.app (F.obj X.left), adj.counit.app (F.obj X.mid),
        adj.counit.app (F.obj X.right), adj.counit.appLoose (F.mapLoose X.fstLoose),
        adj.counit.appLoose (F.mapLoose X.sndLoose)⟩ :
        (G.mapComposablePair ⋙ F.mapComposablePair).obj (F.mapComposablePair.obj X) ⟶
          F.mapComposablePair.obj X) = 𝟙 (F.mapComposablePair.obj X) := by
  refine LooseArrow.ComposablePair.Hom.ext' (adj.adj₀.left_triangle_components X.left)
    (adj.adj₀.left_triangle_components X.mid) (adj.adj₀.left_triangle_components X.right) ?_ ?_
  · rw [PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_fstCell,
      LooseArrow.ComposablePair.id_fstCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.left_triangle_components _)
      (adj.adj₀.left_triangle_components _)).trans (heq_of_eq (adj.left_triangle_appLoose _))
  · rw [PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_sndCell,
      LooseArrow.ComposablePair.id_sndCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.left_triangle_components _)
      (adj.adj₀.left_triangle_components _)).trans (heq_of_eq (adj.left_triangle_appLoose _))

private theorem adjPair_right_tri (Y : LooseArrow.ComposablePair.{u₂, v₂, w₂, x₂} E) :
    (⟨adj.unit.app (G.obj Y.left), adj.unit.app (G.obj Y.mid), adj.unit.app (G.obj Y.right),
        adj.unit.appLoose (G.mapLoose Y.fstLoose), adj.unit.appLoose (G.mapLoose Y.sndLoose)⟩ :
        G.mapComposablePair.obj Y ⟶
          (F.mapComposablePair ⋙ G.mapComposablePair).obj (G.mapComposablePair.obj Y)) ≫
      G.mapComposablePair.map ⟨adj.counit.app Y.left, adj.counit.app Y.mid, adj.counit.app Y.right,
        adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose⟩ =
      𝟙 (G.mapComposablePair.obj Y) := by
  refine LooseArrow.ComposablePair.Hom.ext' (adj.adj₀.right_triangle_components Y.left)
    (adj.adj₀.right_triangle_components Y.mid) (adj.adj₀.right_triangle_components Y.right) ?_ ?_
  · rw [PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_fstCell,
      LooseArrow.ComposablePair.id_fstCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.right_triangle_components _)
      (adj.adj₀.right_triangle_components _)).trans (heq_of_eq (adj.right_triangle_appLoose _))
  · rw [PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_sndCell,
      LooseArrow.ComposablePair.id_sndCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.right_triangle_components _)
      (adj.adj₀.right_triangle_components _)).trans (heq_of_eq (adj.right_triangle_appLoose _))

/-- The induced adjunction `F.mapComposablePair ⊣ G.mapComposablePair` on composable pairs of
loose arrows. -/
-- Exposed so `adjPair_unit_app` and `adjPair_counit_app` hold definitionally.
@[expose] def adjPair : F.mapComposablePair ⊣ G.mapComposablePair where
  unit :=
    { app X := ⟨adj.unit.app X.left, adj.unit.app X.mid, adj.unit.app X.right,
        adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose⟩
      naturality {_ _} φ := by exact adjPair_unit_nat adj φ }
  counit :=
    { app Y := ⟨adj.counit.app Y.left, adj.counit.app Y.mid, adj.counit.app Y.right,
        adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose⟩
      naturality {_ _} ψ := by exact adjPair_counit_nat adj ψ }
  left_triangle_components X := by exact adjPair_left_tri adj X
  right_triangle_components Y := by exact adjPair_right_tri adj Y

@[simp]
theorem adjPair_unit_app (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    adj.adjPair.unit.app X = ⟨adj.unit.app X.left, adj.unit.app X.mid, adj.unit.app X.right,
      adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose⟩ :=
  (rfl)

@[simp]
theorem adjPair_counit_app (Y : LooseArrow.ComposablePair.{u₂, v₂, w₂, x₂} E) :
    adj.adjPair.counit.app Y = ⟨adj.counit.app Y.left, adj.counit.app Y.mid,
      adj.counit.app Y.right, adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose⟩ :=
  (rfl)

private theorem isIso_adjPair_unit_cell {a b : D} {m : Loose a b}
    (hiso : IsIso (adj.adj₁.unit.app ⟨a, b, m⟩))
    {f : (F.toFunctor ⋙ G.toFunctor).obj a ⟶ a}
    {g : (F.toFunctor ⋙ G.toFunctor).obj b ⟶ b}
    (hl : (@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso).left = f)
    (hr : (@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso).right = g) :
    vcomp (adj.unit.appLoose m)
      ((@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso).cell.cast hl hr) rfl rfl ≍ cellId m := by
  have h := congr_arg_heq LooseArrow.Hom.cell
    (@IsIso.hom_inv_id _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso)
  rw [LooseArrow.comp_cell, LooseArrow.id_cell] at h
  refine HEq.trans ?_ h
  exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl (adj.unit_left ⟨a, b, m⟩).symm
    (adj.unit_right ⟨a, b, m⟩).symm hl.symm hr.symm (Cell.cast_heq _ _ _) (Cell.cast_heq _ _ _)
    rfl rfl _ _

private theorem isIso_adjPair_unit_cell_inv {a b : D} {m : Loose a b}
    (hiso : IsIso (adj.adj₁.unit.app ⟨a, b, m⟩))
    {f : (F.toFunctor ⋙ G.toFunctor).obj a ⟶ a}
    {g : (F.toFunctor ⋙ G.toFunctor).obj b ⟶ b}
    (hl : (@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso).left = f)
    (hr : (@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso).right = g) :
    vcomp ((@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso).cell.cast hl hr)
      (adj.unit.appLoose m) rfl rfl ≍ cellId (G.mapLoose (F.mapLoose m)) := by
  have h := congr_arg_heq LooseArrow.Hom.cell
    (@IsIso.inv_hom_id _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hiso)
  rw [LooseArrow.comp_cell, LooseArrow.id_cell] at h
  refine HEq.trans ?_ h
  exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl hl.symm hr.symm
    (adj.unit_left ⟨a, b, m⟩).symm (adj.unit_right ⟨a, b, m⟩).symm
    (Cell.cast_heq _ _ _) (Cell.cast_heq _ _ _) rfl rfl _ _

private theorem inv_adj₁_unit_left {a b : D} {m : Loose a b}
    (hl : IsIso (adj.adj₀.unit.app a)) (hm : IsIso (adj.adj₁.unit.app ⟨a, b, m⟩)) :
    (@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hm).left =
      @inv _ _ _ _ (adj.adj₀.unit.app a) hl :=
  (LooseArrow.inv_left _).trans (IsIso.inv_eq_of_hom_inv_id
    ((congrArg (· ≫ _) (adj.unit_left _)).trans (@IsIso.hom_inv_id _ _ _ _ _ hl)))

private theorem inv_adj₁_unit_right {a b : D} {m : Loose a b}
    (hr : IsIso (adj.adj₀.unit.app b)) (hm : IsIso (adj.adj₁.unit.app ⟨a, b, m⟩)) :
    (@inv _ _ _ _ (adj.adj₁.unit.app ⟨a, b, m⟩) hm).right =
      @inv _ _ _ _ (adj.adj₀.unit.app b) hr :=
  (LooseArrow.inv_right _).trans (IsIso.inv_eq_of_hom_inv_id
    ((congrArg (· ≫ _) (adj.unit_right _)).trans (@IsIso.hom_inv_id _ _ _ _ _ hr)))

/-- When `adj₀.unit` and `adj₁.unit` are isomorphisms, `adj.adjPair.unit` is an isomorphism. -/
theorem isIso_adjPair_unit [IsIso adj.adj₀.unit] [IsIso adj.adj₁.unit] :
    IsIso adj.adjPair.unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have h1 := (NatTrans.isIso_iff_isIso_app adj.adj₀.unit).mp inferInstance X.left
  have h2 := (NatTrans.isIso_iff_isIso_app adj.adj₀.unit).mp inferInstance X.mid
  have h3 := (NatTrans.isIso_iff_isIso_app adj.adj₀.unit).mp inferInstance X.right
  have h4 := (NatTrans.isIso_iff_isIso_app adj.adj₁.unit).mp inferInstance ⟨_, _, X.fstLoose⟩
  have h5 := (NatTrans.isIso_iff_isIso_app adj.adj₁.unit).mp inferInstance ⟨_, _, X.sndLoose⟩
  have hl4 := inv_adj₁_unit_left adj h1 h4
  have hr4 := inv_adj₁_unit_right adj h2 h4
  have hl5 := inv_adj₁_unit_left adj h2 h5
  have hr5 := inv_adj₁_unit_right adj h3 h5
  refine ⟨⟨⟨@inv _ _ _ _ (adj.adj₀.unit.app X.left) h1,
      @inv _ _ _ _ (adj.adj₀.unit.app X.mid) h2,
      @inv _ _ _ _ (adj.adj₀.unit.app X.right) h3,
      (@inv _ _ _ _ _ h4).cell.cast hl4 hr4, (@inv _ _ _ _ _ h5).cell.cast hl5 hr5⟩,
    LooseArrow.ComposablePair.Hom.ext' (@IsIso.hom_inv_id _ _ _ _ _ h1)
      (@IsIso.hom_inv_id _ _ _ _ _ h2) (@IsIso.hom_inv_id _ _ _ _ _ h3) ?_ ?_,
    LooseArrow.ComposablePair.Hom.ext' (@IsIso.inv_hom_id _ _ _ _ _ h1)
      (@IsIso.inv_hom_id _ _ _ _ _ h2) (@IsIso.inv_hom_id _ _ _ _ _ h3) ?_ ?_⟩⟩
  · rw [LooseArrow.ComposablePair.comp_fstCell, LooseArrow.ComposablePair.id_fstCell]
    exact isIso_adjPair_unit_cell adj h4 hl4 hr4
  · rw [LooseArrow.ComposablePair.comp_sndCell, LooseArrow.ComposablePair.id_sndCell]
    exact isIso_adjPair_unit_cell adj h5 hl5 hr5
  · rw [LooseArrow.ComposablePair.comp_fstCell, LooseArrow.ComposablePair.id_fstCell]
    exact isIso_adjPair_unit_cell_inv adj h4 hl4 hr4
  · rw [LooseArrow.ComposablePair.comp_sndCell, LooseArrow.ComposablePair.id_sndCell]
    exact isIso_adjPair_unit_cell_inv adj h5 hl5 hr5

private theorem adjTriple_unit_nat {X Y : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    φ ≫ (⟨adj.unit.app Y.obj₀, adj.unit.app Y.obj₁, adj.unit.app Y.obj₂, adj.unit.app Y.obj₃,
        adj.unit.appLoose Y.fstLoose, adj.unit.appLoose Y.sndLoose,
        adj.unit.appLoose Y.thdLoose⟩ :
        Y ⟶ (F.mapComposableTriple ⋙ G.mapComposableTriple).obj Y) =
      (⟨adj.unit.app X.obj₀, adj.unit.app X.obj₁, adj.unit.app X.obj₂, adj.unit.app X.obj₃,
        adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose,
        adj.unit.appLoose X.thdLoose⟩ :
        X ⟶ (F.mapComposableTriple ⋙ G.mapComposableTriple).obj X) ≫
        (F.mapComposableTriple ⋙ G.mapComposableTriple).map φ := by
  refine LooseArrow.ComposableTriple.Hom.ext' (adj.adj₀.unit.naturality φ.f₀)
    (adj.adj₀.unit.naturality φ.f₁) (adj.adj₀.unit.naturality φ.f₂)
    (adj.adj₀.unit.naturality φ.f₃) ?_ ?_ ?_
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposableTriple_map,
      PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_fstCell,
      LooseArrow.ComposableTriple.comp_fstCell]
    have h := adj.unit.naturality_cell φ.fstCell
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposableTriple_map,
      PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_sndCell,
      LooseArrow.ComposableTriple.comp_sndCell]
    have h := adj.unit.naturality_cell φ.sndCell
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposableTriple_map,
      PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_thdCell,
      LooseArrow.ComposableTriple.comp_thdCell]
    have h := adj.unit.naturality_cell φ.thdCell
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)

private theorem adjTriple_counit_nat {X Y : LooseArrow.ComposableTriple.{u₂, v₂, w₂, x₂} E}
    (ψ : X ⟶ Y) :
    (G.mapComposableTriple ⋙ F.mapComposableTriple).map ψ ≫
        ⟨adj.counit.app Y.obj₀, adj.counit.app Y.obj₁, adj.counit.app Y.obj₂,
          adj.counit.app Y.obj₃, adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose,
          adj.counit.appLoose Y.thdLoose⟩ =
      (⟨adj.counit.app X.obj₀, adj.counit.app X.obj₁, adj.counit.app X.obj₂,
          adj.counit.app X.obj₃, adj.counit.appLoose X.fstLoose, adj.counit.appLoose X.sndLoose,
          adj.counit.appLoose X.thdLoose⟩ :
          (G.mapComposableTriple ⋙ F.mapComposableTriple).obj X ⟶ X) ≫ ψ := by
  refine LooseArrow.ComposableTriple.Hom.ext' (adj.adj₀.counit.naturality ψ.f₀)
    (adj.adj₀.counit.naturality ψ.f₁) (adj.adj₀.counit.naturality ψ.f₂)
    (adj.adj₀.counit.naturality ψ.f₃) ?_ ?_ ?_
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposableTriple_map,
      PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_fstCell,
      LooseArrow.ComposableTriple.comp_fstCell]
    have h := adj.counit.naturality_cell ψ.fstCell
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposableTriple_map,
      PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_sndCell,
      LooseArrow.ComposableTriple.comp_sndCell]
    have h := adj.counit.naturality_cell ψ.sndCell
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)
  · rw [Functor.comp_map, PrelaxDoubleFunctor.mapComposableTriple_map,
      PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_thdCell,
      LooseArrow.ComposableTriple.comp_thdCell]
    have h := adj.counit.naturality_cell ψ.thdCell
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell] at h
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl _ _).trans (heq_of_eq h)

private theorem adjTriple_left_tri (X : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    F.mapComposableTriple.map (⟨adj.unit.app X.obj₀, adj.unit.app X.obj₁, adj.unit.app X.obj₂,
        adj.unit.app X.obj₃, adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose,
        adj.unit.appLoose X.thdLoose⟩ :
        X ⟶ (F.mapComposableTriple ⋙ G.mapComposableTriple).obj X) ≫
      (⟨adj.counit.app (F.obj X.obj₀), adj.counit.app (F.obj X.obj₁),
        adj.counit.app (F.obj X.obj₂), adj.counit.app (F.obj X.obj₃),
        adj.counit.appLoose (F.mapLoose X.fstLoose), adj.counit.appLoose (F.mapLoose X.sndLoose),
        adj.counit.appLoose (F.mapLoose X.thdLoose)⟩ :
        (G.mapComposableTriple ⋙ F.mapComposableTriple).obj (F.mapComposableTriple.obj X) ⟶
          F.mapComposableTriple.obj X) = 𝟙 (F.mapComposableTriple.obj X) := by
  refine LooseArrow.ComposableTriple.Hom.ext' (adj.adj₀.left_triangle_components X.obj₀)
    (adj.adj₀.left_triangle_components X.obj₁) (adj.adj₀.left_triangle_components X.obj₂)
    (adj.adj₀.left_triangle_components X.obj₃) ?_ ?_ ?_
  · rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_fstCell,
      LooseArrow.ComposableTriple.id_fstCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.left_triangle_components _)
      (adj.adj₀.left_triangle_components _)).trans (heq_of_eq (adj.left_triangle_appLoose _))
  · rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_sndCell,
      LooseArrow.ComposableTriple.id_sndCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.left_triangle_components _)
      (adj.adj₀.left_triangle_components _)).trans (heq_of_eq (adj.left_triangle_appLoose _))
  · rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_thdCell,
      LooseArrow.ComposableTriple.id_thdCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.left_triangle_components _)
      (adj.adj₀.left_triangle_components _)).trans (heq_of_eq (adj.left_triangle_appLoose _))

private theorem adjTriple_right_tri (Y : LooseArrow.ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (⟨adj.unit.app (G.obj Y.obj₀), adj.unit.app (G.obj Y.obj₁), adj.unit.app (G.obj Y.obj₂),
        adj.unit.app (G.obj Y.obj₃), adj.unit.appLoose (G.mapLoose Y.fstLoose),
        adj.unit.appLoose (G.mapLoose Y.sndLoose), adj.unit.appLoose (G.mapLoose Y.thdLoose)⟩ :
        G.mapComposableTriple.obj Y ⟶
          (F.mapComposableTriple ⋙ G.mapComposableTriple).obj (G.mapComposableTriple.obj Y)) ≫
      G.mapComposableTriple.map ⟨adj.counit.app Y.obj₀, adj.counit.app Y.obj₁,
        adj.counit.app Y.obj₂, adj.counit.app Y.obj₃, adj.counit.appLoose Y.fstLoose,
        adj.counit.appLoose Y.sndLoose, adj.counit.appLoose Y.thdLoose⟩ =
      𝟙 (G.mapComposableTriple.obj Y) := by
  refine LooseArrow.ComposableTriple.Hom.ext' (adj.adj₀.right_triangle_components Y.obj₀)
    (adj.adj₀.right_triangle_components Y.obj₁) (adj.adj₀.right_triangle_components Y.obj₂)
    (adj.adj₀.right_triangle_components Y.obj₃) ?_ ?_ ?_
  · rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_fstCell,
      LooseArrow.ComposableTriple.id_fstCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.right_triangle_components _)
      (adj.adj₀.right_triangle_components _)).trans (heq_of_eq (adj.right_triangle_appLoose _))
  · rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_sndCell,
      LooseArrow.ComposableTriple.id_sndCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.right_triangle_components _)
      (adj.adj₀.right_triangle_components _)).trans (heq_of_eq (adj.right_triangle_appLoose _))
  · rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_thdCell,
      LooseArrow.ComposableTriple.id_thdCell]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (adj.adj₀.right_triangle_components _)
      (adj.adj₀.right_triangle_components _)).trans (heq_of_eq (adj.right_triangle_appLoose _))

/-- The induced adjunction on composable triples of loose arrows. -/
@[expose] def adjTriple : F.mapComposableTriple ⊣ G.mapComposableTriple where
  unit :=
    { app X := ⟨adj.unit.app X.obj₀, adj.unit.app X.obj₁, adj.unit.app X.obj₂,
        adj.unit.app X.obj₃, adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose,
        adj.unit.appLoose X.thdLoose⟩
      naturality {_ _} φ := by exact adjTriple_unit_nat adj φ }
  counit :=
    { app Y := ⟨adj.counit.app Y.obj₀, adj.counit.app Y.obj₁, adj.counit.app Y.obj₂,
        adj.counit.app Y.obj₃, adj.counit.appLoose Y.fstLoose, adj.counit.appLoose Y.sndLoose,
        adj.counit.appLoose Y.thdLoose⟩
      naturality {_ _} ψ := by exact adjTriple_counit_nat adj ψ }
  left_triangle_components X := by exact adjTriple_left_tri adj X
  right_triangle_components Y := by exact adjTriple_right_tri adj Y

@[simp]
theorem adjTriple_unit_app (X : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    adj.adjTriple.unit.app X = ⟨adj.unit.app X.obj₀, adj.unit.app X.obj₁, adj.unit.app X.obj₂,
      adj.unit.app X.obj₃, adj.unit.appLoose X.fstLoose, adj.unit.appLoose X.sndLoose,
      adj.unit.appLoose X.thdLoose⟩ :=
  (rfl)

@[simp]
theorem adjTriple_counit_app (Y : LooseArrow.ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    adj.adjTriple.counit.app Y = ⟨adj.counit.app Y.obj₀, adj.counit.app Y.obj₁,
      adj.counit.app Y.obj₂, adj.counit.app Y.obj₃, adj.counit.appLoose Y.fstLoose,
      adj.counit.appLoose Y.sndLoose, adj.counit.appLoose Y.thdLoose⟩ :=
  (rfl)

end Composable

section IsIso

variable {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D} (adj : PrelaxAdjunction F G)

/-- When the loose-arrow unit of a prelax adjunction is an isomorphism, the packaged prelax
tight transformation unit is also an isomorphism. -/
theorem isIso_unit_of_isIso_adj₁ [h : IsIso adj.adj₁.unit] : IsIso adj.unit := by
  rw [← PrelaxTightTrans.isIso_toLooseArrowNatTrans_iff, unit_toLooseArrowNatTrans]
  exact h

/-- When the loose-arrow counit of a prelax adjunction is an isomorphism, the packaged prelax
tight transformation counit is also an isomorphism. -/
theorem isIso_counit_of_isIso_adj₁ [h : IsIso adj.adj₁.counit] : IsIso adj.counit := by
  rw [← PrelaxTightTrans.isIso_toLooseArrowNatTrans_iff, counit_toLooseArrowNatTrans]
  exact h

/-- When the loose-arrow unit of a prelax adjunction is an isomorphism, so is the tight unit. -/
theorem isIso_adj₀_unit_of_isIso_adj₁ [IsIso adj.adj₁.unit] : IsIso adj.adj₀.unit := by
  have : IsIso adj.unit := adj.isIso_unit_of_isIso_adj₁
  exact PrelaxTightTrans.isIso_toNatTrans adj.unit

/-- When the loose-arrow counit of a prelax adjunction is an isomorphism, so is the tight
counit. -/
theorem isIso_adj₀_counit_of_isIso_adj₁ [IsIso adj.adj₁.counit] : IsIso adj.adj₀.counit := by
  have : IsIso adj.counit := adj.isIso_counit_of_isIso_adj₁
  exact PrelaxTightTrans.isIso_toNatTrans adj.counit

/-- When the loose-arrow unit of a prelax adjunction is an isomorphism, so is the unit on
composable pairs. -/
theorem isIso_adjPair_unit_of_isIso_adj₁ [IsIso adj.adj₁.unit] : IsIso adj.adjPair.unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have hunit : IsIso adj.unit := adj.isIso_unit_of_isIso_adj₁
  let v : F.comp G ⟶ PrelaxDoubleFunctor.id D := @CategoryTheory.inv _ _ _ _ adj.unit hunit
  have hv₁ : adj.unit ≫ v = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ adj.unit hunit
  have hv₂ : v ≫ adj.unit = 𝟙 _ := @IsIso.inv_hom_id _ _ _ _ adj.unit hunit
  refine ⟨⟨⟨v.app X.left, v.app X.mid, v.app X.right,
      v.appLoose X.fstLoose, v.appLoose X.sndLoose⟩, ?_, ?_⟩⟩
  · refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
    · exact congrArg (fun (τ : PrelaxDoubleFunctor.id D ⟶ PrelaxDoubleFunctor.id D) =>
        τ.app X.left) hv₁
    · exact congrArg (fun (τ : PrelaxDoubleFunctor.id D ⟶ PrelaxDoubleFunctor.id D) =>
        τ.app X.mid) hv₁
    · exact congrArg (fun (τ : PrelaxDoubleFunctor.id D ⟶ PrelaxDoubleFunctor.id D) =>
        τ.app X.right) hv₁
    · exact (congr_arg_heq (fun (τ : PrelaxDoubleFunctor.id D ⟶ PrelaxDoubleFunctor.id D) =>
        τ.appLoose X.fstLoose) hv₁)
    · exact (congr_arg_heq (fun (τ : PrelaxDoubleFunctor.id D ⟶ PrelaxDoubleFunctor.id D) =>
        τ.appLoose X.sndLoose) hv₁)
  · refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
    · exact congrArg (fun (τ : F.comp G ⟶ F.comp G) => τ.app X.left) hv₂
    · exact congrArg (fun (τ : F.comp G ⟶ F.comp G) => τ.app X.mid) hv₂
    · exact congrArg (fun (τ : F.comp G ⟶ F.comp G) => τ.app X.right) hv₂
    · exact (congr_arg_heq (fun (τ : F.comp G ⟶ F.comp G) =>
        τ.appLoose X.fstLoose) hv₂)
    · exact (congr_arg_heq (fun (τ : F.comp G ⟶ F.comp G) =>
        τ.appLoose X.sndLoose) hv₂)

/-- When the loose-arrow counit of a prelax adjunction is an isomorphism, so is the counit on
composable pairs. -/
theorem isIso_adjPair_counit_of_isIso_adj₁ [IsIso adj.adj₁.counit] : IsIso adj.adjPair.counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  have hcounit : IsIso adj.counit := adj.isIso_counit_of_isIso_adj₁
  let v : PrelaxDoubleFunctor.id E ⟶ G.comp F := @CategoryTheory.inv _ _ _ _ adj.counit hcounit
  have hv₁ : adj.counit ≫ v = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ adj.counit hcounit
  have hv₂ : v ≫ adj.counit = 𝟙 _ := @IsIso.inv_hom_id _ _ _ _ adj.counit hcounit
  refine ⟨⟨⟨v.app Y.left, v.app Y.mid, v.app Y.right,
      v.appLoose Y.fstLoose, v.appLoose Y.sndLoose⟩, ?_, ?_⟩⟩
  · refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
    · exact congrArg (fun (τ : G.comp F ⟶ G.comp F) => τ.app Y.left) hv₁
    · exact congrArg (fun (τ : G.comp F ⟶ G.comp F) => τ.app Y.mid) hv₁
    · exact congrArg (fun (τ : G.comp F ⟶ G.comp F) => τ.app Y.right) hv₁
    · exact (congr_arg_heq (fun (τ : G.comp F ⟶ G.comp F) =>
        τ.appLoose Y.fstLoose) hv₁)
    · exact (congr_arg_heq (fun (τ : G.comp F ⟶ G.comp F) =>
        τ.appLoose Y.sndLoose) hv₁)
  · refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
    · exact congrArg (fun (τ : PrelaxDoubleFunctor.id E ⟶ PrelaxDoubleFunctor.id E) =>
        τ.app Y.left) hv₂
    · exact congrArg (fun (τ : PrelaxDoubleFunctor.id E ⟶ PrelaxDoubleFunctor.id E) =>
        τ.app Y.mid) hv₂
    · exact congrArg (fun (τ : PrelaxDoubleFunctor.id E ⟶ PrelaxDoubleFunctor.id E) =>
        τ.app Y.right) hv₂
    · exact (congr_arg_heq (fun (τ : PrelaxDoubleFunctor.id E ⟶ PrelaxDoubleFunctor.id E) =>
        τ.appLoose Y.fstLoose) hv₂)
    · exact (congr_arg_heq (fun (τ : PrelaxDoubleFunctor.id E ⟶ PrelaxDoubleFunctor.id E) =>
        τ.appLoose Y.sndLoose) hv₂)

end IsIso

end PrelaxAdjunction

end

end TauCeti
