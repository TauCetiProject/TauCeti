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
* `TauCeti.PrelaxAdjunction.ofCompEqId`: the canonical prelax adjunction induced by strictly
  inverse prelax double functors, with equality natural transformations as unit and counit.
* `TauCeti.PrelaxAdjunction.adjPair` and `TauCeti.PrelaxAdjunction.adjTriple`: induced adjunctions
  on composable pairs and composable triples of loose arrows.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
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
  adj₁_unit_app_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left = adj₀.unit.app X.src
  /-- Right frame compatibility for the unit. -/
  adj₁_unit_app_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right = adj₀.unit.app X.tgt
  /-- Left frame compatibility for the counit. -/
  adj₁_counit_app_left : ∀ Y : LooseArrow E, (adj₁.counit.app Y).left = adj₀.counit.app Y.src
  /-- Right frame compatibility for the counit. -/
  adj₁_counit_app_right : ∀ Y : LooseArrow E, (adj₁.counit.app Y).right = adj₀.counit.app Y.tgt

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
    (adj.adj₁.unit.app ⟨a, b, m⟩).cell.cast
      (adj.adj₁_unit_app_left ⟨a, b, m⟩) (adj.adj₁_unit_app_right ⟨a, b, m⟩)
  naturality_cell {a b c d m n f g} α := by
    let φ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩ := ⟨f, g, α⟩
    have h := adj.adj₁.unit.naturality φ
    simp only [Functor.id_map, Functor.comp_map, PrelaxDoubleFunctor.mapLooseArrow_map] at h
    rw [PrelaxDoubleFunctor.id_mapCell, PrelaxDoubleFunctor.comp_mapCell]
    exact eq_of_heq <| LooseArrow.Hom.vcomp_heq_of_comp_eq h
      rfl rfl HEq.rfl
      (adj.adj₁_unit_app_left ⟨c, d, n⟩) (adj.adj₁_unit_app_right ⟨c, d, n⟩)
      (Cell.cast_heq _ _ _).symm
      (adj.adj₁_unit_app_left ⟨a, b, m⟩) (adj.adj₁_unit_app_right ⟨a, b, m⟩)
      (Cell.cast_heq _ _ _).symm
      rfl rfl HEq.rfl
      (adj.adj₀.unit.naturality f) (adj.adj₀.unit.naturality g) rfl rfl

@[simp]
theorem unit_toNatTrans : adj.unit.toNatTrans = adj.adj₀.unit :=
  (rfl)

theorem unit_app (a : D) : adj.unit.app a = adj.adj₀.unit.app a :=
  (rfl)

@[simp]
theorem unit_appLoose {a b : D} (m : Loose a b) :
    adj.unit.appLoose m =
      (adj.adj₁.unit.app ⟨a, b, m⟩).cell.cast
        (adj.adj₁_unit_app_left ⟨a, b, m⟩) (adj.adj₁_unit_app_right ⟨a, b, m⟩) :=
  (rfl)

@[simp]
theorem unit_toLooseArrowNatTrans :
    adj.unit.toLooseArrowNatTrans = adj.adj₁.unit := by
  apply NatTrans.ext
  funext X
  rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact LooseArrow.Hom.ext' (adj.adj₁_unit_app_left X).symm (adj.adj₁_unit_app_right X).symm
    (Cell.cast_heq _ _ _)

/-- The counit of a prelax adjunction, as a prelax tight transformation. -/
-- Exposed so `adj.counit.app` reduces in the dependent `Cell` types of `counit_appLoose` and
-- `left_triangle_appLoose`/`right_triangle_appLoose`.
@[expose] def counit : G.comp F ⟶ PrelaxDoubleFunctor.id E where
  __ := adj.adj₀.counit
  appLoose {c d} n :=
    (adj.adj₁.counit.app ⟨c, d, n⟩).cell.cast
      (adj.adj₁_counit_app_left ⟨c, d, n⟩) (adj.adj₁_counit_app_right ⟨c, d, n⟩)
  naturality_cell {a b c d m n f g} α := by
    let ψ : (⟨a, b, m⟩ : LooseArrow E) ⟶ ⟨c, d, n⟩ := ⟨f, g, α⟩
    have h := adj.adj₁.counit.naturality ψ
    simp only [Functor.id_map, Functor.comp_map, PrelaxDoubleFunctor.mapLooseArrow_map] at h
    rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell]
    exact eq_of_heq <| LooseArrow.Hom.vcomp_heq_of_comp_eq h
      rfl rfl HEq.rfl
      (adj.adj₁_counit_app_left ⟨c, d, n⟩) (adj.adj₁_counit_app_right ⟨c, d, n⟩)
      (Cell.cast_heq _ _ _).symm
      (adj.adj₁_counit_app_left ⟨a, b, m⟩) (adj.adj₁_counit_app_right ⟨a, b, m⟩)
      (Cell.cast_heq _ _ _).symm
      rfl rfl HEq.rfl
      (adj.adj₀.counit.naturality f) (adj.adj₀.counit.naturality g) rfl rfl

@[simp]
theorem counit_toNatTrans : adj.counit.toNatTrans = adj.adj₀.counit :=
  (rfl)

theorem counit_app (b : E) : adj.counit.app b = adj.adj₀.counit.app b :=
  (rfl)

@[simp]
theorem counit_appLoose {c d : E} (n : Loose c d) :
    adj.counit.appLoose n =
      (adj.adj₁.counit.app ⟨c, d, n⟩).cell.cast
        (adj.adj₁_counit_app_left ⟨c, d, n⟩) (adj.adj₁_counit_app_right ⟨c, d, n⟩) :=
  (rfl)

@[simp]
theorem counit_toLooseArrowNatTrans :
    adj.counit.toLooseArrowNatTrans = adj.adj₁.counit := by
  apply NatTrans.ext
  funext Y
  rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact LooseArrow.Hom.ext' (adj.adj₁_counit_app_left Y).symm (adj.adj₁_counit_app_right Y).symm
    (Cell.cast_heq _ _ _)

/-- The left triangle identity on a loose arrow `m : Loose a b` expressed in terms of
`adj.unit.appLoose` and `adj.counit.appLoose`. -/
theorem left_triangle_appLoose {a b : D} (m : Loose a b) :
    vcomp (F.mapCell (adj.unit.appLoose m)) (adj.counit.appLoose (F.mapLoose m))
      (adj.adj₀.left_triangle_components a) (adj.adj₀.left_triangle_components b) =
      cellId (F.mapLoose m) := by
  have h := adj.adj₁.left_triangle_components ⟨a, b, m⟩
  rw [← adj.unit_toLooseArrowNatTrans, ← adj.counit_toLooseArrowNatTrans] at h
  simp only [PrelaxTightTrans.toLooseArrowNatTrans_app] at h
  exact LooseArrow.vcomp_cell_eq_id_of_comp_eq_id _ _ h

/-- The right triangle identity on a loose arrow `n : Loose c d` expressed in terms of
`adj.unit.appLoose` and `adj.counit.appLoose`. -/
theorem right_triangle_appLoose {c d : E} (n : Loose c d) :
    vcomp (adj.unit.appLoose (G.mapLoose n)) (G.mapCell (adj.counit.appLoose n))
      (adj.adj₀.right_triangle_components c) (adj.adj₀.right_triangle_components d) =
      cellId (G.mapLoose n) := by
  have h := adj.adj₁.right_triangle_components ⟨c, d, n⟩
  rw [← adj.unit_toLooseArrowNatTrans, ← adj.counit_toLooseArrowNatTrans] at h
  simp only [PrelaxTightTrans.toLooseArrowNatTrans_app] at h
  exact LooseArrow.vcomp_cell_eq_id_of_comp_eq_id _ _ h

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
        rw [PrelaxDoubleFunctor.mapLooseArrow_map, PrelaxTightTrans.toLooseArrowNatTrans_app,
          PrelaxTightTrans.toLooseArrowNatTrans_app]
        exact (LooseArrow.mk_comp_mk_eq_mk_iff (hleft₀ X.src) (hleft₀ X.tgt)).2 (hleft₁ X.loose)
      right_triangle_components Y := by
        rw [PrelaxDoubleFunctor.mapLooseArrow_map, PrelaxTightTrans.toLooseArrowNatTrans_app,
          PrelaxTightTrans.toLooseArrowNatTrans_app]
        exact (LooseArrow.mk_comp_mk_eq_mk_iff (hright₀ Y.src) (hright₀ Y.tgt)).2
          (hright₁ Y.loose) }
  adj₁_unit_app_left _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  adj₁_unit_app_right _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  adj₁_counit_app_left _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]
  adj₁_counit_app_right _ := by rw [PrelaxTightTrans.toLooseArrowNatTrans_app]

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

/-- Reconstructing a prelax adjunction from its unit, counit, and triangle identities recovers
that adjunction. -/
@[simp]
theorem ofPrelaxTightTrans_self {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D}
    (adj : PrelaxAdjunction F G) :
    ofPrelaxTightTrans F G adj.unit adj.counit adj.adj₀.left_triangle_components
      adj.adj₀.right_triangle_components adj.left_triangle_appLoose adj.right_triangle_appLoose =
        adj := by
  apply ext <;> apply Adjunction.ext
  · exact (ofPrelaxTightTrans_adj₀_unit F G _ _ _ _ _ _).trans adj.unit_toNatTrans
  · exact (ofPrelaxTightTrans_adj₁_unit F G _ _ _ _ _ _).trans adj.unit_toLooseArrowNatTrans

section OfLooseArrow

private theorem ofLooseArrowLeft_unit_app_aux (G : PrelaxDoubleFunctor E D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₁ : F₁ ⊣ G.mapLooseArrow) (X : LooseArrow D) :
    (adj₁.ofNatIsoLeft (eqToIso
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt).symm)).unit.app X =
      adj₁.unit.app X ≫ G.mapLooseArrow.map (eqToHom (Functor.congr_obj
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt).symm X)) := by
  simp [Adjunction.ofNatIsoLeft]

private theorem ofLooseArrowRight_counit_app_aux (F : PrelaxDoubleFunctor D E) (G₀ : E ⥤ D)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D)
    (hsrc : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (htgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (adj₁ : F.mapLooseArrow ⊣ G₁) (Y : LooseArrow E) :
    (adj₁.ofNatIsoRight (eqToIso
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow G₀ G₁ hsrc htgt).symm)).counit.app Y =
      F.mapLooseArrow.map (eqToHom (Functor.congr_obj
        (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow G₀ G₁ hsrc htgt) Y)) ≫
        adj₁.counit.app Y := by
  simp [Adjunction.ofNatIsoRight]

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
      rw [ofLooseArrowLeft_unit_app_aux, LooseArrow.comp_left,
        PrelaxDoubleFunctor.mapLooseArrow_map]
      simp only [LooseArrow.eqToHom_left, eqToHom_map]
      exact (comp_eqToHom_heq (adj₁.unit.app X).left _).trans (hunit_left X)
  let hunit_right' (X : LooseArrow D) : (adj₁'.unit.app X).right = adj₀.unit.app X.tgt :=
    eq_of_heq <| by
      rw [ofLooseArrowLeft_unit_app_aux, LooseArrow.comp_right,
        PrelaxDoubleFunctor.mapLooseArrow_map]
      simp only [LooseArrow.eqToHom_right, eqToHom_map]
      exact (comp_eqToHom_heq (adj₁.unit.app X).right _).trans (hunit_right X)
  { adj₀ := adj₀
    adj₁ := adj₁'
    adj₁_unit_app_left := hunit_left'
    adj₁_unit_app_right := hunit_right'
    adj₁_counit_app_left Y := by
      have h : adj₀.unit.app (G.obj Y.src) ≫ G.map (adj₁'.counit.app Y).left =
          𝟙 (G.obj Y.src) := by
        have h' := congrArg LooseArrow.Hom.left (adj₁'.right_triangle_components Y)
        rw [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_left,
          hunit_left' (G.mapLooseArrow.obj Y)] at h'
        exact h'
      have h' := (adj₀.unit_comp_map_eq_iff (A := G.obj Y.src) (B := Y.src)
        (adj₁'.counit.app Y).left (𝟙 (G.obj Y.src))).mp h
      rw [F₀.map_id, Category.id_comp] at h'
      exact h'
    adj₁_counit_app_right Y := by
      have h : adj₀.unit.app (G.obj Y.tgt) ≫ G.map (adj₁'.counit.app Y).right =
          𝟙 (G.obj Y.tgt) := by
        have h' := congrArg LooseArrow.Hom.right (adj₁'.right_triangle_components Y)
        rw [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_right,
          hunit_right' (G.mapLooseArrow.obj Y)] at h'
        exact h'
      have h' := (adj₀.unit_comp_map_eq_iff (A := G.obj Y.tgt) (B := Y.tgt)
        (adj₁'.counit.app Y).right (𝟙 (G.obj Y.tgt))).mp h
      rw [F₀.map_id, Category.id_comp] at h'
      exact h' }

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
  rw [ofLooseArrowLeft_adj₁]
  exact ofLooseArrowLeft_unit_app_aux G F₀ F₁ hsrc htgt adj₁ X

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
      rw [ofLooseArrowRight_counit_app_aux, LooseArrow.comp_left,
        PrelaxDoubleFunctor.mapLooseArrow_map]
      simp only [LooseArrow.eqToHom_left, eqToHom_map]
      exact (eqToHom_comp_heq (adj₁.counit.app Y).left _).trans (hcounit_left Y)
  let hcounit_right' (Y : LooseArrow E) : (adj₁'.counit.app Y).right = adj₀.counit.app Y.tgt :=
    eq_of_heq <| by
      rw [ofLooseArrowRight_counit_app_aux, LooseArrow.comp_right,
        PrelaxDoubleFunctor.mapLooseArrow_map]
      simp only [LooseArrow.eqToHom_right, eqToHom_map]
      exact (eqToHom_comp_heq (adj₁.counit.app Y).right _).trans (hcounit_right Y)
  { adj₀ := adj₀
    adj₁ := adj₁'
    adj₁_unit_app_left X := by
      have h := congrArg LooseArrow.Hom.left (adj₁'.left_triangle_components X)
      rw [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_left,
        hcounit_left' (F.mapLooseArrow.obj X)] at h
      dsimp only [PrelaxDoubleFunctor.mapLooseArrow_obj, Functor.id_obj] at h
      have h' := (adj₀.eq_unit_comp_map_iff (𝟙 (F.obj X.src)) (adj₁'.unit.app X).left).mpr h
      rwa [G₀.map_id, Category.comp_id] at h'
    adj₁_unit_app_right X := by
      have h := congrArg LooseArrow.Hom.right (adj₁'.left_triangle_components X)
      rw [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.id_right,
        hcounit_right' (F.mapLooseArrow.obj X)] at h
      dsimp only [PrelaxDoubleFunctor.mapLooseArrow_obj, Functor.id_obj] at h
      have h' := (adj₀.eq_unit_comp_map_iff (𝟙 (F.obj X.tgt)) (adj₁'.unit.app X).right).mpr h
      rwa [G₀.map_id, Category.comp_id] at h'
    adj₁_counit_app_left := hcounit_left'
    adj₁_counit_app_right := hcounit_right' }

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
  rw [ofLooseArrowRight_adj₁]
  exact ofLooseArrowRight_counit_app_aux F G₀ G₁ hsrc htgt adj₁ Y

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

private theorem composablePair_comp_eq_id_of_eq {X Y : LooseArrow.ComposablePair D}
    {φ : X ⟶ Y} {ψ : Y ⟶ X}
    {fl : X.left ⟶ Y.left} {fm : X.mid ⟶ Y.mid} {fr : X.right ⟶ Y.right}
    {gl : Y.left ⟶ X.left} {gm : Y.mid ⟶ X.mid} {gr : Y.right ⟶ X.right}
    {c₁ : Cell X.fstLoose Y.fstLoose fl fm} {c₂ : Cell X.sndLoose Y.sndLoose fm fr}
    {d₁ : Cell Y.fstLoose X.fstLoose gl gm} {d₂ : Cell Y.sndLoose X.sndLoose gm gr}
    (hφ : φ = ⟨fl, fm, fr, c₁, c₂⟩) (hψ : ψ = ⟨gl, gm, gr, d₁, d₂⟩)
    (hl : fl ≫ gl = 𝟙 X.left) (hm : fm ≫ gm = 𝟙 X.mid) (hr : fr ≫ gr = 𝟙 X.right)
    (hf : vcomp c₁ d₁ rfl rfl ≍ cellId X.fstLoose)
    (hs : vcomp c₂ d₂ rfl rfl ≍ cellId X.sndLoose) :
    φ ≫ ψ = 𝟙 X := by
  subst hφ hψ
  exact LooseArrow.ComposablePair.Hom.ext' hl hm hr hf hs

/-- The induced adjunction `F.mapComposablePair ⊣ G.mapComposablePair` on composable pairs of
loose arrows. -/
def adjPair : F.mapComposablePair ⊣ G.mapComposablePair where
  unit := adj.unit.toComposablePairNatTrans
  counit := adj.counit.toComposablePairNatTrans
  left_triangle_components X :=
    composablePair_comp_eq_id_of_eq
      ((congrArg F.mapComposablePair.map
        (PrelaxTightTrans.toComposablePairNatTrans_app adj.unit X)).trans
        (PrelaxDoubleFunctor.mapComposablePair_map F _))
      (PrelaxTightTrans.toComposablePairNatTrans_app adj.counit (F.mapComposablePair.obj X))
      (adj.adj₀.left_triangle_components X.left) (adj.adj₀.left_triangle_components X.mid)
      (adj.adj₀.left_triangle_components X.right)
      (left_triangle_vcomp_heq adj X.fstLoose) (left_triangle_vcomp_heq adj X.sndLoose)
  right_triangle_components Y :=
    composablePair_comp_eq_id_of_eq
      (PrelaxTightTrans.toComposablePairNatTrans_app adj.unit (G.mapComposablePair.obj Y))
      ((congrArg G.mapComposablePair.map
        (PrelaxTightTrans.toComposablePairNatTrans_app adj.counit Y)).trans
        (PrelaxDoubleFunctor.mapComposablePair_map G _))
      (adj.adj₀.right_triangle_components Y.left) (adj.adj₀.right_triangle_components Y.mid)
      (adj.adj₀.right_triangle_components Y.right)
      (right_triangle_vcomp_heq adj Y.fstLoose) (right_triangle_vcomp_heq adj Y.sndLoose)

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

private theorem composableTriple_comp_eq_id_of_eq {X Y : LooseArrow.ComposableTriple D}
    {φ : X ⟶ Y} {ψ : Y ⟶ X}
    {f₀ : X.obj₀ ⟶ Y.obj₀} {f₁ : X.obj₁ ⟶ Y.obj₁}
    {f₂ : X.obj₂ ⟶ Y.obj₂} {f₃ : X.obj₃ ⟶ Y.obj₃}
    {g₀ : Y.obj₀ ⟶ X.obj₀} {g₁ : Y.obj₁ ⟶ X.obj₁}
    {g₂ : Y.obj₂ ⟶ X.obj₂} {g₃ : Y.obj₃ ⟶ X.obj₃}
    {c₁ : Cell X.fstLoose Y.fstLoose f₀ f₁} {c₂ : Cell X.sndLoose Y.sndLoose f₁ f₂}
    {c₃ : Cell X.thdLoose Y.thdLoose f₂ f₃}
    {d₁ : Cell Y.fstLoose X.fstLoose g₀ g₁} {d₂ : Cell Y.sndLoose X.sndLoose g₁ g₂}
    {d₃ : Cell Y.thdLoose X.thdLoose g₂ g₃}
    (hφ : φ = ⟨f₀, f₁, f₂, f₃, c₁, c₂, c₃⟩) (hψ : ψ = ⟨g₀, g₁, g₂, g₃, d₁, d₂, d₃⟩)
    (h₀ : f₀ ≫ g₀ = 𝟙 X.obj₀) (h₁ : f₁ ≫ g₁ = 𝟙 X.obj₁)
    (h₂ : f₂ ≫ g₂ = 𝟙 X.obj₂) (h₃ : f₃ ≫ g₃ = 𝟙 X.obj₃)
    (hf : vcomp c₁ d₁ rfl rfl ≍ cellId X.fstLoose)
    (hs : vcomp c₂ d₂ rfl rfl ≍ cellId X.sndLoose)
    (ht : vcomp c₃ d₃ rfl rfl ≍ cellId X.thdLoose) :
    φ ≫ ψ = 𝟙 X := by
  subst hφ hψ
  exact LooseArrow.ComposableTriple.Hom.ext' h₀ h₁ h₂ h₃ hf hs ht

/-- The induced adjunction on composable triples of loose arrows. -/
def adjTriple : F.mapComposableTriple ⊣ G.mapComposableTriple where
  unit := adj.unit.toComposableTripleNatTrans
  counit := adj.counit.toComposableTripleNatTrans
  left_triangle_components X :=
    composableTriple_comp_eq_id_of_eq
      ((congrArg F.mapComposableTriple.map
        (PrelaxTightTrans.toComposableTripleNatTrans_app adj.unit X)).trans
        (PrelaxDoubleFunctor.mapComposableTriple_map F _))
      (PrelaxTightTrans.toComposableTripleNatTrans_app adj.counit (F.mapComposableTriple.obj X))
      (adj.adj₀.left_triangle_components X.obj₀) (adj.adj₀.left_triangle_components X.obj₁)
      (adj.adj₀.left_triangle_components X.obj₂) (adj.adj₀.left_triangle_components X.obj₃)
      (left_triangle_vcomp_heq adj X.fstLoose) (left_triangle_vcomp_heq adj X.sndLoose)
      (left_triangle_vcomp_heq adj X.thdLoose)
  right_triangle_components Y :=
    composableTriple_comp_eq_id_of_eq
      (PrelaxTightTrans.toComposableTripleNatTrans_app adj.unit (G.mapComposableTriple.obj Y))
      ((congrArg G.mapComposableTriple.map
        (PrelaxTightTrans.toComposableTripleNatTrans_app adj.counit Y)).trans
        (PrelaxDoubleFunctor.mapComposableTriple_map G _))
      (adj.adj₀.right_triangle_components Y.obj₀) (adj.adj₀.right_triangle_components Y.obj₁)
      (adj.adj₀.right_triangle_components Y.obj₂) (adj.adj₀.right_triangle_components Y.obj₃)
      (right_triangle_vcomp_heq adj Y.fstLoose) (right_triangle_vcomp_heq adj Y.sndLoose)
      (right_triangle_vcomp_heq adj Y.thdLoose)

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

section OfCompEqId

private theorem eqToHom_toNatTrans {K₁ K₂ : PrelaxDoubleFunctor D E} (h : K₁ = K₂) :
    (eqToHom h).toNatTrans = eqToHom (congrArg PrelaxDoubleFunctor.toFunctor h) := by
  subst h
  simp

private theorem eqToHom_toLooseArrowNatTrans {K₁ K₂ : PrelaxDoubleFunctor D E} (h : K₁ = K₂) :
    (eqToHom h).toLooseArrowNatTrans = eqToHom (congrArg PrelaxDoubleFunctor.mapLooseArrow h) := by
  subst h
  simp

private theorem eqToHom_toComposablePairNatTrans {K₁ K₂ : PrelaxDoubleFunctor D E} (h : K₁ = K₂) :
    (eqToHom h).toComposablePairNatTrans =
      eqToHom (congrArg PrelaxDoubleFunctor.mapComposablePair h) := by
  subst h
  simp

private theorem eqToHom_adj_left_triangle {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (hLR : L ⋙ R = 𝟭 A) (hRL : R ⋙ L = 𝟭 B) (a : A) :
    L.map ((eqToHom hLR.symm).app a) ≫ (eqToHom hRL).app (L.obj a) = 𝟙 (L.obj a) := by
  simp only [eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl, Functor.id_obj]

private theorem eqToHom_adj_right_triangle {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (hLR : L ⋙ R = 𝟭 A) (hRL : R ⋙ L = 𝟭 B) (b : B) :
    (eqToHom hLR.symm).app (R.obj b) ≫ R.map ((eqToHom hRL).app b) = 𝟙 (R.obj b) := by
  simp only [eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl, Functor.id_obj]

private theorem eqToHom_app_left {K₁ K₂ : PrelaxDoubleFunctor D D} (h : K₁ = K₂)
    (X : LooseArrow D) :
    ((eqToHom (congrArg PrelaxDoubleFunctor.mapLooseArrow h)).app X).left =
      (eqToHom (congrArg PrelaxDoubleFunctor.toFunctor h)).app X.src := by
  subst h
  simp only [eqToHom_refl, NatTrans.id_app, LooseArrow.id_left]
  -- `(K₁.mapLooseArrow.obj X).src = K₁.obj X.src` holds definitionally.
  rfl

private theorem eqToHom_app_right {K₁ K₂ : PrelaxDoubleFunctor D D} (h : K₁ = K₂)
    (X : LooseArrow D) :
    ((eqToHom (congrArg PrelaxDoubleFunctor.mapLooseArrow h)).app X).right =
      (eqToHom (congrArg PrelaxDoubleFunctor.toFunctor h)).app X.tgt := by
  subst h
  simp only [eqToHom_refl, NatTrans.id_app, LooseArrow.id_right]
  -- `(K₁.mapLooseArrow.obj X).tgt = K₁.obj X.tgt` holds definitionally.
  rfl

/-- The canonical prelax adjunction induced by strictly inverse prelax double functors
`F.comp G = id D` and `G.comp F = id E`, with equality natural transformations as unit and
counit. -/
def ofCompEqId (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F = PrelaxDoubleFunctor.id E) : PrelaxAdjunction F G where
  adj₀ :=
    let hFG₀ : F.toFunctor ⋙ G.toFunctor = 𝟭 D := by
      simpa only [PrelaxDoubleFunctor.comp_toFunctor, PrelaxDoubleFunctor.id_toFunctor] using
        congrArg PrelaxDoubleFunctor.toFunctor hFG
    let hGF₀ : G.toFunctor ⋙ F.toFunctor = 𝟭 E := by
      simpa only [PrelaxDoubleFunctor.comp_toFunctor, PrelaxDoubleFunctor.id_toFunctor] using
        congrArg PrelaxDoubleFunctor.toFunctor hGF
    { unit := eqToHom hFG₀.symm
      counit := eqToHom hGF₀
      left_triangle_components := eqToHom_adj_left_triangle hFG₀ hGF₀
      right_triangle_components := eqToHom_adj_right_triangle hFG₀ hGF₀ }
  adj₁ :=
    let hFG₁ : F.mapLooseArrow ⋙ G.mapLooseArrow = 𝟭 (LooseArrow D) := by
      simpa only [PrelaxDoubleFunctor.comp_mapLooseArrow,
        PrelaxDoubleFunctor.id_mapLooseArrow] using
        congrArg PrelaxDoubleFunctor.mapLooseArrow hFG
    let hGF₁ : G.mapLooseArrow ⋙ F.mapLooseArrow = 𝟭 (LooseArrow E) := by
      simpa only [PrelaxDoubleFunctor.comp_mapLooseArrow,
        PrelaxDoubleFunctor.id_mapLooseArrow] using
        congrArg PrelaxDoubleFunctor.mapLooseArrow hGF
    { unit := eqToHom hFG₁.symm
      counit := eqToHom hGF₁
      left_triangle_components := eqToHom_adj_left_triangle hFG₁ hGF₁
      right_triangle_components := eqToHom_adj_right_triangle hFG₁ hGF₁ }
  adj₁_unit_app_left X := eqToHom_app_left hFG.symm X
  adj₁_unit_app_right X := eqToHom_app_right hFG.symm X
  adj₁_counit_app_left Y := eqToHom_app_left hGF Y
  adj₁_counit_app_right Y := eqToHom_app_right hGF Y

section OfCompEqIdSimp

variable (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
  (hFG : F.comp G = PrelaxDoubleFunctor.id D)
  (hGF : G.comp F = PrelaxDoubleFunctor.id E)

@[simp]
theorem ofCompEqId_adj₀_unit :
    (ofCompEqId F G hFG hGF).adj₀.unit =
      eqToHom (show 𝟭 D = F.toFunctor ⋙ G.toFunctor from
        (congrArg PrelaxDoubleFunctor.toFunctor hFG).symm) := (rfl)

@[simp]
theorem ofCompEqId_adj₀_counit :
    (ofCompEqId F G hFG hGF).adj₀.counit =
      eqToHom (show G.toFunctor ⋙ F.toFunctor = 𝟭 E from
        congrArg PrelaxDoubleFunctor.toFunctor hGF) := (rfl)

@[simp]
theorem ofCompEqId_adj₁_unit :
    (ofCompEqId F G hFG hGF).adj₁.unit =
      eqToHom (show 𝟭 (LooseArrow D) = F.mapLooseArrow ⋙ G.mapLooseArrow from
        (congrArg PrelaxDoubleFunctor.mapLooseArrow hFG).symm) := (rfl)

@[simp]
theorem ofCompEqId_adj₁_counit :
    (ofCompEqId F G hFG hGF).adj₁.counit =
      eqToHom (show G.mapLooseArrow ⋙ F.mapLooseArrow = 𝟭 (LooseArrow E) from
        congrArg PrelaxDoubleFunctor.mapLooseArrow hGF) := (rfl)

@[simp]
theorem ofCompEqId_unit :
    (ofCompEqId F G hFG hGF).unit = eqToHom hFG.symm := by
  have h1 : (ofCompEqId F G hFG hGF).unit.toLooseArrowNatTrans =
      (eqToHom hFG.symm).toLooseArrowNatTrans := by
    rw [unit_toLooseArrowNatTrans, ofCompEqId_adj₁_unit, eqToHom_toLooseArrowNatTrans]
    exact rfl
  refine PrelaxTightTrans.ext' (fun a => ?_) (fun {a b} m => ?_)
  · have hnt : (ofCompEqId F G hFG hGF).unit.toNatTrans = (eqToHom hFG.symm).toNatTrans := by
      rw [unit_toNatTrans, ofCompEqId_adj₀_unit, eqToHom_toNatTrans]
      exact rfl
    exact NatTrans.congr_app hnt a
  · have hm := congr_arg_heq (fun τ => (τ.app ⟨a, b, m⟩).cell) h1
    rw [PrelaxTightTrans.toLooseArrowNatTrans_app,
      PrelaxTightTrans.toLooseArrowNatTrans_app] at hm
    exact hm

@[simp]
theorem ofCompEqId_counit :
    (ofCompEqId F G hFG hGF).counit = eqToHom hGF := by
  have h1 : (ofCompEqId F G hFG hGF).counit.toLooseArrowNatTrans =
      (eqToHom hGF).toLooseArrowNatTrans := by
    rw [counit_toLooseArrowNatTrans, ofCompEqId_adj₁_counit, eqToHom_toLooseArrowNatTrans]
    exact rfl
  refine PrelaxTightTrans.ext' (fun a => ?_) (fun {a b} m => ?_)
  · have hnt : (ofCompEqId F G hFG hGF).counit.toNatTrans = (eqToHom hGF).toNatTrans := by
      rw [counit_toNatTrans, ofCompEqId_adj₀_counit, eqToHom_toNatTrans]
      exact rfl
    exact NatTrans.congr_app hnt a
  · have hm := congr_arg_heq (fun τ => (τ.app ⟨a, b, m⟩).cell) h1
    rw [PrelaxTightTrans.toLooseArrowNatTrans_app,
      PrelaxTightTrans.toLooseArrowNatTrans_app] at hm
    exact hm

@[simp]
theorem ofCompEqId_adjPair_unit :
    (ofCompEqId F G hFG hGF).adjPair.unit =
      eqToHom (congrArg PrelaxDoubleFunctor.mapComposablePair hFG).symm := by
  rw [adjPair_unit, ofCompEqId_unit, eqToHom_toComposablePairNatTrans]

@[simp]
theorem ofCompEqId_adjPair_counit :
    (ofCompEqId F G hFG hGF).adjPair.counit =
      eqToHom (congrArg PrelaxDoubleFunctor.mapComposablePair hGF) := by
  rw [adjPair_counit, ofCompEqId_counit, eqToHom_toComposablePairNatTrans]

end OfCompEqIdSimp

end OfCompEqId

end PrelaxAdjunction

end

end TauCeti
