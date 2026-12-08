/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Composable.Triple

/-!
# Compatible adjunctions on loose arrows

Given two pseudo double categories `D` and `E`, a `CompatibleAdjunction` packages pairs of ordinary
adjunctions `F₀ ⊣ G₀` (on objects and tight arrows) and `F₁ ⊣ G₁` (on `LooseArrow`) whose
underlying spans of categories `(D ← LooseArrow D → D)` and `(E ← LooseArrow E → E)` commute
strictly with `src` and `tgt`, together with lifting conditions for the unit along `src` and `tgt`.
This structure carries only the underlying span-of-categories adjunction data: it imposes no
double-functor comparison cells or tight-transformation conditions, and is not yet an adjunction
in `DblCat`.

Such a compatible adjunction automatically induces counit lifts along `src` and `tgt`, adjunctions
`pairAdjunction` and `tripleAdjunction` on composable pairs and triples of loose arrows, and
equivalence transfer onto `ComposablePair` and `ComposableTriple`.

## Main declarations

* `TauCeti.LooseArrow.isHomLift_counit_of_unit`, `TauCeti.LooseArrow.isHomLift_unit_of_counit`,
  `TauCeti.LooseArrow.isHomLift_comp_unit`: projection-generic `IsHomLift` transfer lemmas for
  adjunction units, counits, and compositions.
* `TauCeti.LooseArrow.CompatibleAdjunction`: compatible pair of adjunctions `(F₀ ⊣ G₀, F₁ ⊣ G₁)`
  on tight objects/morphisms and loose arrows/cells.
* `TauCeti.LooseArrow.CompatibleAdjunction.ofCounit`: dual constructor from counit lifts.
* `TauCeti.LooseArrow.CompatibleAdjunction.pairAdjunction`,
  `TauCeti.LooseArrow.CompatibleAdjunction.tripleAdjunction`: induced adjunctions on composable
  pairs and composable triples of loose arrows.
* `TauCeti.LooseArrow.CompatibleAdjunction.isEquivalence_leftPair`, `isEquivalence_rightPair`,
  `isEquivalence_leftTriple`, `isEquivalence_rightTriple`: equivalence transfer to composable pairs
  and triples.

## References

* G. M. Kelly, *Doctrinal adjunction*, in Category Seminar (Proc. Sem., Sydney, 1972/1973),
  Lecture Notes in Math. **420**, Springer (1974), 257–280.
* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and §8.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

section LiftLemmas

private theorem unit_app_eq_of_eq
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {a b : C} (h : a = b) :
    adj.unit.app a = eqToHom h ≫ adj.unit.app b ≫ G.map (F.map (eqToHom h.symm)) := by
  subst h
  simp

private theorem counit_app_eq_of_eq
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {a b : D} (h : a = b) :
    adj.counit.app a = F.map (G.map (eqToHom h)) ≫ adj.counit.app b ≫ eqToHom h.symm := by
  subst h
  simp

private theorem map_eq_conj_eqToHom_of_comm
    {C₁ : Type*} [Category* C₁] {D₁ : Type*} [Category* D₁]
    {C₂ : Type*} [Category* C₂] {D₂ : Type*} [Category* D₂]
    {π₁ : C₁ ⥤ D₁} {π₂ : C₂ ⥤ D₂} {F₀ : D₁ ⥤ D₂} {F₁ : C₁ ⥤ C₂}
    (hF : F₁ ⋙ π₂ = π₁ ⋙ F₀) {X Y : C₁} (φ : X ⟶ Y) :
    F₀.map (π₁.map φ) =
      eqToHom (Functor.congr_obj hF X).symm ≫ π₂.map (F₁.map φ) ≫
        eqToHom (Functor.congr_obj hF Y) := by
  have hc := Functor.congr_hom hF φ
  dsimp only [Functor.comp_map] at hc
  rw [hc]
  simp

/-- If the unit of `loose : F₁ ⊣ G₁` lifts the unit of `tight : F₀ ⊣ G₀` along projections
`πD` and `πE` commuting with `(F₀, F₁)` and `(G₀, G₁)`, then the counit of `loose` lifts the
counit of `tight`. -/
theorem isHomLift_counit_of_unit
    {C₁ : Type*} [Category* C₁] {D₁ : Type*} [Category* D₁]
    {C₂ : Type*} [Category* C₂] {D₂ : Type*} [Category* D₂]
    (πD : C₁ ⥤ D₁) (πE : C₂ ⥤ D₂)
    {F₀ : D₁ ⥤ D₂} {G₀ : D₂ ⥤ D₁} {F₁ : C₁ ⥤ C₂} {G₁ : C₂ ⥤ C₁}
    (tight : F₀ ⊣ G₀) (loose : F₁ ⊣ G₁)
    (hL : F₁ ⋙ πE = πD ⋙ F₀) (hR : G₁ ⋙ πD = πE ⋙ G₀)
    (hu : ∀ X : C₁, πD.IsHomLift (tight.unit.app (πD.obj X)) (loose.unit.app X))
    (Y : C₂) :
    πE.IsHomLift (tight.counit.app (πE.obj Y)) (loose.counit.app Y) := by
  have h1 : πD.obj (G₁.obj Y) = G₀.obj (πE.obj Y) := Functor.congr_obj hR Y
  have hdom : πE.obj (F₁.obj (G₁.obj Y)) = F₀.obj (G₀.obj (πE.obj Y)) :=
    (Functor.congr_obj hL (G₁.obj Y)).trans (congrArg F₀.obj h1)
  refine IsHomLift.of_fac' πE (tight.counit.app (πE.obj Y)) (loose.counit.app Y) hdom rfl ?_
  -- Transpose across `tight.homEquiv` and reduce to the right triangle identity of `loose`.
  suffices hcomp : eqToHom hdom.symm ≫ πE.map (loose.counit.app Y) = tight.counit.app (πE.obj Y) by
    rw [← hcomp]; simp
  apply (tight.homEquiv (G₀.obj (πE.obj Y)) (πE.obj Y)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
  have hunit : tight.unit.app (πD.obj (G₁.obj Y)) ≫
      eqToHom ((Functor.congr_obj hR _).trans (congrArg G₀.obj (Functor.congr_obj hL _))).symm =
      πD.map (loose.unit.app (G₁.obj Y)) := by
    simpa using (@IsHomLift.fac' _ _ _ _ πD _ _ _ _
      (tight.unit.app (πD.obj (G₁.obj Y))) (loose.unit.app (G₁.obj Y)) (hu (G₁.obj Y))).symm
  rw [unit_app_eq_of_eq tight h1.symm, Functor.map_comp,
    map_eq_conj_eqToHom_of_comm hR (loose.counit.app Y)]
  simp only [eqToHom_map, eqToHom_trans_assoc, Category.assoc]
  rw [← Category.assoc (tight.unit.app _), hunit,
    ← πD.map_comp_assoc, loose.right_triangle_components]
  simp

/-- Dual to `isHomLift_counit_of_unit`: if the counit of `loose` lifts the counit of `tight`,
then the unit of `loose` lifts the unit of `tight`. -/
theorem isHomLift_unit_of_counit
    {C₁ : Type*} [Category* C₁] {D₁ : Type*} [Category* D₁]
    {C₂ : Type*} [Category* C₂] {D₂ : Type*} [Category* D₂]
    (πD : C₁ ⥤ D₁) (πE : C₂ ⥤ D₂)
    {F₀ : D₁ ⥤ D₂} {G₀ : D₂ ⥤ D₁} {F₁ : C₁ ⥤ C₂} {G₁ : C₂ ⥤ C₁}
    (tight : F₀ ⊣ G₀) (loose : F₁ ⊣ G₁)
    (hL : F₁ ⋙ πE = πD ⋙ F₀) (hR : G₁ ⋙ πD = πE ⋙ G₀)
    (hc : ∀ Y : C₂, πE.IsHomLift (tight.counit.app (πE.obj Y)) (loose.counit.app Y))
    (X : C₁) :
    πD.IsHomLift (tight.unit.app (πD.obj X)) (loose.unit.app X) := by
  have h1 : πE.obj (F₁.obj X) = F₀.obj (πD.obj X) := Functor.congr_obj hL X
  have hcod : πD.obj (G₁.obj (F₁.obj X)) = G₀.obj (F₀.obj (πD.obj X)) :=
    (Functor.congr_obj hR (F₁.obj X)).trans (congrArg G₀.obj h1)
  refine IsHomLift.of_fac' πD (tight.unit.app (πD.obj X)) (loose.unit.app X) rfl hcod ?_
  -- Transpose across `tight.homEquiv.symm` and reduce to the left triangle identity of `loose`.
  suffices hcomp : πD.map (loose.unit.app X) ≫ eqToHom hcod = tight.unit.app (πD.obj X) by
    rw [← hcomp]; simp
  apply (tight.homEquiv (πD.obj X) (F₀.obj (πD.obj X))).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Adjunction.left_triangle_components]
  have hcu : eqToHom ((Functor.congr_obj hL _).trans (congrArg F₀.obj (Functor.congr_obj hR _))) ≫
      tight.counit.app (πE.obj (F₁.obj X)) = πE.map (loose.counit.app (F₁.obj X)) := by
    simpa using (@IsHomLift.fac' _ _ _ _ πE _ _ _ _
      (tight.counit.app (πE.obj (F₁.obj X))) (loose.counit.app (F₁.obj X)) (hc (F₁.obj X))).symm
  rw [counit_app_eq_of_eq tight h1.symm, Functor.map_comp,
    map_eq_conj_eqToHom_of_comm hL (loose.unit.app X)]
  simp only [eqToHom_map, eqToHom_trans_assoc, Category.assoc]
  rw [← Category.assoc _ (tight.counit.app _), hcu, ← πE.map_comp_assoc]
  simp

/-- Horizontal composition preserves unit lifting along strictly commuting projections. -/
theorem isHomLift_comp_unit
    {C₁ : Type*} [Category* C₁] {D₁ : Type*} [Category* D₁]
    {C₂ : Type*} [Category* C₂] {D₂ : Type*} [Category* D₂]
    {C₃ : Type*} [Category* C₃] {D₃ : Type*} [Category* D₃]
    {F₀ : D₁ ⥤ D₂} {G₀ : D₂ ⥤ D₁} {F₁ : C₁ ⥤ C₂} {G₁ : C₂ ⥤ C₁}
    {F₀' : D₂ ⥤ D₃} {G₀' : D₃ ⥤ D₂} {F₁' : C₂ ⥤ C₃} {G₁' : C₃ ⥤ C₂}
    (πD : C₁ ⥤ D₁) (πE : C₂ ⥤ D₂) (πC : C₃ ⥤ D₃)
    (tight₁ : F₀ ⊣ G₀) (loose₁ : F₁ ⊣ G₁) (tight₂ : F₀' ⊣ G₀') (loose₂ : F₁' ⊣ G₁')
    (hL₁ : F₁ ⋙ πE = πD ⋙ F₀) (hR₁ : G₁ ⋙ πD = πE ⋙ G₀)
    (hL₂ : F₁' ⋙ πC = πE ⋙ F₀') (hR₂ : G₁' ⋙ πE = πC ⋙ G₀')
    (hu₁ : ∀ X : C₁, πD.IsHomLift (tight₁.unit.app (πD.obj X)) (loose₁.unit.app X))
    (hu₂ : ∀ Y : C₂, πE.IsHomLift (tight₂.unit.app (πE.obj Y)) (loose₂.unit.app Y))
    (X : C₁) :
    πD.IsHomLift ((tight₁.comp tight₂).unit.app (πD.obj X))
      ((loose₁.comp loose₂).unit.app X) := by
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app]
  have hL : πE.obj (F₁.obj X) = F₀.obj (πD.obj X) := Functor.congr_obj hL₁ X
  have hcod₂ : πE.obj (G₁'.obj (F₁'.obj (F₁.obj X))) =
      G₀'.obj (F₀'.obj (πE.obj (F₁.obj X))) :=
    (Functor.congr_obj hR₂ (F₁'.obj (F₁.obj X))).trans
      (congrArg G₀'.obj (Functor.congr_obj hL₂ (F₁.obj X)))
  have h2 : πD.IsHomLift (G₀.map (tight₂.unit.app (F₀.obj (πD.obj X))))
      (G₁.map (loose₂.unit.app (F₁.obj X))) := by
    have h2' := isHomLift_map_of_comm πE πD hR₁ (hu₂ (F₁.obj X))
    have h1 : πD.obj (G₁.obj (G₁'.obj (F₁'.obj (F₁.obj X)))) =
        G₀.obj (πE.obj (G₁'.obj (F₁'.obj (F₁.obj X)))) :=
      Functor.congr_obj hR₁ (G₁'.obj (F₁'.obj (F₁.obj X)))
    have hcod_eq : πD.obj (G₁.obj (G₁'.obj (F₁'.obj (F₁.obj X)))) =
        G₀.obj ((F₀' ⋙ G₀').obj (F₀.obj (πD.obj X))) :=
      h1.trans (congrArg G₀.obj (hcod₂.trans (congrArg (G₀'.obj ∘ F₀'.obj) hL)))
    refine IsHomLift.of_fac' πD _ (G₁.map (loose₂.unit.app (F₁.obj X)))
      ((Functor.congr_obj hR₁ (F₁.obj X)).trans (congrArg G₀.obj hL)) hcod_eq ?_
    have hunit_heq : ∀ (a b : D₂) (_ : a = b),
        G₀.map (tight₂.unit.app a) ≍ G₀.map (tight₂.unit.app b) :=
      fun _ _ h => by subst h; rfl
    have hfac := @IsHomLift.fac' _ _ _ _ πD _ _ _ _
      (G₀.map (tight₂.unit.app (πE.obj (F₁.obj X))))
      (G₁.map (loose₂.unit.app (F₁.obj X))) h2'
    rw [conj_eqToHom_iff_heq'] at hfac ⊢
    exact hfac.trans (hunit_heq _ _ hL)
  have := hu₁ X
  infer_instance

end LiftLemmas

/-! ### Compatible adjunctions -/

section CompatibleAdjunction

/-- A compatible adjunction between pseudo double categories `D` and `E` consists of ordinary
adjunctions `tight : F₀ ⊣ G₀` (on objects and tight arrows) and `loose : F₁ ⊣ G₁` (on
`LooseArrow`) whose functors strictly commute with `src` and `tgt`, and whose unit components
lift `tight.unit` along `src` and `tgt`. This is span-of-categories adjunction data without
double-functor comparison cells or tight-transformation axioms. -/
@[ext]
structure CompatibleAdjunction
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F₀ : D ⥤ E) (G₀ : E ⥤ D)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D) where
  /-- The adjunction on objects and tight morphisms. -/
  tight : F₀ ⊣ G₀
  /-- The adjunction on loose arrows and cells. -/
  loose : F₁ ⊣ G₁
  /-- Strict commutation of `F₁` and `F₀` with `src`. -/
  left_src : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀ := by rfl
  /-- Strict commutation of `F₁` and `F₀` with `tgt`. -/
  left_tgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀ := by rfl
  /-- Strict commutation of `G₁` and `G₀` with `src`. -/
  right_src : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀ := by rfl
  /-- Strict commutation of `G₁` and `G₀` with `tgt`. -/
  right_tgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀ := by rfl
  /-- The unit on `LooseArrow` lifts `tight.unit` along `src`. -/
  unit_src : ∀ X : LooseArrow D,
    (PseudoDoubleCategory.src D).IsHomLift (tight.unit.app X.src) (loose.unit.app X)
  /-- The unit on `LooseArrow` lifts `tight.unit` along `tgt`. -/
  unit_tgt : ∀ X : LooseArrow D,
    (PseudoDoubleCategory.tgt D).IsHomLift (tight.unit.app X.tgt) (loose.unit.app X)

namespace CompatibleAdjunction

section CouNitAndHomEquiv

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F₀ : D ⥤ E} {G₀ : E ⥤ D}
  {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  {G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D}
  (adj : CompatibleAdjunction F₀ G₀ F₁ G₁)

/-- The counit of `adj.loose` lifts `adj.tight.counit` along `src`. -/
theorem counit_src (Y : LooseArrow E) :
    (PseudoDoubleCategory.src E).IsHomLift
      (adj.tight.counit.app Y.src) (adj.loose.counit.app Y) :=
  isHomLift_counit_of_unit (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    adj.tight adj.loose adj.left_src adj.right_src adj.unit_src Y

/-- The counit of `adj.loose` lifts `adj.tight.counit` along `tgt`. -/
theorem counit_tgt (Y : LooseArrow E) :
    (PseudoDoubleCategory.tgt E).IsHomLift
      (adj.tight.counit.app Y.tgt) (adj.loose.counit.app Y) :=
  isHomLift_counit_of_unit (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    adj.tight adj.loose adj.left_tgt adj.right_tgt adj.unit_tgt Y

/-- Construct a `CompatibleAdjunction` from counit lifting conditions along `src` and `tgt`. -/
def ofCounit (tight : F₀ ⊣ G₀) (loose : F₁ ⊣ G₁)
    (left_src : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀ := by rfl)
    (left_tgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀ := by rfl)
    (right_src : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀ := by rfl)
    (right_tgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀ := by rfl)
    (counit_src : ∀ Y : LooseArrow E,
      (PseudoDoubleCategory.src E).IsHomLift (tight.counit.app Y.src) (loose.counit.app Y))
    (counit_tgt : ∀ Y : LooseArrow E,
      (PseudoDoubleCategory.tgt E).IsHomLift (tight.counit.app Y.tgt) (loose.counit.app Y)) :
    CompatibleAdjunction F₀ G₀ F₁ G₁ where
  tight := tight
  loose := loose
  left_src := left_src
  left_tgt := left_tgt
  right_src := right_src
  right_tgt := right_tgt
  unit_src := isHomLift_unit_of_counit (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    tight loose left_src right_src counit_src
  unit_tgt := isHomLift_unit_of_counit (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    tight loose left_tgt right_tgt counit_tgt

@[simp]
theorem ofCounit_tight (tight : F₀ ⊣ G₀) (loose : F₁ ⊣ G₁)
    (left_src : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (left_tgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (right_src : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (right_tgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (counit_src : ∀ Y : LooseArrow E,
      (PseudoDoubleCategory.src E).IsHomLift (tight.counit.app Y.src) (loose.counit.app Y))
    (counit_tgt : ∀ Y : LooseArrow E,
      (PseudoDoubleCategory.tgt E).IsHomLift (tight.counit.app Y.tgt) (loose.counit.app Y)) :
    (ofCounit tight loose left_src left_tgt right_src right_tgt counit_src counit_tgt).tight =
      tight := (rfl)

@[simp]
theorem ofCounit_loose (tight : F₀ ⊣ G₀) (loose : F₁ ⊣ G₁)
    (left_src : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (left_tgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (right_src : G₁ ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src E ⋙ G₀)
    (right_tgt : G₁ ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt E ⋙ G₀)
    (counit_src : ∀ Y : LooseArrow E,
      (PseudoDoubleCategory.src E).IsHomLift (tight.counit.app Y.src) (loose.counit.app Y))
    (counit_tgt : ∀ Y : LooseArrow E,
      (PseudoDoubleCategory.tgt E).IsHomLift (tight.counit.app Y.tgt) (loose.counit.app Y)) :
    (ofCounit tight loose left_src left_tgt right_src right_tgt counit_src counit_tgt).loose =
      loose := (rfl)

/-- The `homEquiv` of `adj.loose` sends lifts along `src` to lifts of `adj.tight.homEquiv`. -/
theorem homEquiv_src {X : LooseArrow D} {Y : LooseArrow E} {f : F₀.obj X.src ⟶ Y.src}
    {φ : F₁.obj X ⟶ Y} (h : (PseudoDoubleCategory.src E).IsHomLift f φ) :
    (PseudoDoubleCategory.src D).IsHomLift
      (adj.tight.homEquiv X.src Y.src f) (adj.loose.homEquiv X Y φ) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have := adj.unit_src X
  have := isHomLift_map_of_comm (PseudoDoubleCategory.src E) (PseudoDoubleCategory.src D)
    adj.right_src h
  infer_instance

/-- The `homEquiv` of `adj.loose` sends lifts along `tgt` to lifts of `adj.tight.homEquiv`. -/
theorem homEquiv_tgt {X : LooseArrow D} {Y : LooseArrow E} {g : F₀.obj X.tgt ⟶ Y.tgt}
    {φ : F₁.obj X ⟶ Y} (h : (PseudoDoubleCategory.tgt E).IsHomLift g φ) :
    (PseudoDoubleCategory.tgt D).IsHomLift
      (adj.tight.homEquiv X.tgt Y.tgt g) (adj.loose.homEquiv X Y φ) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have := adj.unit_tgt X
  have := isHomLift_map_of_comm (PseudoDoubleCategory.tgt E) (PseudoDoubleCategory.tgt D)
    adj.right_tgt h
  infer_instance

/-- `(adj.loose.homEquiv _ _).symm` sends `src`-lifts to lifts of
`(adj.tight.homEquiv _ _).symm`. -/
theorem homEquiv_symm_src {X : LooseArrow D} {Y : LooseArrow E} {f : X.src ⟶ G₀.obj Y.src}
    {ψ : X ⟶ G₁.obj Y} (h : (PseudoDoubleCategory.src D).IsHomLift f ψ) :
    (PseudoDoubleCategory.src E).IsHomLift
      ((adj.tight.homEquiv X.src Y.src).symm f) ((adj.loose.homEquiv X Y).symm ψ) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have := isHomLift_map_of_comm (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    adj.left_src h
  have := adj.counit_src Y
  infer_instance

/-- `(adj.loose.homEquiv _ _).symm` sends `tgt`-lifts to lifts of
`(adj.tight.homEquiv _ _).symm`. -/
theorem homEquiv_symm_tgt {X : LooseArrow D} {Y : LooseArrow E} {g : X.tgt ⟶ G₀.obj Y.tgt}
    {ψ : X ⟶ G₁.obj Y} (h : (PseudoDoubleCategory.tgt D).IsHomLift g ψ) :
    (PseudoDoubleCategory.tgt E).IsHomLift
      ((adj.tight.homEquiv X.tgt Y.tgt).symm g) ((adj.loose.homEquiv X Y).symm ψ) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have := isHomLift_map_of_comm (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    adj.left_tgt h
  have := adj.counit_tgt Y
  infer_instance

end CouNitAndHomEquiv

section IdComp

/-- The identity compatible adjunction on a pseudo double category `D`. -/
def id (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    CompatibleAdjunction (𝟭 D) (𝟭 D) (𝟭 (LooseArrow D)) (𝟭 (LooseArrow D)) where
  tight := Adjunction.id
  loose := Adjunction.id
  unit_src _ := IsHomLift.id rfl
  unit_tgt _ := IsHomLift.id rfl

@[simp]
theorem id_tight (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    (id D).tight = Adjunction.id := (rfl)

@[simp]
theorem id_loose (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    (id D).loose = Adjunction.id := (rfl)

/-- Horizontal composition of compatible adjunctions. -/
def comp {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {C : Type u₃} [Category.{v₃} C] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} C]
    {F₀ : D ⥤ E} {G₀ : E ⥤ D} {F₁ : LooseArrow D ⥤ LooseArrow E} {G₁ : LooseArrow E ⥤ LooseArrow D}
    {F₀' : E ⥤ C} {G₀' : C ⥤ E}
    {F₁' : LooseArrow E ⥤ LooseArrow C} {G₁' : LooseArrow C ⥤ LooseArrow E}
    (adj₁ : CompatibleAdjunction F₀ G₀ F₁ G₁)
    (adj₂ : CompatibleAdjunction F₀' G₀' F₁' G₁') :
    CompatibleAdjunction (F₀ ⋙ F₀') (G₀' ⋙ G₀) (F₁ ⋙ F₁') (G₁' ⋙ G₁) where
  tight := adj₁.tight.comp adj₂.tight
  loose := adj₁.loose.comp adj₂.loose
  left_src := by rw [Functor.assoc, adj₂.left_src, ← Functor.assoc, adj₁.left_src, Functor.assoc]
  left_tgt := by rw [Functor.assoc, adj₂.left_tgt, ← Functor.assoc, adj₁.left_tgt, Functor.assoc]
  right_src := by rw [Functor.assoc, adj₁.right_src, ← Functor.assoc, adj₂.right_src, Functor.assoc]
  right_tgt := by rw [Functor.assoc, adj₁.right_tgt, ← Functor.assoc, adj₂.right_tgt, Functor.assoc]
  unit_src := isHomLift_comp_unit (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    (PseudoDoubleCategory.src C) adj₁.tight adj₁.loose adj₂.tight adj₂.loose
    adj₁.left_src adj₁.right_src adj₂.left_src adj₂.right_src adj₁.unit_src adj₂.unit_src
  unit_tgt := isHomLift_comp_unit (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    (PseudoDoubleCategory.tgt C) adj₁.tight adj₁.loose adj₂.tight adj₂.loose
    adj₁.left_tgt adj₁.right_tgt adj₂.left_tgt adj₂.right_tgt adj₁.unit_tgt adj₂.unit_tgt

@[simp]
theorem comp_tight {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {C : Type u₃} [Category.{v₃} C] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} C]
    {F₀ : D ⥤ E} {G₀ : E ⥤ D} {F₁ : LooseArrow D ⥤ LooseArrow E} {G₁ : LooseArrow E ⥤ LooseArrow D}
    {F₀' : E ⥤ C} {G₀' : C ⥤ E}
    {F₁' : LooseArrow E ⥤ LooseArrow C} {G₁' : LooseArrow C ⥤ LooseArrow E}
    (adj₁ : CompatibleAdjunction F₀ G₀ F₁ G₁)
    (adj₂ : CompatibleAdjunction F₀' G₀' F₁' G₁') :
    (adj₁.comp adj₂).tight = adj₁.tight.comp adj₂.tight := (rfl)

@[simp]
theorem comp_loose {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {C : Type u₃} [Category.{v₃} C] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} C]
    {F₀ : D ⥤ E} {G₀ : E ⥤ D} {F₁ : LooseArrow D ⥤ LooseArrow E} {G₁ : LooseArrow E ⥤ LooseArrow D}
    {F₀' : E ⥤ C} {G₀' : C ⥤ E}
    {F₁' : LooseArrow E ⥤ LooseArrow C} {G₁' : LooseArrow C ⥤ LooseArrow E}
    (adj₁ : CompatibleAdjunction F₀ G₀ F₁ G₁)
    (adj₂ : CompatibleAdjunction F₀' G₀' F₁' G₁') :
    (adj₁.comp adj₂).loose = adj₁.loose.comp adj₂.loose := (rfl)

end IdComp

section PairAndTriple

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F₀ : D ⥤ E} {G₀ : E ⥤ D}
  {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  {G₁ : LooseArrow.{u₂, v₂, w₂, x₂} E ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D}
  (adj : CompatibleAdjunction F₀ G₀ F₁ G₁)

/-- The induced functor on `ComposablePair` associated to the left adjoint `(F₀, F₁)`. -/
def leftPair : ComposablePair.{u₁, v₁, w₁, x₁} D ⥤ ComposablePair.{u₂, v₂, w₂, x₂} E :=
  ComposablePair.mapOfComm adj.left_src adj.left_tgt

/-- The induced functor on `ComposablePair` associated to the right adjoint `(G₀, G₁)`. -/
def rightPair : ComposablePair.{u₂, v₂, w₂, x₂} E ⥤ ComposablePair.{u₁, v₁, w₁, x₁} D :=
  ComposablePair.mapOfComm adj.right_src adj.right_tgt

private theorem left_right_src (adj : CompatibleAdjunction F₀ G₀ F₁ G₁) :
    (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.src D = PseudoDoubleCategory.src D ⋙ (F₀ ⋙ G₀) := by
  rw [Functor.assoc, adj.right_src, ← Functor.assoc, adj.left_src, Functor.assoc]

private theorem left_right_tgt (adj : CompatibleAdjunction F₀ G₀ F₁ G₁) :
    (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.tgt D = PseudoDoubleCategory.tgt D ⋙ (F₀ ⋙ G₀) := by
  rw [Functor.assoc, adj.right_tgt, ← Functor.assoc, adj.left_tgt, Functor.assoc]

private theorem right_left_src (adj : CompatibleAdjunction F₀ G₀ F₁ G₁) :
    (G₁ ⋙ F₁) ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src E ⋙ (G₀ ⋙ F₀) := by
  rw [Functor.assoc, adj.left_src, ← Functor.assoc, adj.right_src, Functor.assoc]

private theorem right_left_tgt (adj : CompatibleAdjunction F₀ G₀ F₁ G₁) :
    (G₁ ⋙ F₁) ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt E ⋙ (G₀ ⋙ F₀) := by
  rw [Functor.assoc, adj.left_tgt, ← Functor.assoc, adj.right_tgt, Functor.assoc]

private theorem comp_leftPair_rightPair :
    adj.leftPair ⋙ adj.rightPair = ComposablePair.mapOfComm adj.left_right_src adj.left_right_tgt :=
  ComposablePair.mapOfComm_comp _ _ _ _

private theorem comp_rightPair_leftPair :
    adj.rightPair ⋙ adj.leftPair = ComposablePair.mapOfComm adj.right_left_src adj.right_left_tgt :=
  ComposablePair.mapOfComm_comp _ _ _ _

/-- `adj.leftPair` commutes strictly with `ComposablePair.fst`. -/
theorem leftPair_comp_fst :
    adj.leftPair ⋙ ComposablePair.fst E = ComposablePair.fst D ⋙ F₁ := by
  dsimp only [leftPair]
  exact ComposablePair.mapOfComm_comp_fst adj.left_src adj.left_tgt

/-- `adj.leftPair` commutes strictly with `ComposablePair.snd`. -/
theorem leftPair_comp_snd :
    adj.leftPair ⋙ ComposablePair.snd E = ComposablePair.snd D ⋙ F₁ := by
  dsimp only [leftPair]
  exact ComposablePair.mapOfComm_comp_snd adj.left_src adj.left_tgt

/-- `adj.rightPair` commutes strictly with `ComposablePair.fst`. -/
theorem rightPair_comp_fst :
    adj.rightPair ⋙ ComposablePair.fst D = ComposablePair.fst E ⋙ G₁ := by
  dsimp only [rightPair]
  exact ComposablePair.mapOfComm_comp_fst adj.right_src adj.right_tgt

/-- `adj.rightPair` commutes strictly with `ComposablePair.snd`. -/
theorem rightPair_comp_snd :
    adj.rightPair ⋙ ComposablePair.snd D = ComposablePair.snd E ⋙ G₁ := by
  dsimp only [rightPair]
  exact ComposablePair.mapOfComm_comp_snd adj.right_src adj.right_tgt

/-- `adj.leftPair ⋙ adj.rightPair` commutes strictly with `ComposablePair.fst`. -/
theorem leftPair_rightPair_comp_fst :
    (adj.leftPair ⋙ adj.rightPair) ⋙ ComposablePair.fst D = ComposablePair.fst D ⋙ F₁ ⋙ G₁ := by
  rw [Functor.assoc, adj.rightPair_comp_fst, ← Functor.assoc, adj.leftPair_comp_fst, Functor.assoc]

/-- `adj.leftPair ⋙ adj.rightPair` commutes strictly with `ComposablePair.snd`. -/
theorem leftPair_rightPair_comp_snd :
    (adj.leftPair ⋙ adj.rightPair) ⋙ ComposablePair.snd D = ComposablePair.snd D ⋙ F₁ ⋙ G₁ := by
  rw [Functor.assoc, adj.rightPair_comp_snd, ← Functor.assoc, adj.leftPair_comp_snd, Functor.assoc]

/-- `adj.rightPair ⋙ adj.leftPair` commutes strictly with `ComposablePair.fst`. -/
theorem rightPair_leftPair_comp_fst :
    (adj.rightPair ⋙ adj.leftPair) ⋙ ComposablePair.fst E = ComposablePair.fst E ⋙ G₁ ⋙ F₁ := by
  rw [Functor.assoc, adj.leftPair_comp_fst, ← Functor.assoc, adj.rightPair_comp_fst, Functor.assoc]

/-- `adj.rightPair ⋙ adj.leftPair` commutes strictly with `ComposablePair.snd`. -/
theorem rightPair_leftPair_comp_snd :
    (adj.rightPair ⋙ adj.leftPair) ⋙ ComposablePair.snd E = ComposablePair.snd E ⋙ G₁ ⋙ F₁ := by
  rw [Functor.assoc, adj.leftPair_comp_snd, ← Functor.assoc, adj.rightPair_comp_snd, Functor.assoc]

private def pairAdjunctionUnit :
    𝟭 (ComposablePair.{u₁, v₁, w₁, x₁} D) ⟶ adj.leftPair ⋙ adj.rightPair :=
  eqToHom (ComposablePair.mapOfComm_id D).symm ≫
    ComposablePair.natTransOfComm (D := D) (E := D)
      (F₀ := 𝟭 D) (F₀' := F₀ ⋙ G₀) (F₁ := 𝟭 (LooseArrow D)) (F₁' := F₁ ⋙ G₁)
      rfl rfl adj.left_right_src adj.left_right_tgt
      adj.tight.unit adj.loose.unit adj.unit_src adj.unit_tgt ≫
    eqToHom adj.comp_leftPair_rightPair.symm

private def pairAdjunctionCounit :
    adj.rightPair ⋙ adj.leftPair ⟶ 𝟭 (ComposablePair.{u₂, v₂, w₂, x₂} E) :=
  eqToHom adj.comp_rightPair_leftPair ≫
    ComposablePair.natTransOfComm (D := E) (E := E)
      (F₀ := G₀ ⋙ F₀) (F₀' := 𝟭 E) (F₁ := G₁ ⋙ F₁) (F₁' := 𝟭 (LooseArrow E))
      adj.right_left_src adj.right_left_tgt rfl rfl
      adj.tight.counit adj.loose.counit adj.counit_src adj.counit_tgt ≫
    eqToHom (ComposablePair.mapOfComm_id E)

private theorem fst_map_pairAdjunctionUnit_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.fst D).map (adj.pairAdjunctionUnit.app X) =
      adj.loose.unit.app ((ComposablePair.fst D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftPair_rightPair_comp_fst X).symm := by
  dsimp only [pairAdjunctionUnit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposablePair.fst_map_natTransOfComm_app]
  simp

private theorem snd_map_pairAdjunctionUnit_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.snd D).map (adj.pairAdjunctionUnit.app X) =
      adj.loose.unit.app ((ComposablePair.snd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftPair_rightPair_comp_snd X).symm := by
  dsimp only [pairAdjunctionUnit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposablePair.snd_map_natTransOfComm_app]
  simp

private theorem fst_map_pairAdjunctionCounit_app (Y : ComposablePair.{u₂, v₂, w₂, x₂} E) :
    (ComposablePair.fst E).map (adj.pairAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightPair_leftPair_comp_fst Y) ≫
        adj.loose.counit.app ((ComposablePair.fst E).obj Y) := by
  dsimp only [pairAdjunctionCounit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposablePair.fst_map_natTransOfComm_app]
  simp

private theorem snd_map_pairAdjunctionCounit_app (Y : ComposablePair.{u₂, v₂, w₂, x₂} E) :
    (ComposablePair.snd E).map (adj.pairAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightPair_leftPair_comp_snd Y) ≫
        adj.loose.counit.app ((ComposablePair.snd E).obj Y) := by
  dsimp only [pairAdjunctionCounit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposablePair.snd_map_natTransOfComm_app]
  simp

private theorem loose_triangle_left_proj
    {C₀ : Type*} [Category C₀] {C₁ : Type*} [Category C₁]
    {LP : C₀ ⥤ C₁} {RP : C₁ ⥤ C₀}
    {πD : C₀ ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D} {πE : C₁ ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hLπ : LP ⋙ πE = πD ⋙ F₁) (hLRπ : (LP ⋙ RP) ⋙ πD = πD ⋙ F₁ ⋙ G₁)
    (hRLπ : (RP ⋙ LP) ⋙ πE = πE ⋙ G₁ ⋙ F₁)
    (unit : 𝟭 C₀ ⟶ LP ⋙ RP) (counit : RP ⋙ LP ⟶ 𝟭 C₁)
    (hunit : ∀ X, πD.map (unit.app X) =
      adj.loose.unit.app (πD.obj X) ≫ eqToHom (Functor.congr_obj hLRπ X).symm)
    (hcounit : ∀ Y, πE.map (counit.app Y) =
      eqToHom (Functor.congr_obj hRLπ Y) ≫ adj.loose.counit.app (πE.obj Y))
    (X : C₀) :
    πE.map ((Functor.whiskerRight unit LP ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft LP counit).app X) = πE.map (𝟙 (LP.obj X)) := by
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp, Functor.map_comp]
  have hmap := Functor.congr_hom hLπ (unit.app X)
  dsimp only [Functor.comp_map] at hmap
  rw [hmap, hunit, hcounit,
    counit_app_eq_of_eq adj.loose (show πE.obj (LP.obj X) = F₁.obj (πD.obj X) from
      Functor.congr_obj hLπ X)]
  simp [Functor.map_comp, eqToHom_map]

private theorem loose_triangle_right_proj
    {C₀ : Type*} [Category C₀] {C₁ : Type*} [Category C₁]
    {LP : C₀ ⥤ C₁} {RP : C₁ ⥤ C₀}
    {πD : C₀ ⥤ LooseArrow.{u₁, v₁, w₁, x₁} D} {πE : C₁ ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hRπ : RP ⋙ πD = πE ⋙ G₁) (hLRπ : (LP ⋙ RP) ⋙ πD = πD ⋙ F₁ ⋙ G₁)
    (hRLπ : (RP ⋙ LP) ⋙ πE = πE ⋙ G₁ ⋙ F₁)
    (unit : 𝟭 C₀ ⟶ LP ⋙ RP) (counit : RP ⋙ LP ⟶ 𝟭 C₁)
    (hunit : ∀ X, πD.map (unit.app X) =
      adj.loose.unit.app (πD.obj X) ≫ eqToHom (Functor.congr_obj hLRπ X).symm)
    (hcounit : ∀ Y, πE.map (counit.app Y) =
      eqToHom (Functor.congr_obj hRLπ Y) ≫ adj.loose.counit.app (πE.obj Y))
    (Y : C₁) :
    πD.map ((Functor.whiskerLeft RP unit ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight counit RP).app Y) = πD.map (𝟙 (RP.obj Y)) := by
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp, Functor.map_comp]
  have hmap := Functor.congr_hom hRπ (counit.app Y)
  dsimp only [Functor.comp_map] at hmap
  rw [hmap, hcounit, hunit,
    unit_app_eq_of_eq adj.loose (show πD.obj (RP.obj Y) = G₁.obj (πE.obj Y) from
      Functor.congr_obj hRπ Y)]
  simp [Functor.map_comp, eqToHom_map]

private theorem pairAdjunction_left_triangle :
    Functor.whiskerRight adj.pairAdjunctionUnit adj.leftPair ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft adj.leftPair adj.pairAdjunctionCounit = 𝟙 _ :=
  NatTrans.ext (funext fun X => ComposablePair.hom_ext_of_fst_snd E
    (adj.loose_triangle_left_proj adj.leftPair_comp_fst adj.leftPair_rightPair_comp_fst
      adj.rightPair_leftPair_comp_fst adj.pairAdjunctionUnit adj.pairAdjunctionCounit
      adj.fst_map_pairAdjunctionUnit_app adj.fst_map_pairAdjunctionCounit_app X)
    (adj.loose_triangle_left_proj adj.leftPair_comp_snd adj.leftPair_rightPair_comp_snd
      adj.rightPair_leftPair_comp_snd adj.pairAdjunctionUnit adj.pairAdjunctionCounit
      adj.snd_map_pairAdjunctionUnit_app adj.snd_map_pairAdjunctionCounit_app X))

private theorem pairAdjunction_right_triangle :
    Functor.whiskerLeft adj.rightPair adj.pairAdjunctionUnit ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight adj.pairAdjunctionCounit adj.rightPair = 𝟙 _ :=
  NatTrans.ext (funext fun Y => ComposablePair.hom_ext_of_fst_snd D
    (adj.loose_triangle_right_proj adj.rightPair_comp_fst adj.leftPair_rightPair_comp_fst
      adj.rightPair_leftPair_comp_fst adj.pairAdjunctionUnit adj.pairAdjunctionCounit
      adj.fst_map_pairAdjunctionUnit_app adj.fst_map_pairAdjunctionCounit_app Y)
    (adj.loose_triangle_right_proj adj.rightPair_comp_snd adj.leftPair_rightPair_comp_snd
      adj.rightPair_leftPair_comp_snd adj.pairAdjunctionUnit adj.pairAdjunctionCounit
      adj.snd_map_pairAdjunctionUnit_app adj.snd_map_pairAdjunctionCounit_app Y))

/-- The induced adjunction `adj.leftPair ⊣ adj.rightPair` on composable pairs of loose arrows. -/
def pairAdjunction : adj.leftPair ⊣ adj.rightPair :=
  Adjunction.mkOfUnitCounit
    { unit := adj.pairAdjunctionUnit
      counit := adj.pairAdjunctionCounit
      left_triangle := adj.pairAdjunction_left_triangle
      right_triangle := adj.pairAdjunction_right_triangle }

/-- First projection of the unit of `adj.pairAdjunction`. -/
theorem fst_map_pairAdjunction_unit_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.fst D).map (adj.pairAdjunction.unit.app X) =
      adj.loose.unit.app ((ComposablePair.fst D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftPair_rightPair_comp_fst X).symm :=
  adj.fst_map_pairAdjunctionUnit_app X

/-- Second projection of the unit of `adj.pairAdjunction`. -/
theorem snd_map_pairAdjunction_unit_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.snd D).map (adj.pairAdjunction.unit.app X) =
      adj.loose.unit.app ((ComposablePair.snd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftPair_rightPair_comp_snd X).symm :=
  adj.snd_map_pairAdjunctionUnit_app X

/-- First projection of the counit of `adj.pairAdjunction`. -/
theorem fst_map_pairAdjunction_counit_app (Y : ComposablePair.{u₂, v₂, w₂, x₂} E) :
    (ComposablePair.fst E).map (adj.pairAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightPair_leftPair_comp_fst Y) ≫
        adj.loose.counit.app ((ComposablePair.fst E).obj Y) :=
  adj.fst_map_pairAdjunctionCounit_app Y

/-- Second projection of the counit of `adj.pairAdjunction`. -/
theorem snd_map_pairAdjunction_counit_app (Y : ComposablePair.{u₂, v₂, w₂, x₂} E) :
    (ComposablePair.snd E).map (adj.pairAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightPair_leftPair_comp_snd Y) ≫
        adj.loose.counit.app ((ComposablePair.snd E).obj Y) :=
  adj.snd_map_pairAdjunctionCounit_app Y

/-- The unit of `adj.pairAdjunction` is an isomorphism when the unit of `adj.loose` is an
isomorphism. -/
instance isIso_pairAdjunction_unit [IsIso adj.loose.unit] :
    IsIso adj.pairAdjunction.unit := by
  rw [pairAdjunction, Adjunction.mkOfUnitCounit_unit]
  dsimp only [pairAdjunctionUnit]
  have := ComposablePair.isIso_natTransOfComm (D := D) (E := D)
    (F₀ := 𝟭 D) (F₀' := F₀ ⋙ G₀) (F₁ := 𝟭 (LooseArrow D)) (F₁' := F₁ ⋙ G₁)
    rfl rfl adj.left_right_src adj.left_right_tgt adj.tight.unit adj.loose.unit
    adj.unit_src adj.unit_tgt
  infer_instance

/-- The counit of `adj.pairAdjunction` is an isomorphism when the counit of `adj.loose` is an
isomorphism. -/
instance isIso_pairAdjunction_counit [IsIso adj.loose.counit] :
    IsIso adj.pairAdjunction.counit := by
  rw [pairAdjunction, Adjunction.mkOfUnitCounit_counit]
  dsimp only [pairAdjunctionCounit]
  have := ComposablePair.isIso_natTransOfComm (D := E) (E := E)
    (F₀ := G₀ ⋙ F₀) (F₀' := 𝟭 E) (F₁ := G₁ ⋙ F₁) (F₁' := 𝟭 (LooseArrow E))
    adj.right_left_src adj.right_left_tgt rfl rfl adj.tight.counit adj.loose.counit
    adj.counit_src adj.counit_tgt
  infer_instance

/-- When `F₁` is an equivalence, `adj.leftPair` is an equivalence. -/
theorem isEquivalence_leftPair [F₁.IsEquivalence] :
    adj.leftPair.IsEquivalence :=
  adj.pairAdjunction.toEquivalence.isEquivalence_functor

/-- When `G₁` is an equivalence, `adj.rightPair` is an equivalence. -/
theorem isEquivalence_rightPair [G₁.IsEquivalence] :
    adj.rightPair.IsEquivalence :=
  adj.pairAdjunction.toEquivalence.isEquivalence_inverse

/-- The induced functor on `ComposableTriple` associated to the left adjoint `(F₀, F₁)`. -/
def leftTriple : ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤ ComposableTriple.{u₂, v₂, w₂, x₂} E :=
  ComposableTriple.mapOfComm adj.left_src adj.left_tgt

/-- The induced functor on `ComposableTriple` associated to the right adjoint `(G₀, G₁)`. -/
def rightTriple : ComposableTriple.{u₂, v₂, w₂, x₂} E ⥤ ComposableTriple.{u₁, v₁, w₁, x₁} D :=
  ComposableTriple.mapOfComm adj.right_src adj.right_tgt

private theorem comp_leftTriple_rightTriple :
    adj.leftTriple ⋙ adj.rightTriple =
      ComposableTriple.mapOfComm adj.left_right_src adj.left_right_tgt :=
  ComposableTriple.mapOfComm_comp _ _ _ _

private theorem comp_rightTriple_leftTriple :
    adj.rightTriple ⋙ adj.leftTriple =
      ComposableTriple.mapOfComm adj.right_left_src adj.right_left_tgt :=
  ComposableTriple.mapOfComm_comp _ _ _ _

/-- `adj.leftTriple` commutes strictly with `ComposableTriple.fstSnd`. -/
theorem leftTriple_comp_fstSnd :
    adj.leftTriple ⋙ ComposableTriple.fstSnd E = ComposableTriple.fstSnd D ⋙ adj.leftPair :=
  ComposableTriple.mapOfComm_comp_fstSnd adj.left_src adj.left_tgt

/-- `adj.leftTriple` commutes strictly with `ComposableTriple.sndThd`. -/
theorem leftTriple_comp_sndThd :
    adj.leftTriple ⋙ ComposableTriple.sndThd E = ComposableTriple.sndThd D ⋙ adj.leftPair :=
  ComposableTriple.mapOfComm_comp_sndThd adj.left_src adj.left_tgt

/-- `adj.rightTriple` commutes strictly with `ComposableTriple.fstSnd`. -/
theorem rightTriple_comp_fstSnd :
    adj.rightTriple ⋙ ComposableTriple.fstSnd D = ComposableTriple.fstSnd E ⋙ adj.rightPair :=
  ComposableTriple.mapOfComm_comp_fstSnd adj.right_src adj.right_tgt

/-- `adj.rightTriple` commutes strictly with `ComposableTriple.sndThd`. -/
theorem rightTriple_comp_sndThd :
    adj.rightTriple ⋙ ComposableTriple.sndThd D = ComposableTriple.sndThd E ⋙ adj.rightPair :=
  ComposableTriple.mapOfComm_comp_sndThd adj.right_src adj.right_tgt

/-- `(adj.leftTriple ⋙ adj.rightTriple)` commutes strictly with `ComposableTriple.fstSnd`. -/
theorem leftTriple_rightTriple_comp_fstSnd :
    (adj.leftTriple ⋙ adj.rightTriple) ⋙ ComposableTriple.fstSnd D =
      ComposableTriple.fstSnd D ⋙ adj.leftPair ⋙ adj.rightPair := by
  rw [Functor.assoc, adj.rightTriple_comp_fstSnd, ← Functor.assoc, adj.leftTriple_comp_fstSnd,
    Functor.assoc]

/-- `(adj.leftTriple ⋙ adj.rightTriple)` commutes strictly with `ComposableTriple.sndThd`. -/
theorem leftTriple_rightTriple_comp_sndThd :
    (adj.leftTriple ⋙ adj.rightTriple) ⋙ ComposableTriple.sndThd D =
      ComposableTriple.sndThd D ⋙ adj.leftPair ⋙ adj.rightPair := by
  rw [Functor.assoc, adj.rightTriple_comp_sndThd, ← Functor.assoc, adj.leftTriple_comp_sndThd,
    Functor.assoc]

/-- `(adj.rightTriple ⋙ adj.leftTriple)` commutes strictly with `ComposableTriple.fstSnd`. -/
theorem rightTriple_leftTriple_comp_fstSnd :
    (adj.rightTriple ⋙ adj.leftTriple) ⋙ ComposableTriple.fstSnd E =
      ComposableTriple.fstSnd E ⋙ adj.rightPair ⋙ adj.leftPair := by
  rw [Functor.assoc, adj.leftTriple_comp_fstSnd, ← Functor.assoc, adj.rightTriple_comp_fstSnd,
    Functor.assoc]

/-- `(adj.rightTriple ⋙ adj.leftTriple)` commutes strictly with `ComposableTriple.sndThd`. -/
theorem rightTriple_leftTriple_comp_sndThd :
    (adj.rightTriple ⋙ adj.leftTriple) ⋙ ComposableTriple.sndThd E =
      ComposableTriple.sndThd E ⋙ adj.rightPair ⋙ adj.leftPair := by
  rw [Functor.assoc, adj.leftTriple_comp_sndThd, ← Functor.assoc, adj.rightTriple_comp_sndThd,
    Functor.assoc]

/-- `adj.leftTriple` commutes strictly with `ComposableTriple.fst`. -/
theorem leftTriple_comp_fst :
    adj.leftTriple ⋙ ComposableTriple.fst E = ComposableTriple.fst D ⋙ F₁ :=
  ComposableTriple.mapOfComm_comp_fst adj.left_src adj.left_tgt

/-- `adj.leftTriple` commutes strictly with `ComposableTriple.snd`. -/
theorem leftTriple_comp_snd :
    adj.leftTriple ⋙ ComposableTriple.snd E = ComposableTriple.snd D ⋙ F₁ :=
  ComposableTriple.mapOfComm_comp_snd adj.left_src adj.left_tgt

/-- `adj.leftTriple` commutes strictly with `ComposableTriple.thd`. -/
theorem leftTriple_comp_thd :
    adj.leftTriple ⋙ ComposableTriple.thd E = ComposableTriple.thd D ⋙ F₁ :=
  ComposableTriple.mapOfComm_comp_thd adj.left_src adj.left_tgt

/-- `adj.rightTriple` commutes strictly with `ComposableTriple.fst`. -/
theorem rightTriple_comp_fst :
    adj.rightTriple ⋙ ComposableTriple.fst D = ComposableTriple.fst E ⋙ G₁ :=
  ComposableTriple.mapOfComm_comp_fst adj.right_src adj.right_tgt

/-- `adj.rightTriple` commutes strictly with `ComposableTriple.snd`. -/
theorem rightTriple_comp_snd :
    adj.rightTriple ⋙ ComposableTriple.snd D = ComposableTriple.snd E ⋙ G₁ :=
  ComposableTriple.mapOfComm_comp_snd adj.right_src adj.right_tgt

/-- `adj.rightTriple` commutes strictly with `ComposableTriple.thd`. -/
theorem rightTriple_comp_thd :
    adj.rightTriple ⋙ ComposableTriple.thd D = ComposableTriple.thd E ⋙ G₁ :=
  ComposableTriple.mapOfComm_comp_thd adj.right_src adj.right_tgt

/-- `(adj.leftTriple ⋙ adj.rightTriple)` commutes strictly with `ComposableTriple.fst`. -/
theorem leftTriple_rightTriple_comp_fst :
    (adj.leftTriple ⋙ adj.rightTriple) ⋙ ComposableTriple.fst D =
      ComposableTriple.fst D ⋙ F₁ ⋙ G₁ := by
  rw [Functor.assoc, adj.rightTriple_comp_fst, ← Functor.assoc, adj.leftTriple_comp_fst,
    Functor.assoc]

/-- `(adj.leftTriple ⋙ adj.rightTriple)` commutes strictly with `ComposableTriple.snd`. -/
theorem leftTriple_rightTriple_comp_snd :
    (adj.leftTriple ⋙ adj.rightTriple) ⋙ ComposableTriple.snd D =
      ComposableTriple.snd D ⋙ F₁ ⋙ G₁ := by
  rw [Functor.assoc, adj.rightTriple_comp_snd, ← Functor.assoc, adj.leftTriple_comp_snd,
    Functor.assoc]

/-- `(adj.leftTriple ⋙ adj.rightTriple)` commutes strictly with `ComposableTriple.thd`. -/
theorem leftTriple_rightTriple_comp_thd :
    (adj.leftTriple ⋙ adj.rightTriple) ⋙ ComposableTriple.thd D =
      ComposableTriple.thd D ⋙ F₁ ⋙ G₁ := by
  rw [Functor.assoc, adj.rightTriple_comp_thd, ← Functor.assoc, adj.leftTriple_comp_thd,
    Functor.assoc]

/-- `(adj.rightTriple ⋙ adj.leftTriple)` commutes strictly with `ComposableTriple.fst`. -/
theorem rightTriple_leftTriple_comp_fst :
    (adj.rightTriple ⋙ adj.leftTriple) ⋙ ComposableTriple.fst E =
      ComposableTriple.fst E ⋙ G₁ ⋙ F₁ := by
  rw [Functor.assoc, adj.leftTriple_comp_fst, ← Functor.assoc, adj.rightTriple_comp_fst,
    Functor.assoc]

/-- `(adj.rightTriple ⋙ adj.leftTriple)` commutes strictly with `ComposableTriple.snd`. -/
theorem rightTriple_leftTriple_comp_snd :
    (adj.rightTriple ⋙ adj.leftTriple) ⋙ ComposableTriple.snd E =
      ComposableTriple.snd E ⋙ G₁ ⋙ F₁ := by
  rw [Functor.assoc, adj.leftTriple_comp_snd, ← Functor.assoc, adj.rightTriple_comp_snd,
    Functor.assoc]

/-- `(adj.rightTriple ⋙ adj.leftTriple)` commutes strictly with `ComposableTriple.thd`. -/
theorem rightTriple_leftTriple_comp_thd :
    (adj.rightTriple ⋙ adj.leftTriple) ⋙ ComposableTriple.thd E =
      ComposableTriple.thd E ⋙ G₁ ⋙ F₁ := by
  rw [Functor.assoc, adj.leftTriple_comp_thd, ← Functor.assoc, adj.rightTriple_comp_thd,
    Functor.assoc]

private def tripleAdjunctionUnit :
    𝟭 (ComposableTriple.{u₁, v₁, w₁, x₁} D) ⟶ adj.leftTriple ⋙ adj.rightTriple :=
  eqToHom (ComposableTriple.mapOfComm_id D).symm ≫
    ComposableTriple.natTransOfComm (D := D) (E := D)
      (F₀ := 𝟭 D) (F₀' := F₀ ⋙ G₀) (F₁ := 𝟭 (LooseArrow D)) (F₁' := F₁ ⋙ G₁)
      rfl rfl adj.left_right_src adj.left_right_tgt
      adj.tight.unit adj.loose.unit adj.unit_src adj.unit_tgt ≫
    eqToHom adj.comp_leftTriple_rightTriple.symm

private def tripleAdjunctionCounit :
    adj.rightTriple ⋙ adj.leftTriple ⟶ 𝟭 (ComposableTriple.{u₂, v₂, w₂, x₂} E) :=
  eqToHom adj.comp_rightTriple_leftTriple ≫
    ComposableTriple.natTransOfComm (D := E) (E := E)
      (F₀ := G₀ ⋙ F₀) (F₀' := 𝟭 E) (F₁ := G₁ ⋙ F₁) (F₁' := 𝟭 (LooseArrow E))
      adj.right_left_src adj.right_left_tgt rfl rfl
      adj.tight.counit adj.loose.counit adj.counit_src adj.counit_tgt ≫
    eqToHom (ComposableTriple.mapOfComm_id E)

private theorem fstSnd_map_tripleAdjunctionUnit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fstSnd D).map (adj.tripleAdjunctionUnit.app X) =
      adj.pairAdjunctionUnit.app ((ComposableTriple.fstSnd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_fstSnd X).symm := by
  dsimp only [tripleAdjunctionUnit, pairAdjunctionUnit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposableTriple.fstSnd_map_natTransOfComm_app]
  simp

private theorem sndThd_map_tripleAdjunctionUnit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.sndThd D).map (adj.tripleAdjunctionUnit.app X) =
      adj.pairAdjunctionUnit.app ((ComposableTriple.sndThd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_sndThd X).symm := by
  dsimp only [tripleAdjunctionUnit, pairAdjunctionUnit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposableTriple.sndThd_map_natTransOfComm_app]
  simp

private theorem fstSnd_map_tripleAdjunctionCounit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.fstSnd E).map (adj.tripleAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_fstSnd Y) ≫
        adj.pairAdjunctionCounit.app ((ComposableTriple.fstSnd E).obj Y) := by
  dsimp only [tripleAdjunctionCounit, pairAdjunctionCounit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposableTriple.fstSnd_map_natTransOfComm_app]
  simp

private theorem sndThd_map_tripleAdjunctionCounit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.sndThd E).map (adj.tripleAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_sndThd Y) ≫
        adj.pairAdjunctionCounit.app ((ComposableTriple.sndThd E).obj Y) := by
  dsimp only [tripleAdjunctionCounit, pairAdjunctionCounit]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map]
  rw [ComposableTriple.sndThd_map_natTransOfComm_app]
  simp

private theorem fst_map_tripleAdjunctionUnit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fst D).map (adj.tripleAdjunctionUnit.app X) =
      adj.loose.unit.app ((ComposableTriple.fst D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_fst X).symm := by
  rw [← ComposableTriple.fstSnd_comp_fst_map, adj.fstSnd_map_tripleAdjunctionUnit_app,
    Functor.map_comp, eqToHom_map, adj.fst_map_pairAdjunctionUnit_app, Category.assoc,
    eqToHom_trans]
  simp [ComposableTriple.fstSnd_comp_fst_obj]

private theorem snd_map_tripleAdjunctionUnit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.snd D).map (adj.tripleAdjunctionUnit.app X) =
      adj.loose.unit.app ((ComposableTriple.snd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_snd X).symm := by
  rw [← ComposableTriple.fstSnd_comp_snd_map, adj.fstSnd_map_tripleAdjunctionUnit_app,
    Functor.map_comp, eqToHom_map, adj.snd_map_pairAdjunctionUnit_app, Category.assoc,
    eqToHom_trans]
  simp [ComposableTriple.fstSnd_comp_snd_obj]

private theorem thd_map_tripleAdjunctionUnit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.thd D).map (adj.tripleAdjunctionUnit.app X) =
      adj.loose.unit.app ((ComposableTriple.thd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_thd X).symm := by
  rw [← ComposableTriple.sndThd_comp_snd_map, adj.sndThd_map_tripleAdjunctionUnit_app,
    Functor.map_comp, eqToHom_map, adj.snd_map_pairAdjunctionUnit_app, Category.assoc,
    eqToHom_trans]
  simp [ComposableTriple.sndThd_comp_snd_obj]

private theorem fst_map_tripleAdjunctionCounit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.fst E).map (adj.tripleAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_fst Y) ≫
        adj.loose.counit.app ((ComposableTriple.fst E).obj Y) := by
  rw [← ComposableTriple.fstSnd_comp_fst_map, adj.fstSnd_map_tripleAdjunctionCounit_app,
    Functor.map_comp, eqToHom_map, adj.fst_map_pairAdjunctionCounit_app, ← Category.assoc,
    eqToHom_trans]
  simp [ComposableTriple.fstSnd_comp_fst_obj]

private theorem snd_map_tripleAdjunctionCounit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.snd E).map (adj.tripleAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_snd Y) ≫
        adj.loose.counit.app ((ComposableTriple.snd E).obj Y) := by
  rw [← ComposableTriple.fstSnd_comp_snd_map, adj.fstSnd_map_tripleAdjunctionCounit_app,
    Functor.map_comp, eqToHom_map, adj.snd_map_pairAdjunctionCounit_app, ← Category.assoc,
    eqToHom_trans]
  simp [ComposableTriple.fstSnd_comp_snd_obj]

private theorem thd_map_tripleAdjunctionCounit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.thd E).map (adj.tripleAdjunctionCounit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_thd Y) ≫
        adj.loose.counit.app ((ComposableTriple.thd E).obj Y) := by
  rw [← ComposableTriple.sndThd_comp_snd_map, adj.sndThd_map_tripleAdjunctionCounit_app,
    Functor.map_comp, eqToHom_map, adj.snd_map_pairAdjunctionCounit_app, ← Category.assoc,
    eqToHom_trans]
  simp [ComposableTriple.sndThd_comp_snd_obj]

/-- The induced adjunction `adj.leftTriple ⊣ adj.rightTriple` on composable triples. -/
def tripleAdjunction : adj.leftTriple ⊣ adj.rightTriple :=
  Adjunction.mkOfUnitCounit
    { unit := adj.tripleAdjunctionUnit
      counit := adj.tripleAdjunctionCounit
      left_triangle := NatTrans.ext (funext fun X => ComposableTriple.hom_ext_of_proj E
        (adj.loose_triangle_left_proj adj.leftTriple_comp_fst adj.leftTriple_rightTriple_comp_fst
          adj.rightTriple_leftTriple_comp_fst adj.tripleAdjunctionUnit adj.tripleAdjunctionCounit
          adj.fst_map_tripleAdjunctionUnit_app adj.fst_map_tripleAdjunctionCounit_app X)
        (adj.loose_triangle_left_proj adj.leftTriple_comp_snd adj.leftTriple_rightTriple_comp_snd
          adj.rightTriple_leftTriple_comp_snd adj.tripleAdjunctionUnit adj.tripleAdjunctionCounit
          adj.snd_map_tripleAdjunctionUnit_app adj.snd_map_tripleAdjunctionCounit_app X)
        (adj.loose_triangle_left_proj adj.leftTriple_comp_thd adj.leftTriple_rightTriple_comp_thd
          adj.rightTriple_leftTriple_comp_thd adj.tripleAdjunctionUnit adj.tripleAdjunctionCounit
          adj.thd_map_tripleAdjunctionUnit_app adj.thd_map_tripleAdjunctionCounit_app X))
      right_triangle := NatTrans.ext (funext fun Y => ComposableTriple.hom_ext_of_proj D
        (adj.loose_triangle_right_proj adj.rightTriple_comp_fst
          adj.leftTriple_rightTriple_comp_fst adj.rightTriple_leftTriple_comp_fst
          adj.tripleAdjunctionUnit adj.tripleAdjunctionCounit
          adj.fst_map_tripleAdjunctionUnit_app adj.fst_map_tripleAdjunctionCounit_app Y)
        (adj.loose_triangle_right_proj adj.rightTriple_comp_snd
          adj.leftTriple_rightTriple_comp_snd adj.rightTriple_leftTriple_comp_snd
          adj.tripleAdjunctionUnit adj.tripleAdjunctionCounit
          adj.snd_map_tripleAdjunctionUnit_app adj.snd_map_tripleAdjunctionCounit_app Y)
        (adj.loose_triangle_right_proj adj.rightTriple_comp_thd
          adj.leftTriple_rightTriple_comp_thd adj.rightTriple_leftTriple_comp_thd
          adj.tripleAdjunctionUnit adj.tripleAdjunctionCounit
          adj.thd_map_tripleAdjunctionUnit_app adj.thd_map_tripleAdjunctionCounit_app Y)) }

/-- Leading-pair projection of the unit of `adj.tripleAdjunction`. -/
theorem fstSnd_map_tripleAdjunction_unit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fstSnd D).map (adj.tripleAdjunction.unit.app X) =
      adj.pairAdjunction.unit.app ((ComposableTriple.fstSnd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_fstSnd X).symm :=
  adj.fstSnd_map_tripleAdjunctionUnit_app X

/-- Trailing-pair projection of the unit of `adj.tripleAdjunction`. -/
theorem sndThd_map_tripleAdjunction_unit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.sndThd D).map (adj.tripleAdjunction.unit.app X) =
      adj.pairAdjunction.unit.app ((ComposableTriple.sndThd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_sndThd X).symm :=
  adj.sndThd_map_tripleAdjunctionUnit_app X

/-- Leading-pair projection of the counit of `adj.tripleAdjunction`. -/
theorem fstSnd_map_tripleAdjunction_counit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.fstSnd E).map (adj.tripleAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_fstSnd Y) ≫
        adj.pairAdjunction.counit.app ((ComposableTriple.fstSnd E).obj Y) :=
  adj.fstSnd_map_tripleAdjunctionCounit_app Y

/-- Trailing-pair projection of the counit of `adj.tripleAdjunction`. -/
theorem sndThd_map_tripleAdjunction_counit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.sndThd E).map (adj.tripleAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_sndThd Y) ≫
        adj.pairAdjunction.counit.app ((ComposableTriple.sndThd E).obj Y) :=
  adj.sndThd_map_tripleAdjunctionCounit_app Y

/-- First projection of the unit of `adj.tripleAdjunction`. -/
theorem fst_map_tripleAdjunction_unit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.fst D).map (adj.tripleAdjunction.unit.app X) =
      adj.loose.unit.app ((ComposableTriple.fst D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_fst X).symm :=
  adj.fst_map_tripleAdjunctionUnit_app X

/-- Second projection of the unit of `adj.tripleAdjunction`. -/
theorem snd_map_tripleAdjunction_unit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.snd D).map (adj.tripleAdjunction.unit.app X) =
      adj.loose.unit.app ((ComposableTriple.snd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_snd X).symm :=
  adj.snd_map_tripleAdjunctionUnit_app X

/-- Third projection of the unit of `adj.tripleAdjunction`. -/
theorem thd_map_tripleAdjunction_unit_app (X : ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (ComposableTriple.thd D).map (adj.tripleAdjunction.unit.app X) =
      adj.loose.unit.app ((ComposableTriple.thd D).obj X) ≫
        eqToHom (Functor.congr_obj adj.leftTriple_rightTriple_comp_thd X).symm :=
  adj.thd_map_tripleAdjunctionUnit_app X

/-- First projection of the counit of `adj.tripleAdjunction`. -/
theorem fst_map_tripleAdjunction_counit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.fst E).map (adj.tripleAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_fst Y) ≫
        adj.loose.counit.app ((ComposableTriple.fst E).obj Y) :=
  adj.fst_map_tripleAdjunctionCounit_app Y

/-- Second projection of the counit of `adj.tripleAdjunction`. -/
theorem snd_map_tripleAdjunction_counit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.snd E).map (adj.tripleAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_snd Y) ≫
        adj.loose.counit.app ((ComposableTriple.snd E).obj Y) :=
  adj.snd_map_tripleAdjunctionCounit_app Y

/-- Third projection of the counit of `adj.tripleAdjunction`. -/
theorem thd_map_tripleAdjunction_counit_app (Y : ComposableTriple.{u₂, v₂, w₂, x₂} E) :
    (ComposableTriple.thd E).map (adj.tripleAdjunction.counit.app Y) =
      eqToHom (Functor.congr_obj adj.rightTriple_leftTriple_comp_thd Y) ≫
        adj.loose.counit.app ((ComposableTriple.thd E).obj Y) :=
  adj.thd_map_tripleAdjunctionCounit_app Y

/-- The unit of `adj.tripleAdjunction` is an isomorphism when the unit of `adj.loose` is an
isomorphism. -/
instance isIso_tripleAdjunction_unit [IsIso adj.loose.unit] :
    IsIso adj.tripleAdjunction.unit := by
  rw [tripleAdjunction, Adjunction.mkOfUnitCounit_unit]
  dsimp only [tripleAdjunctionUnit]
  have := ComposableTriple.isIso_natTransOfComm (D := D) (E := D)
    (F₀ := 𝟭 D) (F₀' := F₀ ⋙ G₀) (F₁ := 𝟭 (LooseArrow D)) (F₁' := F₁ ⋙ G₁)
    rfl rfl adj.left_right_src adj.left_right_tgt adj.tight.unit adj.loose.unit
    adj.unit_src adj.unit_tgt
  infer_instance

/-- The counit of `adj.tripleAdjunction` is an isomorphism when the counit of `adj.loose` is an
isomorphism. -/
instance isIso_tripleAdjunction_counit [IsIso adj.loose.counit] :
    IsIso adj.tripleAdjunction.counit := by
  rw [tripleAdjunction, Adjunction.mkOfUnitCounit_counit]
  dsimp only [tripleAdjunctionCounit]
  have := ComposableTriple.isIso_natTransOfComm (D := E) (E := E)
    (F₀ := G₀ ⋙ F₀) (F₀' := 𝟭 E) (F₁ := G₁ ⋙ F₁) (F₁' := 𝟭 (LooseArrow E))
    adj.right_left_src adj.right_left_tgt rfl rfl adj.tight.counit adj.loose.counit
    adj.counit_src adj.counit_tgt
  infer_instance

/-- When `F₁` is an equivalence, `adj.leftTriple` is an equivalence. -/
theorem isEquivalence_leftTriple [F₁.IsEquivalence] :
    adj.leftTriple.IsEquivalence :=
  adj.tripleAdjunction.toEquivalence.isEquivalence_functor

/-- When `G₁` is an equivalence, `adj.rightTriple` is an equivalence. -/
theorem isEquivalence_rightTriple [G₁.IsEquivalence] :
    adj.rightTriple.IsEquivalence :=
  adj.tripleAdjunction.toEquivalence.isEquivalence_inverse

end PairAndTriple

end CompatibleAdjunction

end CompatibleAdjunction

end TauCeti.LooseArrow
