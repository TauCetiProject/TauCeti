/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Fiberwise equivalences in `DblCat`

This module bridges `DblCat.CompatibleEquivalences` with
`CategoryTheory.Functor.CompatibleEquivalence` for the source–target functor `srcTgt`, and
derives the fiberwise detection criterion for equivalences in `DblCat`:

* `TauCeti.DblCat.CompatibleEquivalences.toFiberCompatibleEquivalence` and
  `TauCeti.DblCat.CompatibleEquivalences.ofFiberCompatibleEquivalence`: translate between unpacked
  double equivalences and compatible equivalences over `srcTgt`.
* `TauCeti.DblCat.isEquivalence_mapHomFunctor_of_equivalence`: when `srcTgt D` is an isofibration,
  any equivalence `e : D ≃ E` in `DblCat` induces equivalences on all globular hom-categories
  `LooseHom a b`.
* `TauCeti.DblCat.equivalenceOfMapHomFunctor`: construct an equivalence in `DblCat` from a
  cartesian pseudo double functor that is an equivalence on tight categories and all globular
  hom-categories (when `srcTgt D` is prefibered and `srcTgt E` is an isofibration).
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isPreFibered`: full characterization when
  `srcTgt D` is prefibered and both `srcTgt D` and `srcTgt E` are isofibrations.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5 and 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

private theorem CompatibleEquivalences.functor_comp_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.functor ⋙ PseudoDoubleCategory.srcTgt E =
      PseudoDoubleCategory.srcTgt D ⋙ (C.tight.prod C.tight).functor := by
  rw [C.looseArrow_functor, CategoryTheory.Equivalence.prod_functor, C.tight_functor]
  exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt

private theorem CompatibleEquivalences.inverse_comp_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse :=
  congrArg₂ Functor.prod' C.inverse_src C.inverse_tgt

/-- View unpacked compatible equivalences for `F : D ⟶ E` as a `Functor.CompatibleEquivalence`
between the source–target projections `srcTgt D` and `srcTgt E` over `C.tight.prod C.tight`. -/
def CompatibleEquivalences.toFiberCompatibleEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := C.functor_comp_srcTgt
  inverse_comp := C.inverse_comp_srcTgt
  unit_isHomLift X :=
    (LooseArrow.isHomLift_srcTgt_iff_heq rfl
      (Functor.congr_obj (Functor.comp_square C.functor_comp_srcTgt C.inverse_comp_srcTgt) X)
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X)).mpr
      ⟨C.unitIso_hom_left X, C.unitIso_hom_right X⟩
  counit_isHomLift Y :=
    (LooseArrow.isHomLift_srcTgt_iff_heq
      (Functor.congr_obj (Functor.comp_square C.inverse_comp_srcTgt C.functor_comp_srcTgt) Y)
      rfl
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y)).mpr
      ⟨C.counitIso_hom_left Y, C.counitIso_hom_right Y⟩

@[simp]
theorem CompatibleEquivalences.toFiberCompatibleEquivalence_equiv {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.toFiberCompatibleEquivalence.equiv = C.looseArrow :=
  (rfl)

/-- Recover unpacked compatible equivalences for `F : D ⟶ E` from a
`Functor.CompatibleEquivalence` between `srcTgt D` and `srcTgt E` over `e₀.prod e₀`. -/
def CompatibleEquivalences.ofFiberCompatibleEquivalence {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := e.equiv
  tight_functor := ht
  looseArrow_functor := hl
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) e.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) e.inverse_comp
  unitIso_hom_left X :=
    ((LooseArrow.isHomLift_srcTgt_iff_heq rfl
      (Functor.congr_obj (Functor.comp_square e.functor_comp e.inverse_comp) X)
      ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (e.equiv.unit.app X)).mp (e.unit_isHomLift X)).1
  unitIso_hom_right X :=
    ((LooseArrow.isHomLift_srcTgt_iff_heq rfl
      (Functor.congr_obj (Functor.comp_square e.functor_comp e.inverse_comp) X)
      ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (e.equiv.unit.app X)).mp (e.unit_isHomLift X)).2

@[simp]
theorem CompatibleEquivalences.ofFiberCompatibleEquivalence_tight {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence e₀ ht e hl).tight = e₀ :=
  (rfl)

@[simp]
theorem CompatibleEquivalences.ofFiberCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence e₀ ht e hl).looseArrow = e.equiv :=
  (rfl)

/-- When `srcTgt D` is an isofibration, every equivalence in `DblCat` induces an equivalence on
each globular hom-category `LooseHom a b`. -/
theorem isEquivalence_mapHomFunctor_of_equivalence
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  refine (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mp ?_
  have h := e.toCompatibleEquivalences.toFiberCompatibleEquivalence.isEquivalence_mapSquare (a, b)
  have key : ∀ {F₁ F₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E},
      F₁ = F₂ → f₁ = f₂ →
      ∀ (w₁ : F₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
        (w₂ : F₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
      (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
        (Functor.Fiber.mapSquare w₂ (a, b)).IsEquivalence := by
    rintro _ _ _ _ rfl rfl _ _ hw
    exact hw
  exact key
    (by
      rw [CompatibleEquivalences.toFiberCompatibleEquivalence_equiv,
        e.toCompatibleEquivalences_looseArrow, e.toLooseArrow_functor])
    (by
      rw [CategoryTheory.Equivalence.prod_functor,
        e.toCompatibleEquivalences_tight, e.toTight_functor])
    _ _ h

/-- Build unpacked compatible equivalences for a cartesian pseudo double functor `F : D ⟶ E`
that is an equivalence on tight categories and on every globular hom-category. -/
noncomputable def compatibleEquivalencesOfMapHomFunctor
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  CompatibleEquivalences.ofFiberCompatibleEquivalence
    F.toFunctor.asEquivalence rfl
    (Functor.CompatibleEquivalence.ofMapSquare
      (e₀ := F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence)
      F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart
      fun ⟨a, b⟩ => (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mpr (hfib a b))
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)

@[simp]
theorem compatibleEquivalencesOfMapHomFunctor_tight
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (compatibleEquivalencesOfMapHomFunctor F hcart hfib).tight = F.toFunctor.asEquivalence :=
  CompatibleEquivalences.ofFiberCompatibleEquivalence_tight _ _ _ _

@[simp]
theorem compatibleEquivalencesOfMapHomFunctor_looseArrow
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (compatibleEquivalencesOfMapHomFunctor F hcart hfib).looseArrow =
      (Functor.CompatibleEquivalence.ofMapSquare
        (e₀ := F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence)
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart
        fun ⟨a, b⟩ =>
          (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mpr (hfib a b)).equiv :=
  CompatibleEquivalences.ofFiberCompatibleEquivalence_looseArrow _ _ _ _

/-- Extend a cartesian pseudo double functor `F : D ⟶ E` that is an equivalence on tight categories
and on every globular hom-category to an equivalence in `DblCat`. -/
noncomputable def equivalenceOfMapHomFunctor
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  (compatibleEquivalencesOfMapHomFunctor F hcart hfib).toEquivalence

@[simp]
theorem equivalenceOfMapHomFunctor_hom
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctor F hcart hfib).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

@[simp]
theorem equivalenceOfMapHomFunctor_toTight
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctor F hcart hfib).toTight = F.toFunctor.asEquivalence :=
  (CompatibleEquivalences.toEquivalence_toTight _).trans
    (compatibleEquivalencesOfMapHomFunctor_tight F hcart hfib)

@[simp]
theorem equivalenceOfMapHomFunctor_toLooseArrow
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctor F hcart hfib).toLooseArrow =
      (Functor.CompatibleEquivalence.ofMapSquare
        (e₀ := F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence)
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart
        fun ⟨a, b⟩ =>
          (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mpr (hfib a b)).equiv :=
  (CompatibleEquivalences.toEquivalence_toLooseArrow _).trans
    (compatibleEquivalencesOfMapHomFunctor_looseArrow F hcart hfib)

/-- When `srcTgt D` is prefibered and both `srcTgt D` and `srcTgt E` are isofibrations, a pseudo
double functor `F : D ⟶ E` is the forward part of an equivalence in `DblCat` iff its tight functor
is an equivalence, `F.mapLooseArrow` preserves cartesian morphisms, and every induced functor on
globular hom-categories is an equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isPreFibered
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        (∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
            (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.isEquivalence_hom_toFunctor, ?_, isEquivalence_mapHomFunctor_of_equivalence e⟩
    intro R S X Y u φ _
    have h := e.toCompatibleEquivalences.toFiberCompatibleEquivalence.isCartesian_map u φ
    rw [CompatibleEquivalences.toFiberCompatibleEquivalence_equiv,
      e.toCompatibleEquivalences_tight, e.toCompatibleEquivalences_looseArrow] at h
    exact h
  · rintro ⟨_, hcart, hfib⟩
    exact ⟨equivalenceOfMapHomFunctor F hcart hfib,
      equivalenceOfMapHomFunctor_hom F hcart hfib⟩

end TauCeti.DblCat
