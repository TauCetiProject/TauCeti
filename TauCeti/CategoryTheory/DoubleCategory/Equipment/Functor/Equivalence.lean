/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.FiberEquivalence
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax

/-!
# Hom-category criterion for equivalences of equipments

A pseudo double functor `F : D ⟶ E` out of an equipment `D` into a pseudo double category `E`
whose source–target functor `PseudoDoubleCategory.srcTgt E` is an isofibration (in particular, any
equipment `E`, via `IsEquipment.isFibered_srcTgt` and `Functor.IsIsofibration.of_isFibered`)
extends to an equivalence in `DblCat` iff its underlying tight functor `F.toFunctor` is an
equivalence of categories and every induced functor `F.toPrelaxDoubleFunctor.mapHomFunctor a b` on
globular hom-categories is an equivalence.

Because `F` is a pseudo double functor, it preserves all companions and conjoints chosen in `D`,
and therefore preserves all `srcTgt`-cartesian cells without assuming `IsEquipment E`. Applying
the fibered equivalence criterion in
`TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.FiberEquivalence` yields the equivalence.

Sharpness counterexamples showing that neither implication holds for arbitrary pseudo double
categories live in `TauCeti.Examples.CategoryTheory.DoubleCategory.LocalEquivalence`.

## Main declarations

* `TauCeti.DblCat.isCartesian_mapLooseArrow_map_of_isEquipment`: a pseudo double functor out of an
  equipment preserves `srcTgt`-cartesian morphisms without assuming the target is an equipment.
* `TauCeti.DblCat.equivalenceOfMapHomFunctorOfIsEquipment`: constructs an equivalence in `DblCat`
  from a pseudo double functor out of an equipment into a pseudo double category with isofibration
  `srcTgt` that is an equivalence on tight and globular hom-categories.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`: Shulman's hom-category criterion
  for equivalences out of an equipment into a pseudo double category with isofibration `srcTgt`
  (in particular, between equipments).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x

namespace TauCeti.DblCat

open CategoryTheory

/-- A pseudo double functor out of an equipment preserves `srcTgt`-cartesian morphisms, without
requiring the target pseudo double category to be an equipment. -/
theorem isCartesian_mapLooseArrow_map_of_isEquipment {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] (F : D ⟶ E) {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have hsc : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
  subst_hom_lift (PseudoDoubleCategory.srcTgt D) u φ
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨c, d, n⟩
  rcases φ with ⟨f, g, α⟩
  have : IsCartesianCell α := (isCartesianCell_iff_isStronglyCartesian α).mpr hsc
  have : IsCartesianCell (F.mapCell α) :=
    F.toLax.isCartesianCell_mapCell_of_companion_of_conjoint
      (Companion.choose f) (Conjoint.choose g)
      (F.mapCompanion (Companion.choose f)) (F.mapConjoint (Conjoint.choose g)) α
  have hsc' : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom (F.map f) (F.map g))
      (⟨F.map f, F.map g, F.mapCell α⟩ :
        (⟨F.obj a, F.obj b, F.mapLoose m⟩ : LooseArrow E) ⟶
          ⟨F.obj c, F.obj d, F.mapLoose n⟩) :=
    IsCartesianCell.isStronglyCartesian (F.mapCell α)
  rw [PrelaxDoubleFunctor.mapLooseArrow_map]
  exact @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
    _ _ _ _ _ _ _ _ _ _ _ hsc'

/-- Construct an equivalence in `DblCat` from a pseudo double functor `F : D ⟶ E` out of an
equipment into a pseudo double category with isofibration `srcTgt E` that is an equivalence on
the tight category and on every globular hom-category (Shulman [Sh, Corollary 7.9]). -/
noncomputable def equivalenceOfMapHomFunctorOfIsEquipment {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hhom : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  equivalenceOfMapHomFunctor F (fun u φ => isCartesian_mapLooseArrow_map_of_isEquipment F u φ) hhom

/-- The forward pseudo double functor of `equivalenceOfMapHomFunctorOfIsEquipment F hhom` is `F`.
-/
@[simp]
theorem equivalenceOfMapHomFunctorOfIsEquipment_hom {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hhom : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctorOfIsEquipment F hhom).hom = F :=
  equivalenceOfMapHomFunctor_hom F
    (fun u φ => isCartesian_mapLooseArrow_map_of_isEquipment F u φ) hhom

/-- A pseudo double functor `F : D ⟶ E` out of an equipment into a pseudo double category whose
source–target functor is an isofibration (in particular, any equipment) extends to an equivalence
in `DblCat` iff its tight functor is an equivalence and every induced functor on globular
hom-categories is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [(PseudoDoubleCategory.srcTgt E).IsIsofibration] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.isEquivalence_hom_toFunctor, fun a b => e.isEquivalence_hom_mapHomFunctor a b⟩
  · rintro ⟨_, hhom⟩
    exact ⟨equivalenceOfMapHomFunctorOfIsEquipment F hhom,
      equivalenceOfMapHomFunctorOfIsEquipment_hom F hhom⟩

end TauCeti.DblCat
