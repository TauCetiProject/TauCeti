/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.FiberEquivalence

/-!
# Equivalences between equipments via hom-categories

A pseudo double functor `F : D ⟶ E` between equipments automatically preserves cartesian morphisms
of loose arrows, and both source–target projections `srcTgt D` and `srcTgt E` are fibrations (hence
prefibered and isofibrations). Therefore `F` extends to an equivalence in `DblCat` iff its
underlying tight functor `F.toFunctor` is an equivalence of categories and each induced functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` on
globular hom-categories is an equivalence.

## Main results

* `TauCeti.DblCat.equivalenceOfMapHomFunctorOfIsEquipment`: construct an equivalence in `DblCat`
  between equipments from a pseudo double functor that is an equivalence on tight categories and
  all globular hom-categories.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`: Shulman's Corollary 7.9.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Corollary 7.9.
-/

public section

universe u v w x

namespace TauCeti.DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}} [IsEquipment D] [IsEquipment E]

/-- Extend a pseudo double functor between equipments that is an equivalence on tight categories
and on every globular hom-category to an equivalence in `DblCat` (Shulman [Sh, Corollary 7.9]). -/
noncomputable def equivalenceOfMapHomFunctorOfIsEquipment (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  equivalenceOfMapHomFunctor F
    (fun u φ _ =>
      have := F.isStronglyCartesian_mapLooseArrow_map u φ
      inferInstance)
    hfib

@[simp]
theorem equivalenceOfMapHomFunctorOfIsEquipment_hom (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctorOfIsEquipment F hfib).hom = F :=
  equivalenceOfMapHomFunctor_hom F
    (fun u φ _ =>
      have := F.isStronglyCartesian_mapLooseArrow_map u φ
      inferInstance)
    hfib

@[simp]
theorem equivalenceOfMapHomFunctorOfIsEquipment_toTight (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctorOfIsEquipment F hfib).toTight = F.toFunctor.asEquivalence :=
  equivalenceOfMapHomFunctor_toTight F
    (fun u φ _ =>
      have := F.isStronglyCartesian_mapLooseArrow_map u φ
      inferInstance)
    hfib

@[simp]
theorem equivalenceOfMapHomFunctorOfIsEquipment_toLooseArrow (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctorOfIsEquipment F hfib).toLooseArrow =
      (Functor.CompatibleEquivalence.ofMapSquare
        (e₀ := F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence)
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
        (fun u φ _ =>
          have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
              ((F.toFunctor.prod F.toFunctor).map u)
              (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
            F.isStronglyCartesian_mapLooseArrow_map u φ
          inferInstanceAs ((PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u)
            (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)))
        fun ⟨a, b⟩ =>
          (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mpr (hfib a b)).equiv :=
  equivalenceOfMapHomFunctor_toLooseArrow F _ hfib

/-- A pseudo double functor between equipments is the forward part of an equivalence in `DblCat`
iff its underlying tight functor is an equivalence of categories and each induced functor on
globular hom-categories is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨fun ⟨e, he⟩ => he ▸ ⟨e.isEquivalence_hom_toFunctor,
      isEquivalence_mapHomFunctor_of_equivalence e⟩,
    fun ⟨_, hfib⟩ => ⟨equivalenceOfMapHomFunctorOfIsEquipment F hfib,
      equivalenceOfMapHomFunctorOfIsEquipment_hom F hfib⟩⟩

end TauCeti.DblCat
