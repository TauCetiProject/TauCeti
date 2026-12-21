/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Hom-category characterization of equivalences between equipments

This module connects the globular hom-category functors `PrelaxDoubleFunctor.mapHomFunctor a b`
with the fiber functors `Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)` induced by
a double functor over the source–target projection `PseudoDoubleCategory.srcTgt`.

For lax double functors between equipments, cartesian preservation gives the fiberwise detection
criteria on `LooseArrow` (Shulman [Sh, Proposition 7.5]): faithfulness, fullness, and equivalence
on `LooseArrow` follow from the corresponding properties on the tight category and on every
globular hom-category.

Bridging `DblCat.CompatibleEquivalences` with `Functor.CompatibleEquivalence` yields Shulman's
hom-category characterization of equivalences between equipments [Sh, Corollary 7.9, with
Propositions 7.5 and 7.7]: a pseudo double functor `F : D ⟶ E` between equipments is part of an
equivalence in `DblCat` (equivalently, in `EquipCat`) if and only if its underlying tight functor
is an equivalence of categories and every induced globular hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an
equivalence.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare`,
  `TauCeti.PrelaxDoubleFunctor.faithful_mapSquare_iff_mapHomFunctor`,
  `TauCeti.PrelaxDoubleFunctor.full_mapSquare_iff_mapHomFunctor`,
  `TauCeti.PrelaxDoubleFunctor.essSurj_mapSquare_iff_mapHomFunctor`, and
  `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_mapHomFunctor`: strict comparison
  between `Functor.Fiber.mapSquare` and `mapHomFunctor`.
* `TauCeti.PrelaxDoubleFunctor.essSurj_mapLooseArrow`: essential surjectivity on `LooseArrow`
  when the target projection is an isofibration.
* `TauCeti.LaxDoubleFunctor.isCartesian_mapLooseArrow_map`,
  `TauCeti.LaxDoubleFunctor.faithful_mapLooseArrow`,
  `TauCeti.LaxDoubleFunctor.full_mapLooseArrow`, and
  `TauCeti.LaxDoubleFunctor.isEquivalence_mapLooseArrow`: fiberwise detection on `LooseArrow` for
  lax double functors between equipments.
* `TauCeti.DblCat.CompatibleEquivalences.toFibered` and
  `TauCeti.DblCat.CompatibleEquivalences.ofFibered`: equivalence bridge between
  `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence`.
* `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`: forward direction using
  only that `srcTgt D` is an isofibration.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom`: characterization
  of equivalences between equipments by tight and hom-category equivalences.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

/-! ### Fiber functors versus globular hom-category functors -/

namespace PrelaxDoubleFunctor

section FiberComparison

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under the canonical inclusions `LooseArrow.looseHomToFiber`, the fiber functor induced by
`F.mapLooseArrow_comp_srcTgt` agrees strictly with `F.mapHomFunctor`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun {m n} α =>
    LooseArrow.fiber_hom_hext rfl rfl (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b)) (by
      dsimp only [CategoryTheory.Functor.comp_map, Functor.Fiber.mapSquare,
        Functor.Fiber.inducedFunctor, LooseArrow.looseHomToFiber, mapHomFunctor, mapLooseArrow]
      rw [mapGlobular_def]
      exact (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm)

private theorem mapHomFunctor_eq_conj (F : PrelaxDoubleFunctor D E) (a b : D) :
    F.mapHomFunctor a b =
      LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
  rw [← Functor.assoc, F.looseHomToFiber_comp_mapSquare a b, Functor.assoc,
    LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id]

private theorem mapSquare_eq_conj (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      LooseArrow.fiberToLooseHom a b ⋙
        F.mapHomFunctor a b ⋙
        LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  rw [← F.looseHomToFiber_comp_mapSquare a b, ← Functor.assoc,
    LooseArrow.fiberToLooseHom_comp_looseHomToFiber, Functor.id_comp]

/-- The fiber functor of `F.mapLooseArrow_comp_srcTgt` over `(a, b)` is faithful iff
`F.mapHomFunctor a b` is faithful. -/
theorem faithful_mapSquare_iff_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Faithful ↔
      (F.mapHomFunctor a b).Faithful := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _; rw [F.mapHomFunctor_eq_conj a b]; infer_instance
  · intro _; rw [F.mapSquare_eq_conj a b]; infer_instance

/-- The fiber functor of `F.mapLooseArrow_comp_srcTgt` over `(a, b)` is full iff
`F.mapHomFunctor a b` is full. -/
theorem full_mapSquare_iff_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Full ↔
      (F.mapHomFunctor a b).Full := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _; rw [F.mapHomFunctor_eq_conj a b]; infer_instance
  · intro _; rw [F.mapSquare_eq_conj a b]; infer_instance

/-- The fiber functor of `F.mapLooseArrow_comp_srcTgt` over `(a, b)` is essentially surjective iff
`F.mapHomFunctor a b` is essentially surjective. -/
theorem essSurj_mapSquare_iff_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).EssSurj ↔
      (F.mapHomFunctor a b).EssSurj := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _; rw [F.mapHomFunctor_eq_conj a b]; infer_instance
  · intro _; rw [F.mapSquare_eq_conj a b]; infer_instance

/-- The fiber functor of `F.mapLooseArrow_comp_srcTgt` over `(a, b)` is an equivalence iff
`F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _; rw [F.mapHomFunctor_eq_conj a b]; infer_instance
  · intro _; rw [F.mapSquare_eq_conj a b]; infer_instance

/-- If `srcTgt E` is an isofibration, `F.toFunctor` is essentially surjective, and each
`F.mapHomFunctor a b` is essentially surjective, then `F.mapLooseArrow` is essentially
surjective. -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] [F.toFunctor.EssSurj]
    (h : ∀ a b : D, (F.mapHomFunctor a b).EssSurj) :
    F.mapLooseArrow.EssSurj := by
  have : (F.toFunctor.prod F.toFunctor).EssSurj :=
    ⟨fun X => ⟨(F.toFunctor.objPreimage X.1, F.toFunctor.objPreimage X.2),
      ⟨(F.toFunctor.objObjPreimageIso X.1).prod (F.toFunctor.objObjPreimageIso X.2)⟩⟩⟩
  exact Functor.essSurj_of_mapSquare F.mapLooseArrow_comp_srcTgt fun ⟨a, b⟩ =>
    (F.essSurj_mapSquare_iff_mapHomFunctor a b).mpr (h a b)

end FiberComparison

end PrelaxDoubleFunctor

/-! ### Fiberwise detection on `LooseArrow` for lax double functors between equipments -/

namespace LaxDoubleFunctor

section FiberCriteria

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax double functor between equipments sends cartesian morphisms for `srcTgt D` to cartesian
morphisms for `srcTgt E`. -/
instance isCartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : LaxDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian _ u φ
  have := F.isStronglyCartesian_mapLooseArrow_map u φ
  exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _

/-- A lax double functor between equipments that is faithful on tight arrows and on all globular
hom-categories is faithful on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem faithful_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    ⟨fun heq => Prod.ext
      (F.toFunctor.map_injective (congrArg Prod.fst heq))
      (F.toFunctor.map_injective (congrArg Prod.snd heq))⟩
  exact Functor.faithful_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.faithful_mapSquare_iff_mapHomFunctor a b).mpr (h a b)

/-- A lax double functor between equipments that is full on tight arrows and on all globular
hom-categories is full on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem full_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : (F.toFunctor.prod F.toFunctor).Full :=
    ⟨fun g => ⟨(F.toFunctor.preimage g.1, F.toFunctor.preimage g.2), by
      ext <;> exact F.toFunctor.map_preimage _⟩⟩
  exact Functor.full_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.full_mapSquare_iff_mapHomFunctor a b).mpr (h a b)

/-- A lax double functor between equipments that is an equivalence on tight categories and on all
globular hom-categories is an equivalence on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem isEquivalence_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
  have : (F.toFunctor.prod F.toFunctor).IsEquivalence :=
    (F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_mapHomFunctor a b).mpr (h a b)

end FiberCriteria

end LaxDoubleFunctor

/-! ### Bridging `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence` -/

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

/-- The inverse loose-arrow functor of `C` commutes strictly with `srcTgt` and the product of
the inverse tight functor. -/
theorem CompatibleEquivalences.toFibered_inverse_comp {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse :=
  CategoryTheory.Functor.ext
    (fun Y => Prod.ext (CategoryTheory.Functor.congr_obj C.inverse_src Y)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y))
    fun Y₁ Y₂ φ => by
      refine Prod.ext ?_ ?_
      · simp only [prod_comp, eqToHom_fst]
        exact CategoryTheory.Functor.congr_hom C.inverse_src φ
      · simp only [prod_comp, eqToHom_snd]
        exact CategoryTheory.Functor.congr_hom C.inverse_tgt φ

/-- The loose-arrow unit of `C` lifts the product of the tight unit along `srcTgt`. -/
theorem CompatibleEquivalences.toFibered_unit_isHomLift {F : D ⟶ E}
    (C : CompatibleEquivalences F) (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) := by
  have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
      PseudoDoubleCategory.src D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
  have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
      PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
  have hinj : (C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D).obj
      (C.looseArrow.functor.obj X) = (C.tight.prod C.tight).inverse.obj
      ((C.tight.prod C.tight).functor.obj ((PseudoDoubleCategory.srcTgt D).obj X)) :=
    Prod.ext
      ((CategoryTheory.Functor.congr_obj C.inverse_src _).trans
        (congrArg C.tight.inverse.obj (CategoryTheory.Functor.congr_obj hsrc X)))
      ((CategoryTheory.Functor.congr_obj C.inverse_tgt _).trans
        (congrArg C.tight.inverse.obj (CategoryTheory.Functor.congr_obj htgt X)))
  refine CategoryTheory.IsHomLift.of_fac _ _ _ rfl hinj ?_
  have hcomp_eqToHom : ∀ {a b c : D} (f : a ⟶ b) (h : b = c), f ≍ f ≫ eqToHom h := by
    rintro _ _ _ f rfl; simp
  refine Prod.ext ?_ ?_
  · rw [eqToHom_refl, Category.id_comp, prod_comp]
    apply eq_of_heq
    rw [eqToHom_fst]
    exact (C.unitIso_hom_left X).symm.trans (hcomp_eqToHom _ _)
  · rw [eqToHom_refl, Category.id_comp, prod_comp]
    apply eq_of_heq
    rw [eqToHom_snd]
    exact (C.unitIso_hom_right X).symm.trans (hcomp_eqToHom _ _)

/-- The loose-arrow counit of `C` lifts the product of the tight counit along `srcTgt`. -/
theorem CompatibleEquivalences.toFibered_counit_isHomLift {F : D ⟶ E}
    (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) := by
  have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
      PseudoDoubleCategory.src D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
  have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
      PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
  have hdom : (C.looseArrow.functor ⋙ PseudoDoubleCategory.srcTgt E).obj
      (C.looseArrow.inverse.obj Y) = (C.tight.prod C.tight).functor.obj
      ((C.tight.prod C.tight).inverse.obj ((PseudoDoubleCategory.srcTgt E).obj Y)) :=
    Prod.ext
      ((CategoryTheory.Functor.congr_obj hsrc _).trans
        (congrArg C.tight.functor.obj (CategoryTheory.Functor.congr_obj C.inverse_src Y)))
      ((CategoryTheory.Functor.congr_obj htgt _).trans
        (congrArg C.tight.functor.obj (CategoryTheory.Functor.congr_obj C.inverse_tgt Y)))
  refine CategoryTheory.IsHomLift.of_fac _ _ _ hdom rfl ?_
  have heqToHom_comp : ∀ {a b c : E} (h : a = b) (f : b ⟶ c), f ≍ eqToHom h ≫ f := by
    rintro _ _ _ rfl f; simp
  refine Prod.ext ?_ ?_
  · rw [eqToHom_refl, Category.comp_id, prod_comp]
    apply eq_of_heq
    rw [eqToHom_fst]
    exact (C.counitIso_hom_left Y).symm.trans (heqToHom_comp _ _)
  · rw [eqToHom_refl, Category.comp_id, prod_comp]
    apply eq_of_heq
    rw [eqToHom_snd]
    exact (C.counitIso_hom_right Y).symm.trans (heqToHom_comp _ _)

/-- View unpacked double-equivalence data as a fibered-category `CompatibleEquivalence` over
`C.tight.prod C.tight`. Exposed so `equiv` reduces in round-trip and fiber-square statements. -/
@[expose]
def CompatibleEquivalences.toFibered {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    rw [C.looseArrow_functor, Equivalence.prod_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := C.toFibered_inverse_comp
  unit_isHomLift := C.toFibered_unit_isHomLift
  counit_isHomLift := C.toFibered_counit_isHomLift

@[simp]
theorem CompatibleEquivalences.toFibered_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFibered.equiv = C.looseArrow :=
  (rfl)

/-- Build `DblCat.CompatibleEquivalences` from a tight equivalence and a fibered-category
`CompatibleEquivalence` over `tight.prod tight`. Exposed so `tight` and `looseArrow` reduce in
round-trip lemmas. -/
@[expose]
def CompatibleEquivalences.ofFibered {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (htight : tight.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hloose : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := tight
  looseArrow := e.equiv
  tight_functor := htight
  looseArrow_functor := hloose
  inverse_src := by
    have h := congrArg (· ⋙ CategoryTheory.Prod.fst D D) e.inverse_comp
    exact (Functor.assoc _ _ _).symm.trans (h.trans (Functor.assoc _ _ _))
  inverse_tgt := by
    have h := congrArg (· ⋙ CategoryTheory.Prod.snd D D) e.inverse_comp
    exact (Functor.assoc _ _ _).symm.trans (h.trans (Functor.assoc _ _ _))
  unitIso_hom_left X := by
    have := e.unit_isHomLift X
    have hfac := CategoryTheory.IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
      ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (e.equiv.unit.app X)
    have hfst := congrArg Prod.fst hfac
    simp only [prod_comp, eqToHom_fst] at hfst
    exact (conj_eqToHom_iff_heq' _ _ _ _).mp hfst
  unitIso_hom_right X := by
    have := e.unit_isHomLift X
    have hfac := CategoryTheory.IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
      ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (e.equiv.unit.app X)
    have hsnd := congrArg Prod.snd hfac
    simp only [prod_comp, eqToHom_snd] at hsnd
    exact (conj_eqToHom_iff_heq' _ _ _ _).mp hsnd

@[simp]
theorem CompatibleEquivalences.ofFibered_tight {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (htight : tight.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hloose : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFibered tight htight e hloose).tight = tight :=
  (rfl)

@[simp]
theorem CompatibleEquivalences.ofFibered_looseArrow {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (htight : tight.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hloose : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFibered tight htight e hloose).looseArrow = e.equiv :=
  (rfl)

@[simp]
theorem CompatibleEquivalences.toFibered_ofFibered {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (htight : tight.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hloose : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFibered tight htight e hloose).toFibered = e :=
  Functor.CompatibleEquivalence.ext rfl

@[simp]
theorem CompatibleEquivalences.ofFibered_toFibered {F : D ⟶ E} (C : CompatibleEquivalences F) :
    CompatibleEquivalences.ofFibered C.tight C.tight_functor C.toFibered C.looseArrow_functor = C :=
  CompatibleEquivalences.ext rfl rfl

end DblCat

end TauCeti

/-! ### Hom-category characterization of equivalences between equipments (Corollary 7.9) -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

/-- The forward functor of a double equivalence out of a pseudo double category whose
source–target projection is an isofibration (in particular, any equipment) induces an equivalence
on every globular hom-category. -/
theorem isEquivalence_mapHomFunctor {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let f : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (e.toTight.prod e.toTight) :=
    { equiv := e.toLooseArrow
      functor_comp := e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      inverse_comp := by
        simpa only [DblCat.CompatibleEquivalences.toFibered_equiv,
          toCompatibleEquivalences_tight, toCompatibleEquivalences_looseArrow] using
          e.toCompatibleEquivalences.toFibered.inverse_comp
      unit_isHomLift := fun x => by
        have h := e.toCompatibleEquivalences.toFibered.unit_isHomLift x
        rw [DblCat.CompatibleEquivalences.toFibered_equiv,
          toCompatibleEquivalences_tight, toCompatibleEquivalences_looseArrow] at h
        exact h
      counit_isHomLift := fun y => by
        have h := e.toCompatibleEquivalences.toFibered.counit_isHomLift y
        rw [DblCat.CompatibleEquivalences.toFibered_equiv,
          toCompatibleEquivalences_tight, toCompatibleEquivalences_looseArrow] at h
        exact h }
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_mapHomFunctor a b).mp
    (f.isEquivalence_mapSquare (a, b))

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti

open CategoryTheory

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

/-- Construct compatible equivalence data for a pseudo double functor between equipments from
equivalences on the tight category and on all globular hom-categories
(Shulman [Sh, Corollary 7.9]). -/
noncomputable def CompatibleEquivalences.ofIsEquivalenceTightAndHom
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  CompatibleEquivalences.ofFibered F.toFunctor.asEquivalence rfl
    (Functor.CompatibleEquivalence.ofMapSquare
      (e₀ := F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence)
      F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      (fun u φ => F.toLax.isCartesian_mapLooseArrow_map u φ)
      fun ⟨a, b⟩ =>
        (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_mapHomFunctor a b).mpr (h a b))
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)

@[simp]
theorem CompatibleEquivalences.ofIsEquivalenceTightAndHom_tight
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (CompatibleEquivalences.ofIsEquivalenceTightAndHom F h).tight = F.toFunctor.asEquivalence :=
  (rfl)

/-- Construct an equivalence in `DblCat` between equipments from a pseudo double functor that is
an equivalence on tight categories and on all globular hom-categories
(Shulman [Sh, Corollary 7.9]). -/
noncomputable def equivalenceOfIsEquivalenceTightAndHom
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  (CompatibleEquivalences.ofIsEquivalenceTightAndHom F h).toEquivalence

@[simp]
theorem equivalenceOfIsEquivalenceTightAndHom_hom
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfIsEquivalenceTightAndHom F h).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `DblCat` iff its tight functor is an equivalence and every globular hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨htight, hhom⟩
    exact ⟨equivalenceOfIsEquivalenceTightAndHom F hhom,
      equivalenceOfIsEquivalenceTightAndHom_hom F hhom⟩

end DblCat

namespace EquipCat

/-- Equivalences in `EquipCat` correspond bijectively to equivalences between the underlying
pseudo double categories in `DblCat`. -/
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    Bicategory.Equivalence D E ≃ Bicategory.Equivalence D.toDblCat E.toDblCat where
  toFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  invFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is the forward part of an equivalence in
`EquipCat` iff its tight functor is an equivalence and every globular hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom
    {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [← DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom (D := D.toDblCat)
    (E := E.toDblCat) F]
  exact ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
    fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩

end EquipCat

end TauCeti
