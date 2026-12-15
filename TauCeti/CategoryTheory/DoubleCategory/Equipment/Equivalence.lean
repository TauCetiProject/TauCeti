/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Equivalences of equipments and invariance under equivalence

This module characterizes isofibration behavior of `PseudoDoubleCategory.srcTgt`, identifies the
induced fiber functors of a prelax double functor with its actions on globular hom-categories
`LooseHom a b`, transfers companions, conjoints, and the equipment property across equivalences in
`DblCat`, and proves Shulman's characterization of equivalences between equipments by tight and
hom-category equivalences.

## Main results

* `TauCeti.isIsofibration_srcTgt_iff_forall_iso_nonempty_companion`:
  `PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight
  isomorphism in `D` admits a companion (equivalently, a conjoint).
* `TauCeti.PrelaxDoubleFunctor.essSurj_mapLooseArrow`,
  `TauCeti.LaxDoubleFunctor.faithful_mapLooseArrow`,
  `TauCeti.LaxDoubleFunctor.full_mapLooseArrow`, and
  `TauCeti.LaxDoubleFunctor.isEquivalence_mapLooseArrow`: detection of faithfulness, fullness,
  essential surjectivity, and equivalence on `LooseArrow` from the tight functor and the
  hom-category functors `mapHomFunctor a b` (Shulman Propositions 7.5 and 7.7).
* `CategoryTheory.Bicategory.Equivalence.hasCompanions`,
  `CategoryTheory.Bicategory.Equivalence.hasConjoints`, and
  `CategoryTheory.Bicategory.Equivalence.isEquipment`: transfer of companions, conjoints, and the
  equipment property along an equivalence in `DblCat` when tight isomorphisms have companions.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`: a pseudo double functor between equipments is
  part of an equivalence iff its tight functor and every `mapHomFunctor a b` are equivalences
  (Shulman Corollary 7.9).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7
  (Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9).
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Isofibrations and tight-isomorphism companions -/

section Isofibration

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Every tight isomorphism in `D` has a conjoint iff every tight isomorphism in `D` has a
companion. -/
theorem forall_iso_nonempty_conjoint_iff_forall_iso_nonempty_companion :
    (∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom)) ↔
      (∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :=
  ⟨fun h _ _ e => let ⟨G⟩ := h e.symm; ⟨G.toCompanionInv e.symm⟩,
   fun h _ _ e => let ⟨F⟩ := h e.symm; ⟨F.toConjointInv e.symm⟩⟩

/-- The source–target functor `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every
tight isomorphism in `D` admits a companion. -/
theorem isIsofibration_srcTgt_iff_forall_iso_nonempty_companion (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom) := by
  constructor
  · intro _ a b e
    obtain ⟨⟨sx, tx, mx⟩, φ, hφ⟩ := Functor.IsIsofibration.exists_iso_lift'
      (p := PseudoDoubleCategory.srcTgt D) (a := (⟨b, b, looseId b⟩ : LooseArrow D))
      (e.prod (Iso.refl b))
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift (e.prod (Iso.refl b)).hom φ.hom := hφ
    have hdom := IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt D)
      (e.prod (Iso.refl b)).hom φ.hom
    obtain ⟨hsx, htx⟩ := Prod.mk.inj hdom
    dsimp at hsx htx
    subst sx tx
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ.hom := hφ
    have hcart : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ.hom :=
      Functor.IsStronglyCartesian.of_iso (PseudoDoubleCategory.srcTgt D)
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ
    have : IsCartesianCell (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ.hom) :=
      (isStronglyCartesian_srcTgt_iff φ.hom).mp hcart
    exact ⟨Companion.ofRestriction
      (Restriction.ofIsCartesianCell (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ.hom))⟩
  · intro h
    refine (Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso
      (PseudoDoubleCategory.srcTgt D)).mpr ?_
    rintro ⟨c, d, n⟩ ⟨a, b⟩ i
    let e₁ : a ≅ c := (CategoryTheory.Prod.fst D D).mapIso i
    let e₂ : b ≅ d := (CategoryTheory.Prod.snd D D).mapIso i
    obtain ⟨F⟩ := h e₁
    obtain ⟨G⟩ := (forall_iso_nonempty_conjoint_iff_forall_iso_nonempty_companion.mpr h) e₂
    let R := Restriction.ofCompanionConjoint F n G
    have hcart := IsCartesianCell.isStronglyCartesian R.cell
    exact ⟨⟨a, b, R.loose⟩, ⟨e₁.hom, e₂.hom, R.cell⟩, hcart⟩

end Isofibration

/-! ### Fiberwise identification of `mapHomFunctor` -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- `LooseArrow.looseHomToFiber` intertwines `Functor.Fiber.mapSquare` with `F.mapHomFunctor`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun m n α => ?_
  refine LooseArrow.fiber_hom_hext rfl rfl ?_ ?_ ?_
  · exact heq_of_eq (F.map_id a)
  · exact heq_of_eq (F.map_id b)
  · have h₁ : ((Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).map
        ((LooseArrow.looseHomToFiber a b).map α)).val.cell = F.mapCell α := rfl
    have h₂ : ((LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).map
        ((F.mapHomFunctor a b).map α)).val.cell = F.mapGlobular α := rfl
    exact (heq_of_eq h₁).trans
      ((Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm.trans
        (heq_of_eq (h₂.trans (F.mapGlobular_def α)).symm))

/-- `LooseArrow.fiberToLooseHom` intertwines `Functor.Fiber.mapSquare` with `F.mapHomFunctor`. -/
theorem mapSquare_comp_fiberToLooseHom (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) =
      LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b := by
  calc
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)
      = 𝟭 _ ⋙ Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
          LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := rfl
    _ = (LooseArrow.fiberToLooseHom a b ⋙ LooseArrow.looseHomToFiber a b) ⋙
          Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
            LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
        rw [LooseArrow.fiberToLooseHom_comp_looseHomToFiber]
    _ = LooseArrow.fiberToLooseHom a b ⋙
          (LooseArrow.looseHomToFiber a b ⋙
            Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)) ⋙
            LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := rfl
    _ = LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b ⋙
          (LooseArrow.looseHomToFiber (F.obj a) (F.obj b) ⋙
            LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)) := by
        rw [looseHomToFiber_comp_mapSquare]
        rfl
    _ = LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b := by
        rw [LooseArrow.looseHomToFiber_comp_fiberToLooseHom]
        rfl

private theorem mapHomFunctor_eq_fiber_conjugate (F : PrelaxDoubleFunctor D E) (a b : D) :
    F.mapHomFunctor a b =
      LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
  rw [mapSquare_comp_fiberToLooseHom, ← Functor.assoc,
    LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.id_comp]

private theorem mapSquare_eq_looseHom_conjugate (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b ⋙
        LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  rw [← looseHomToFiber_comp_mapSquare, ← Functor.assoc,
    LooseArrow.fiberToLooseHom_comp_looseHomToFiber, Functor.id_comp]

/-- The induced fiber functor of `F.mapLooseArrow` over `(a, b)` is faithful iff
`F.mapHomFunctor a b` is faithful. -/
theorem faithful_mapSquare_iff_faithful_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Faithful ↔
      (F.mapHomFunctor a b).Faithful := by
  have h₁ : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]; infer_instance
  have h₂ : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b)]; infer_instance
  have h₃ : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor a b]; infer_instance
  have h₄ : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]; infer_instance
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_conjugate a b]
    exact Functor.Faithful.comp _ _
  · intro _
    rw [F.mapSquare_eq_looseHom_conjugate a b]
    exact Functor.Faithful.comp _ _

/-- The induced fiber functor of `F.mapLooseArrow` over `(a, b)` is full iff
`F.mapHomFunctor a b` is full. -/
theorem full_mapSquare_iff_full_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Full ↔
      (F.mapHomFunctor a b).Full := by
  have h₁ : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]; infer_instance
  have h₂ : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b)]; infer_instance
  have h₃ : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor a b]; infer_instance
  have h₄ : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]; infer_instance
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_conjugate a b]
    exact Functor.Full.comp _ _
  · intro _
    rw [F.mapSquare_eq_looseHom_conjugate a b]
    exact Functor.Full.comp _ _

/-- The induced fiber functor of `F.mapLooseArrow` over `(a, b)` is essentially surjective iff
`F.mapHomFunctor a b` is essentially surjective. -/
theorem essSurj_mapSquare_iff_essSurj_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).EssSurj ↔
      (F.mapHomFunctor a b).EssSurj := by
  have h₁ : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]; infer_instance
  have h₂ : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b)]; infer_instance
  have h₃ : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor a b]; infer_instance
  have h₄ : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]; infer_instance
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_conjugate a b]
    exact Functor.essSurj_comp _ _
  · intro _
    rw [F.mapSquare_eq_looseHom_conjugate a b]
    exact Functor.essSurj_comp _ _

/-- The induced fiber functor of `F.mapLooseArrow` over `(a, b)` is an equivalence iff
`F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have h₁ : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]; infer_instance
  have h₂ : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b)]; infer_instance
  have h₃ : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor a b]; infer_instance
  have h₄ : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]; infer_instance
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_conjugate a b]
    infer_instance
  · intro _
    rw [F.mapSquare_eq_looseHom_conjugate a b]
    infer_instance

/-- If `F.mapLooseArrow` is faithful, then every hom-category functor `F.mapHomFunctor a b` is
faithful. -/
theorem faithful_mapHomFunctor_of_faithful_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [F.mapLooseArrow.Faithful] (a b : D) : (F.mapHomFunctor a b).Faithful :=
  (F.faithful_mapSquare_iff_faithful_mapHomFunctor a b).mp
    (Functor.Fiber.faithful_mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- If `F.mapLooseArrow` is full and `F.toFunctor` is faithful, then every hom-category functor
`F.mapHomFunctor a b` is full. -/
theorem full_mapHomFunctor_of_full_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [F.mapLooseArrow.Full] [F.toFunctor.Faithful] (a b : D) : (F.mapHomFunctor a b).Full := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    { map_injective := fun {X Y f g} h =>
        Prod.hom_ext (F.toFunctor.map_injective (congrArg _root_.Prod.fst h))
          (F.toFunctor.map_injective (congrArg _root_.Prod.snd h)) }
  exact (F.full_mapSquare_iff_full_mapHomFunctor a b).mp
    (Functor.Fiber.full_mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- If `srcTgt E` is an isofibration, `F.toFunctor` is essentially surjective, and every
`F.mapHomFunctor a b` is essentially surjective, then `F.mapLooseArrow` is essentially surjective
(Shulman Proposition 7.7). -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] [F.toFunctor.EssSurj]
    (h : ∀ a b : D, (F.mapHomFunctor a b).EssSurj) : F.mapLooseArrow.EssSurj := by
  have : (F.toFunctor.prod F.toFunctor).EssSurj :=
    { mem_essImage := fun ⟨c, d⟩ =>
        ⟨(F.toFunctor.objPreimage c, F.toFunctor.objPreimage d),
          ⟨(F.toFunctor.objObjPreimageIso c).prod (F.toFunctor.objObjPreimageIso d)⟩⟩ }
  exact Functor.essSurj_of_mapSquare F.mapLooseArrow_comp_srcTgt fun ⟨a, b⟩ =>
    (F.essSurj_mapSquare_iff_essSurj_mapHomFunctor a b).mpr (h a b)

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax double functor between equipments whose tight functor and hom-category functors are
faithful is faithful on `LooseArrow` (Shulman Proposition 7.5). -/
theorem faithful_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Faithful] (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    { map_injective := fun {X Y f g} hfg =>
        Prod.hom_ext (F.toFunctor.map_injective (congrArg _root_.Prod.fst hfg))
          (F.toFunctor.map_injective (congrArg _root_.Prod.snd hfg)) }
  exact Functor.faithful_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ _ =>
      have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
      inferInstance)
    fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.faithful_mapSquare_iff_faithful_mapHomFunctor a b).mpr (h a b)

/-- A lax double functor between equipments whose tight functor and hom-category functors are full
is full on `LooseArrow` (Shulman Proposition 7.5). -/
theorem full_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Full] (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : (F.toFunctor.prod F.toFunctor).Full :=
    { map_surjective := fun {X Y} f =>
        ⟨(F.toFunctor.preimage f.1, F.toFunctor.preimage f.2),
          Prod.hom_ext (F.toFunctor.map_preimage f.1) (F.toFunctor.map_preimage f.2)⟩ }
  exact Functor.full_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ _ =>
      have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
      inferInstance)
    fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.full_mapSquare_iff_full_mapHomFunctor a b).mpr (h a b)

/-- A lax double functor between equipments whose tight functor and hom-category functors are
equivalences is an equivalence on `LooseArrow` (Shulman Propositions 7.5 and 7.7). -/
theorem isEquivalence_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
  have : (F.toFunctor.prod F.toFunctor).IsEquivalence :=
    (F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ _ =>
      have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
      inferInstance)
    fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor a b).mpr
        (h a b)

end LaxDoubleFunctor

/-! ### Bridging `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence` -/

namespace DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}}

private theorem CompatibleEquivalences.functor_comp_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.functor ⋙ PseudoDoubleCategory.srcTgt E =
      PseudoDoubleCategory.srcTgt D ⋙ (C.tight.prod C.tight).functor := by
  rw [C.looseArrow_functor, Equivalence.prod_functor, C.tight_functor]
  exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt

private theorem CompatibleEquivalences.inverse_comp_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  refine CategoryTheory.Functor.ext
    (fun (Y : LooseArrow E) => Prod.ext (Functor.congr_obj C.inverse_src Y)
      (Functor.congr_obj C.inverse_tgt Y)) fun {Y₁ Y₂} φ => Prod.hom_ext ?_ ?_
  · dsimp; rw [eqToHom_fst, eqToHom_fst]; exact Functor.congr_hom C.inverse_src φ
  · dsimp; rw [eqToHom_snd, eqToHom_snd]; exact Functor.congr_hom C.inverse_tgt φ

/-- View unpacked compatible equivalences for `F : D ⟶ E` as a `Functor.CompatibleEquivalence`
between `srcTgt D` and `srcTgt E` over `C.tight.prod C.tight`. -/
def CompatibleEquivalences.toFunctorCompatibleEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := C.functor_comp_srcTgt
  inverse_comp := C.inverse_comp_srcTgt
  unit_isHomLift X := by
    have hcod : (PseudoDoubleCategory.srcTgt D).obj
        ((C.looseArrow.functor ⋙ C.looseArrow.inverse).obj X) =
        ((C.tight.prod C.tight).functor ⋙ (C.tight.prod C.tight).inverse).obj
          ((PseudoDoubleCategory.srcTgt D).obj X) :=
      (Functor.congr_obj C.inverse_comp_srcTgt (C.looseArrow.functor.obj X)).trans
        (congrArg (C.tight.prod C.tight).inverse.obj (Functor.congr_obj C.functor_comp_srcTgt X))
    refine IsHomLift.of_fac' (p := PseudoDoubleCategory.srcTgt D)
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) rfl hcod (Prod.hom_ext ?_ ?_)
    · dsimp; rw [eqToHom_fst]; exact (conj_eqToHom_iff_heq' _ _ rfl _).mpr (C.unitIso_hom_left X)
    · dsimp; rw [eqToHom_snd]; exact (conj_eqToHom_iff_heq' _ _ rfl _).mpr (C.unitIso_hom_right X)
  counit_isHomLift Y := by
    have hdom : (PseudoDoubleCategory.srcTgt E).obj
        ((C.looseArrow.inverse ⋙ C.looseArrow.functor).obj Y) =
        ((C.tight.prod C.tight).inverse ⋙ (C.tight.prod C.tight).functor).obj
          ((PseudoDoubleCategory.srcTgt E).obj Y) :=
      (Functor.congr_obj C.functor_comp_srcTgt (C.looseArrow.inverse.obj Y)).trans
        (congrArg (C.tight.prod C.tight).functor.obj (Functor.congr_obj C.inverse_comp_srcTgt Y))
    refine IsHomLift.of_fac' (p := PseudoDoubleCategory.srcTgt E)
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) hdom rfl (Prod.hom_ext ?_ ?_)
    · dsimp; rw [eqToHom_fst]; exact (conj_eqToHom_iff_heq' _ _ _ rfl).mpr (C.counitIso_hom_left Y)
    · dsimp; rw [eqToHom_snd]; exact (conj_eqToHom_iff_heq' _ _ _ rfl).mpr (C.counitIso_hom_right Y)

@[simp]
theorem CompatibleEquivalences.toFunctorCompatibleEquivalence_equiv {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.toFunctorCompatibleEquivalence.equiv = C.looseArrow := (rfl)

/-- Reconstruct `DblCat.CompatibleEquivalences F` from a `Functor.CompatibleEquivalence` over
`e₀.prod e₀`. -/
def CompatibleEquivalences.ofFunctorCompatibleEquivalence {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hce : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := ce.equiv
  tight_functor := he₀
  looseArrow_functor := hce
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) ce.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) ce.inverse_comp
  unitIso_hom_left X := by
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift
        ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (ce.equiv.unit.app X) :=
      ce.unit_isHomLift X
    have h := congrArg _root_.Prod.fst
      (IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
        ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (ce.equiv.unit.app X))
    dsimp only [CategoryStruct.comp, PseudoDoubleCategory.srcTgt_map, Equivalence.unit,
      Equivalence.prod_unitIso, NatIso.prod_hom, NatTrans.prod_app_fst] at h
    rw [eqToHom_fst, eqToHom_fst] at h
    exact (conj_eqToHom_iff_heq' _ _ rfl _).mp h
  unitIso_hom_right X := by
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift
        ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (ce.equiv.unit.app X) :=
      ce.unit_isHomLift X
    have h := congrArg _root_.Prod.snd
      (IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
        ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (ce.equiv.unit.app X))
    dsimp only [CategoryStruct.comp, PseudoDoubleCategory.srcTgt_map, Equivalence.unit,
      Equivalence.prod_unitIso, NatIso.prod_hom, NatTrans.prod_app_snd] at h
    rw [eqToHom_snd, eqToHom_snd] at h
    exact (conj_eqToHom_iff_heq' _ _ rfl _).mp h

@[simp]
theorem CompatibleEquivalences.ofFunctorCompatibleEquivalence_tight {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hce : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFunctorCompatibleEquivalence e₀ he₀ ce hce).tight = e₀ := (rfl)

@[simp]
theorem CompatibleEquivalences.ofFunctorCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hce : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFunctorCompatibleEquivalence e₀ he₀ ce hce).looseArrow = ce.equiv := (rfl)

@[simp]
theorem CompatibleEquivalences.ofFunctorCompatibleEquivalence_toFunctorCompatibleEquivalence
    {F : D ⟶ E} (C : CompatibleEquivalences F) :
    ofFunctorCompatibleEquivalence C.tight C.tight_functor C.toFunctorCompatibleEquivalence
      (by rw [toFunctorCompatibleEquivalence_equiv]; exact C.looseArrow_functor) = C :=
  CompatibleEquivalences.ext rfl rfl

theorem CompatibleEquivalences.toFunctorCompatibleEquivalence_ofFunctorCompatibleEquivalence_heq
    {F : D ⟶ E} (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hce : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    HEq (ofFunctorCompatibleEquivalence e₀ he₀ ce hce).toFunctorCompatibleEquivalence ce := by
  have key : ∀ (e₁ : CategoryTheory.Equivalence D E) (_ : e₁ = e₀)
      (ce₁ : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
        (PseudoDoubleCategory.srcTgt E) (e₁.prod e₁)),
      ce₁.equiv = ce.equiv → HEq ce₁ ce := by
    rintro _ rfl ce₁ h
    exact heq_of_eq (Functor.CompatibleEquivalence.ext h)
  exact key _ (ofFunctorCompatibleEquivalence_tight e₀ he₀ ce hce) _
    ((toFunctorCompatibleEquivalence_equiv _).trans
      (ofFunctorCompatibleEquivalence_looseArrow e₀ he₀ ce hce))

end DblCat

end TauCeti

/-! ### Transfer of equipments and companions under equivalence -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

private theorem toTight_unit_conj (e : Bicategory.Equivalence D E) {a b : D} (f : a ⟶ b) :
    e.toTight.unitIso.hom.app a ≫ e.inv.map (e.hom.map f) ≫
      e.toTight.unitIso.inv.app b = f := by
  have h : e.toTight.unitIso.hom.app a ≫
      e.toTight.inverse.map (e.toTight.functor.map f) ≫
      e.toTight.unitIso.inv.app b = f := by
    have hnat' := e.toTight.unitIso.hom.naturality f
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat'
    rw [← Category.assoc, ← hnat', Category.assoc, Iso.hom_inv_id_app]
    simp
  exact h

/-- If `D` and `E` are equivalent in `DblCat`, `E` has companions, and every tight isomorphism of
`D` has a companion, then `D` has companions. -/
theorem hasCompanions (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨C₁⟩ := hiso (e.toTight.unitIso.app a)
    obtain ⟨C₂⟩ := hiso (e.toTight.unitIso.app b).symm
    obtain ⟨C⟩ := HasCompanions.nonempty_companion (e.hom.map f)
    exact ⟨(C₁.comp ((e.inv.mapCompanion C).comp C₂)).cast (e.toTight_unit_conj f)⟩

/-- If `D` and `E` are equivalent in `DblCat`, `E` has conjoints, and every tight isomorphism of
`D` has a conjoint, then `D` has conjoints. -/
theorem hasConjoints (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨C₁⟩ := hiso (e.toTight.unitIso.app a)
    obtain ⟨C₂⟩ := hiso (e.toTight.unitIso.app b).symm
    obtain ⟨C⟩ := HasConjoints.nonempty_conjoint (e.hom.map f)
    exact ⟨(C₁.comp ((e.inv.mapConjoint C).comp C₂)).cast (e.toTight_unit_conj f)⟩

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and every tight isomorphism of
`D` has a companion, then `D` is an equipment. -/
theorem isEquipment (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  have : HasCompanions D := e.hasCompanions hiso
  have : HasConjoints D :=
    e.hasConjoints (forall_iso_nonempty_conjoint_iff_forall_iso_nonempty_companion.mpr hiso)
  IsEquipment.of_hasCompanions_hasConjoints

/-- Two equivalent pseudo double categories in which all tight isomorphisms admit companions are
simultaneously equipments. -/
theorem isEquipment_iff (e : Bicategory.Equivalence D E)
    (hD : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom))
    (hE : ∀ {a b : E} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => e.symm.isEquipment hE, fun _ => e.isEquipment hD⟩

/-- An equivalence in `DblCat` whose source `srcTgt D` is an isofibration (in particular, when
`D` is an equipment) induces equivalences on every globular hom-category. -/
theorem isEquivalence_mapHomFunctor (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let C := e.toCompatibleEquivalences
  let ce := C.toFunctorCompatibleEquivalence
  have hce : (Functor.Fiber.mapSquare ce.functor_comp (a, b)).IsEquivalence :=
    Functor.CompatibleEquivalence.isEquivalence_mapSquare ce (a, b)
  have htr : ∀ {F₁ F₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E}
      (w₁ : F₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
      (w₂ : F₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
      F₁ = F₂ → f₁ = f₂ → (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
      (Functor.Fiber.mapSquare w₂ (a, b)).IsEquivalence := by
    rintro _ _ _ _ w₁ w₂ rfl rfl h
    exact h
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    a b).mp (htr ce.functor_comp e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      C.looseArrow_functor (by rw [CategoryTheory.Equivalence.prod_functor, C.tight_functor]) hce)

end CategoryTheory.Bicategory.Equivalence

/-! ### Shulman Corollary 7.9 for `DblCat` and `EquipCat` -/

namespace TauCeti.DblCat

open CategoryTheory

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `DblCat` iff its tight functor and every hom-category functor `F.mapHomFunctor a b` are
equivalences (Shulman Corollary 7.9). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨hF, hHom⟩
    let e₀ := F.toFunctor.asEquivalence
    have hcart : ∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
        [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
        (PseudoDoubleCategory.srcTgt E).IsCartesian ((e₀.prod e₀).functor.map u)
          (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
      intro R S X Y u φ _
      have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
      have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
          ((F.toFunctor.prod F.toFunctor).map u)
          (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
        F.isStronglyCartesian_mapLooseArrow_map u φ
      simpa [e₀] using (inferInstance : (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    have hfib : ∀ S : D × D,
        (Functor.Fiber.mapSquare
          (f := (e₀.prod e₀).functor)
          F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt S).IsEquivalence := by
      rintro ⟨a, b⟩
      exact (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
        a b).mpr (hHom a b)
    let ce := Functor.CompatibleEquivalence.ofMapSquare
      (e₀ := e₀.prod e₀) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart hfib
    exact (exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences F).mpr
      ⟨CompatibleEquivalences.ofFunctorCompatibleEquivalence e₀ rfl ce
        (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)⟩

end TauCeti.DblCat

namespace TauCeti.EquipCat

open CategoryTheory

/-- Equivalences in `EquipCat` correspond bijectively to equivalences in `DblCat` with the same
underlying forward and inverse pseudo double functors. -/
-- Exposed so `hom` and `inv` compute definitionally to `e.hom` and `e.inv`.
@[expose]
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
theorem equivalenceEquivDblCat_hom (D E : EquipCat.{u, v, w, x})
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv (D E : EquipCat.{u, v, w, x})
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom (D E : EquipCat.{u, v, w, x})
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv (D E : EquipCat.{u, v, w, x})
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `EquipCat` iff its tight functor and every hom-category functor `F.mapHomFunctor a b` are
equivalences (Shulman Corollary 7.9). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      ∃ e : Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  exact h.trans (DblCat.exists_equivalence_hom_eq_iff_of_isEquipment (D := D.toDblCat)
    (E := E.toDblCat) F)

end TauCeti.EquipCat
