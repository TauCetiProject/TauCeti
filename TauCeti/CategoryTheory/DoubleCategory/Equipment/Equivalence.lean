/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Equivalences and transport of equipments

This module develops the theory of equivalences of equipments and transport of the equipment
property along equivalences of pseudo double categories:

1. **Isofibration characterization**: `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration
   precisely when every tight isomorphism in `D` has a companion
   (`TauCeti.isIsofibration_srcTgt_iff_nonempty_companion_iso`), equivalently a conjoint
   (`TauCeti.isIsofibration_srcTgt_iff_nonempty_conjoint_iso`), equivalently every loose arrow
   admits a restriction along any pair of tight isomorphisms
   (`TauCeti.isIsofibration_srcTgt_iff_nonempty_restriction_iso`).
2. **Transport along retracts and equivalences**: if `D` is a tight retract of an equipment `E`
   through a normal lax double functor `G : LaxDoubleFunctor E D`, and every tight isomorphism in
   `D` has a companion (equivalently `(srcTgt D).IsIsofibration`), then `D` is an equipment
   (`TauCeti.IsEquipment.of_retract_normalLax`, `TauCeti.IsEquipment.of_equivalence`,
   `TauCeti.IsEquipment.of_equivalence_of_isIsofibration`).
3. **Fiberwise equivalence criterion for equipments**: `PrelaxDoubleFunctor.mapHomFunctor a b` is
   equivalent to the fiber functor `Functor.Fiber.mapSquare` of `mapLooseArrow` over `(a, b)`
   (`TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor`).
   Consequently, a pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence
   in `DblCat` (equivalently in `EquipCat`) iff its tight functor `F.toFunctor` is an equivalence
   and every hom-category functor `F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence
   (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`,
   `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7
  (Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9).
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Isofibration characterization of `srcTgt` -/

section Isofibration

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight isomorphism in `D` has a
companion. -/
theorem isIsofibration_srcTgt_iff_nonempty_companion_iso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom) := by
  constructor
  · intro h a b e
    obtain ⟨⟨sx, tx, mx⟩, φ, hφ⟩ :=
      (Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso _).mp h
        ⟨b, b, looseId b⟩ (a, b) (e.prod (Iso.refl b))
    have hhl : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ := hφ.toIsHomLift
    obtain ⟨hsx, htx⟩ := Prod.mk.inj
      (IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt D)
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ)
    dsimp at hsx htx
    subst sx tx
    have hcart :
        IsCartesianCell (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ) :=
      (isStronglyCartesian_srcTgt_iff φ).mp hφ
    exact ⟨Companion.ofRestriction (Restriction.ofIsCartesianCell
      (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ))⟩
  · intro h
    refine (Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso _).mpr
      fun ⟨c, d, n⟩ ⟨a, b⟩ e => ?_
    let e₁ : a ≅ c := (CategoryTheory.Prod.fst D D).mapIso e
    let e₂ : b ≅ d := (CategoryTheory.Prod.snd D D).mapIso e
    obtain ⟨F⟩ := h e₁
    obtain ⟨G'⟩ := h e₂.symm
    let R := Restriction.ofCompanionConjoint F n (G'.toConjointInv e₂.symm)
    exact ⟨⟨a, b, R.loose⟩, ⟨e₁.hom, e₂.hom, R.cell⟩, R.isCartesianCell.isStronglyCartesian⟩

/-- `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight isomorphism in `D` has a
conjoint. -/
theorem isIsofibration_srcTgt_iff_nonempty_conjoint_iso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom) := by
  rw [isIsofibration_srcTgt_iff_nonempty_companion_iso D]
  exact ⟨fun h _ _ e => let ⟨F⟩ := h e.symm; ⟨F.toConjointInv e.symm⟩,
    fun h _ _ e => let ⟨G⟩ := h e.symm; ⟨G.toCompanionInv e.symm⟩⟩

/-- `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every loose arrow admits a
restriction along any pair of tight isomorphisms. -/
theorem isIsofibration_srcTgt_iff_nonempty_restriction_iso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b c d : D} (e₁ : a ≅ c) (n : Loose c d) (e₂ : b ≅ d),
        Nonempty (Restriction e₁.hom n e₂.hom) := by
  rw [Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso]
  constructor
  · intro h a b c d e₁ n e₂
    obtain ⟨⟨sx, tx, mx⟩, φ, hφ⟩ := h ⟨c, d, n⟩ (a, b) (e₁.prod e₂)
    have hhl : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Prod.mkHom e₁.hom e₂.hom) φ := hφ.toIsHomLift
    obtain ⟨hsx, htx⟩ := Prod.mk.inj
      (IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt D)
        (CategoryTheory.Prod.mkHom e₁.hom e₂.hom) φ)
    dsimp at hsx htx
    subst sx tx
    have hcart :
        IsCartesianCell (LooseArrow.cellOfIsHomLift (f := e₁.hom) (g := e₂.hom) φ) :=
      (isStronglyCartesian_srcTgt_iff φ).mp hφ
    exact ⟨Restriction.ofIsCartesianCell
      (LooseArrow.cellOfIsHomLift (f := e₁.hom) (g := e₂.hom) φ)⟩
  · intro h ⟨c, d, n⟩ ⟨a, b⟩ e
    obtain ⟨R⟩ :=
      h ((CategoryTheory.Prod.fst D D).mapIso e) n ((CategoryTheory.Prod.snd D D).mapIso e)
    exact ⟨⟨a, b, R.loose⟩, ⟨((CategoryTheory.Prod.fst D D).mapIso e).hom,
      ((CategoryTheory.Prod.snd D D).mapIso e).hom, R.cell⟩, R.isCartesianCell.isStronglyCartesian⟩

end Isofibration

/-! ### Transport of companions, conjoints, and equipments -/

section Transport

/-- If `D` is a tight retract of `E` via a normal lax double functor `G : LaxDoubleFunctor E D`,
`E` has companions, and every tight isomorphism in `D` has a companion, then `D` has companions. -/
theorem HasCompanions.of_retract_normalLax
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    [HasCompanions E] (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hiso (η.app b).symm
    let C_GF : Companion (G.map (F.map f)) := G.mapCompanion (Companion.choose (F.map f))
    have hf : (η.hom.app a ≫ G.map (F.map f)) ≫ η.inv.app b = f := by
      simpa [Category.assoc] using congrArg (· ≫ η.inv.app b) (η.hom.naturality f).symm
    exact ⟨((C₁.comp C_GF).comp C₂).cast hf⟩

/-- If `D` is a tight retract of `E` via a normal lax double functor `G : LaxDoubleFunctor E D`,
`E` has conjoints, and every tight isomorphism in `D` has a conjoint, then `D` has conjoints. -/
theorem HasConjoints.of_retract_normalLax
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    [HasConjoints E] (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom)) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hiso (η.app b).symm
    let C_GF : Conjoint (G.map (F.map f)) := G.mapConjoint (Conjoint.choose (F.map f))
    have hf : (η.hom.app a ≫ G.map (F.map f)) ≫ η.inv.app b = f := by
      simpa [Category.assoc] using congrArg (· ≫ η.inv.app b) (η.hom.naturality f).symm
    exact ⟨((C₁.comp C_GF).comp C₂).cast hf⟩

/-- If `D` is a tight retract of an equipment `E` via a normal lax double functor `G`, and every
tight isomorphism in `D` has a companion, then `D` is an equipment. -/
theorem IsEquipment.of_retract_normalLax
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    [IsEquipment E] (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :
    IsEquipment D := by
  have : HasCompanions D := HasCompanions.of_retract_normalLax F G η hiso
  have : HasConjoints D := HasConjoints.of_retract_normalLax F G η fun e =>
    let ⟨C⟩ := hiso e.symm; ⟨C.toConjointInv e.symm⟩
  exact IsEquipment.of_hasCompanions_hasConjoints

/-- Transport `HasCompanions` backwards along an equivalence in `DblCat` when every tight
isomorphism in the source has a companion. -/
theorem HasCompanions.of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [HasCompanions E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    HasCompanions D :=
  HasCompanions.of_retract_normalLax e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Transport `HasConjoints` backwards along an equivalence in `DblCat` when every tight
isomorphism in the source has a conjoint. -/
theorem HasConjoints.of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [HasConjoints E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) :
    HasConjoints D :=
  HasConjoints.of_retract_normalLax e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Transport `IsEquipment` backwards along an equivalence in `DblCat` when every tight
isomorphism in the source has a companion (Shulman [Sh, §7]). -/
theorem IsEquipment.of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [IsEquipment E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D :=
  IsEquipment.of_retract_normalLax e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Transport `IsEquipment` backwards along an equivalence in `DblCat` when `srcTgt D` is an
isofibration. -/
theorem IsEquipment.of_equivalence_of_isIsofibration {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [IsEquipment E]
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration] : IsEquipment D :=
  IsEquipment.of_equivalence e
    ((isIsofibration_srcTgt_iff_nonempty_companion_iso D).mp inferInstance)

/-- Across an equivalence in `DblCat` between pseudo double categories whose `srcTgt` functors are
isofibrations, one is an equipment iff the other is. -/
theorem isEquipment_iff_of_equivalence {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} E).IsIsofibration] :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => IsEquipment.of_equivalence_of_isIsofibration e.symm,
    fun _ => IsEquipment.of_equivalence_of_isIsofibration e⟩

end Transport

/-! ### Fiber functors vs `mapHomFunctor` and compatible equivalences -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- `LooseArrow.looseHomToFiber` intertwines the fiber functor `Fiber.mapSquare` of
`F.mapLooseArrow` over `(a, b)` with `F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun {m n} α => Functor.Fiber.hom_ext ?_
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.map_comp,
    Functor.Fiber.fiberInclusion_map_mapSquare_map, eqToHom_map]
  refine (conj_eqToHom_iff_heq' _ _ rfl rfl).mpr (heq_of_eq ?_)
  simp only [LooseArrow.looseHomToFiber, PrelaxDoubleFunctor.mapLooseArrow_map,
    PrelaxDoubleFunctor.mapHomFunctor_map]
  refine LooseArrow.Hom.ext' (F.map_id a) (F.map_id b) ?_
  rw [PrelaxDoubleFunctor.mapGlobular_def]
  exact (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm

/-- The fiber functor `Functor.Fiber.mapSquare` of `F.mapLooseArrow` over `(a, b)` is an
equivalence iff `F.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an
equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor (F : PrelaxDoubleFunctor D E)
    (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have h1 : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]
    infer_instance
  have h2 : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]
    infer_instance
  constructor
  · intro _
    have hcomp : (F.mapHomFunctor a b ⋙
        LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
      rw [← F.looseHomToFiber_comp_mapSquare a b]
      infer_instance
    exact CategoryTheory.Functor.isEquivalence_of_comp_right (F.mapHomFunctor a b)
      (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    have hcomp : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence := by
      rw [F.looseHomToFiber_comp_mapSquare a b]
      infer_instance
    exact CategoryTheory.Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

end PrelaxDoubleFunctor

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

private theorem compatibleEquivalences_inverse_comp_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ C.tight.inverse.prod C.tight.inverse := by
  refine CategoryTheory.Functor.ext (fun Y => Prod.ext
      (CategoryTheory.Functor.congr_obj C.inverse_src Y)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y))
    fun {Y₁ Y₂} ψ => ?_
  refine Prod.ext ?_ ?_
  · conv_rhs =>
      rw [← CategoryTheory.Prod.fst_map, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
    exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (CategoryTheory.Functor.hcongr_hom C.inverse_src ψ)
  · conv_rhs =>
      rw [← CategoryTheory.Prod.snd_map, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
    exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (CategoryTheory.Functor.hcongr_hom C.inverse_tgt ψ)

/-- View `DblCat.CompatibleEquivalences F` as a `Functor.CompatibleEquivalence` between the
source–target functors over `C.tight.prod C.tight`. -/
def CompatibleEquivalences.toFiberCompatibleEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    CategoryTheory.Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    dsimp [CategoryTheory.Equivalence.prod]
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := compatibleEquivalences_inverse_comp_srcTgt C
  unit_isHomLift X := by
    have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
        PseudoDoubleCategory.src D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor]
      exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
    have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
        PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor]
      exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
    have hcod : (PseudoDoubleCategory.srcTgt D).obj
          (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)) =
        ((C.tight.prod C.tight).functor ⋙ (C.tight.prod C.tight).inverse).obj
          ((PseudoDoubleCategory.srcTgt D).obj X) :=
      Prod.ext
        ((CategoryTheory.Functor.congr_obj C.inverse_src (C.looseArrow.functor.obj X)).trans
          (congrArg C.tight.inverse.obj (CategoryTheory.Functor.congr_obj hsrc X)))
        ((CategoryTheory.Functor.congr_obj C.inverse_tgt (C.looseArrow.functor.obj X)).trans
          (congrArg C.tight.inverse.obj (CategoryTheory.Functor.congr_obj htgt X)))
    refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt D) _ _ rfl hcod ?_
    refine Prod.ext ?_ ?_
    · conv_rhs =>
        rw [← CategoryTheory.Prod.fst_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (C.unitIso_hom_left X).symm
    · conv_rhs =>
        rw [← CategoryTheory.Prod.snd_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (C.unitIso_hom_right X).symm
  counit_isHomLift Y := by
    have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
        PseudoDoubleCategory.src D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor]
      exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
    have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
        PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor]
      exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
    have hdom : (PseudoDoubleCategory.srcTgt E).obj
          (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)) =
        (C.tight.functor.obj (C.tight.inverse.obj Y.src),
          C.tight.functor.obj (C.tight.inverse.obj Y.tgt)) :=
      Prod.ext
        ((CategoryTheory.Functor.congr_obj hsrc (C.looseArrow.inverse.obj Y)).trans
          (congrArg C.tight.functor.obj (CategoryTheory.Functor.congr_obj C.inverse_src Y)))
        ((CategoryTheory.Functor.congr_obj htgt (C.looseArrow.inverse.obj Y)).trans
          (congrArg C.tight.functor.obj (CategoryTheory.Functor.congr_obj C.inverse_tgt Y)))
    refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt E) _ _ hdom rfl ?_
    refine Prod.ext ?_ ?_
    · conv_rhs =>
        rw [← CategoryTheory.Prod.fst_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (C.counitIso_hom_left Y).symm
    · conv_rhs =>
        rw [← CategoryTheory.Prod.snd_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (C.counitIso_hom_right Y).symm

@[simp]
theorem CompatibleEquivalences.toFiberCompatibleEquivalence_equiv {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.toFiberCompatibleEquivalence.equiv = C.looseArrow :=
  (rfl)

/-- Recover `DblCat.CompatibleEquivalences F` from a `Functor.CompatibleEquivalence` between
`srcTgt D` and `srcTgt E` over `e₀.prod e₀`. -/
def CompatibleEquivalences.ofFiberCompatibleEquivalence {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : CategoryTheory.Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := e.equiv
  tight_functor := ht
  looseArrow_functor := hl
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) e.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) e.inverse_comp
  unitIso_hom_left X := by
    have hhl := e.unit_isHomLift X
    have h := congrArg (CategoryTheory.Prod.fst D D).map <|
      IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
        ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (e.equiv.unit.app X)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map] at h
    exact (conj_eqToHom_iff_heq' _ _ _ _).mp h
  unitIso_hom_right X := by
    have hhl := e.unit_isHomLift X
    have h := congrArg (CategoryTheory.Prod.snd D D).map <|
      IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
        ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (e.equiv.unit.app X)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map] at h
    exact (conj_eqToHom_iff_heq' _ _ _ _).mp h

@[simp]
theorem CompatibleEquivalences.ofFiberCompatibleEquivalence_tight {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : CategoryTheory.Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ ht e hl).tight = e₀ :=
  (rfl)

@[simp]
theorem CompatibleEquivalences.ofFiberCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : CategoryTheory.Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ ht e hl).looseArrow = e.equiv :=
  (rfl)

/-! ### Shulman's equivalence criterion -/

private noncomputable def equivalenceToFiber (e : Bicategory.Equivalence D E) :
    CategoryTheory.Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e.toTight.prod e.toTight) where
  equiv := e.toLooseArrow
  functor_comp := e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := e.inv.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  unit_isHomLift X := by
    have hsrc := NatTrans.congr_app e.toLooseArrow_unitIso_hom_whiskerRight_src X
    have htgt := NatTrans.congr_app e.toLooseArrow_unitIso_hom_whiskerRight_tgt X
    dsimp only [CategoryTheory.Functor.whiskerRight_app,
      CategoryTheory.Functor.whiskerLeft_app] at hsrc htgt
    have hcod : (PseudoDoubleCategory.srcTgt D).obj
          (e.toLooseArrow.inverse.obj (e.toLooseArrow.functor.obj X)) =
        (e.toTight.prod e.toTight).inverse.obj ((e.toTight.prod e.toTight).functor.obj
          ((PseudoDoubleCategory.srcTgt D).obj X)) :=
      Prod.ext (by simp) (by simp)
    refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt D) _ _ rfl hcod ?_
    refine Prod.ext ?_ ?_
    · conv_rhs =>
        rw [← CategoryTheory.Prod.fst_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (heq_of_eq hsrc.symm)
    · conv_rhs =>
        rw [← CategoryTheory.Prod.snd_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (heq_of_eq htgt.symm)
  counit_isHomLift Y := by
    have hsrc := NatTrans.congr_app e.toLooseArrow_counitIso_hom_whiskerRight_src Y
    have htgt := NatTrans.congr_app e.toLooseArrow_counitIso_hom_whiskerRight_tgt Y
    dsimp only [CategoryTheory.Functor.whiskerRight_app,
      CategoryTheory.Functor.whiskerLeft_app] at hsrc htgt
    have hdom : (PseudoDoubleCategory.srcTgt E).obj
          (e.toLooseArrow.functor.obj (e.toLooseArrow.inverse.obj Y)) =
        (e.toTight.prod e.toTight).functor.obj ((e.toTight.prod e.toTight).inverse.obj
          ((PseudoDoubleCategory.srcTgt E).obj Y)) :=
      Prod.ext (by simp) (by simp)
    refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt E) _ _ hdom rfl ?_
    refine Prod.ext ?_ ?_
    · conv_rhs =>
        rw [← CategoryTheory.Prod.fst_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (heq_of_eq hsrc.symm)
    · conv_rhs =>
        rw [← CategoryTheory.Prod.snd_map, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (heq_of_eq htgt.symm)

/-- If `e : Bicategory.Equivalence D E` has source whose `srcTgt D` is an isofibration (for
instance, when `D` is an equipment), then `e.hom` induces equivalences on all globular
hom-categories `LooseHom a b` (Shulman [Sh, Proposition 7.7]). -/
theorem isEquivalence_mapHomFunctor_of_equivalence (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have hsq_aux : ∀ {F₁ : LooseArrow D ⥤ LooseArrow E} {G₁ : D × D ⥤ E × E}
      (hFG : F₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ G₁),
      F₁ = (equivalenceToFiber e).equiv.functor → G₁ = (e.toTight.prod e.toTight).functor →
      (CategoryTheory.Functor.Fiber.mapSquare hFG (a, b)).IsEquivalence := by
    rintro _ _ _ rfl rfl
    exact (equivalenceToFiber e).isEquivalence_mapSquare (a, b)
  have hsq := hsq_aux e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (by dsimp [equivalenceToFiber]; exact e.toLooseArrow_functor.symm)
    (by simp [CategoryTheory.Equivalence.prod_functor])
  exact (PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    e.hom.toPrelaxDoubleFunctor a b).mp hsq

/-- General fibered equivalence criterion in `DblCat`: when `srcTgt D` is prefibered and both
`srcTgt D` and `srcTgt E` are isofibrations, a pseudo double functor `F : D ⟶ E` is the forward
part of an equivalence in `DblCat` iff `F.toFunctor` is an equivalence, `F.mapLooseArrow`
preserves cartesian morphisms, and every `F.mapHomFunctor a b` is an equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isPreFibered (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} E).IsIsofibration] :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        (∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u)
            (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.toTight.isEquivalence_functor, fun u φ _ => ?_,
      isEquivalence_mapHomFunctor_of_equivalence e⟩
    have hcart := (equivalenceToFiber e).isCartesian_map u φ
    dsimp only [equivalenceToFiber] at hcart
    rwa [CategoryTheory.Equivalence.prod_functor, e.toTight_functor,
      e.toLooseArrow_functor] at hcart
  · rintro ⟨hF, hcart, hhom⟩
    let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
    have : (e₀.prod e₀).functor.IsEquivalence := (e₀.prod e₀).isEquivalence_functor
    have hfib : ∀ S : D × D,
        (CategoryTheory.Functor.Fiber.mapSquare
          F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt S).IsEquivalence :=
      fun ⟨a, b⟩ => (PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
        F.toPrelaxDoubleFunctor a b).mpr (hhom a b)
    let ec := CategoryTheory.Functor.CompatibleEquivalence.ofMapSquare
      (e₀ := e₀.prod e₀) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart hfib
    let C := CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ rfl ec
      (CategoryTheory.Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)
    exact ⟨C.toEquivalence, C.toEquivalence_hom⟩

/-- Shulman's equivalence criterion for equipments (Shulman [Sh, Corollary 7.9]): a pseudo double
functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat` iff `F.toFunctor` is
an equivalence of categories and every hom-category functor `F.mapHomFunctor a b` is an
equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [exists_equivalence_hom_eq_iff_of_isPreFibered F]
  refine ⟨fun ⟨hF, _, hhom⟩ => ⟨hF, hhom⟩, fun ⟨hF, hhom⟩ => ⟨hF, fun u φ _ => ?_, hhom⟩⟩
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
    CategoryTheory.Functor.IsFibered.isStronglyCartesian_of_isCartesian
      (PseudoDoubleCategory.srcTgt D) u φ
  have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    PseudoDoubleFunctor.isStronglyCartesian_mapLooseArrow_map F u φ
  exact CategoryTheory.Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
    (PseudoDoubleCategory.srcTgt E) _ _

end DblCat

namespace EquipCat

/-- Equivalences in `EquipCat` are canonically in bijection with equivalences between the
underlying pseudo double categories in `DblCat`. -/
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
theorem equivalenceEquivDblCat_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv :=
  (rfl)

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `EquipCat`
iff `F.toFunctor` is an equivalence of categories and every hom-category functor
`F.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      ∃ e : Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  exact h.trans (DblCat.exists_equivalence_hom_eq_iff_of_isEquipment F)

end EquipCat

end TauCeti
