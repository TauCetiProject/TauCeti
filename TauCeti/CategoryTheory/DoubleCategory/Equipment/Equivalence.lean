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
3. **Fiberwise equivalence criterion for equipments**: a pseudo double functor `F : D ⟶ E`
   between equipments is part of an equivalence in `DblCat` (equivalently in `EquipCat`) iff its
   tight functor `F.toFunctor` is an equivalence and every hom-category functor
   `F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence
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

/-- `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight isomorphism in `D` has a
companion. -/
theorem isIsofibration_srcTgt_iff_nonempty_companion_iso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom) := by
  rw [isIsofibration_srcTgt_iff_nonempty_restriction_iso D]
  refine ⟨fun h a b e => ?_, fun h a b c d e₁ n e₂ => ?_⟩
  · obtain ⟨R⟩ := h e (looseId b) (Iso.refl b)
    exact ⟨Companion.ofRestriction R⟩
  · obtain ⟨F⟩ := h e₁
    obtain ⟨G'⟩ := h e₂.symm
    exact ⟨Restriction.ofCompanionConjoint F n (G'.toConjointInv e₂.symm)⟩

/-- `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight isomorphism in `D` has a
conjoint. -/
theorem isIsofibration_srcTgt_iff_nonempty_conjoint_iso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom) := by
  rw [isIsofibration_srcTgt_iff_nonempty_companion_iso D]
  exact ⟨fun h _ _ e => let ⟨F⟩ := h e.symm; ⟨F.toConjointInv e.symm⟩,
    fun h _ _ e => let ⟨G⟩ := h e.symm; ⟨G.toCompanionInv e.symm⟩⟩

end Isofibration

/-! ### Transport of companions, conjoints, and equipments -/

section Transport

private theorem retract_hom_eq
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    {a b : D} (f : a ⟶ b) :
    η.hom.app a ≫ G.map (F.map f) ≫ η.inv.app b = f := by
  simpa using NatIso.naturality_2 η f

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
    exact ⟨(C₁.comp (C_GF.comp C₂)).cast (retract_hom_eq F G η f)⟩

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
    exact ⟨(C₁.comp (C_GF.comp C₂)).cast (retract_hom_eq F G η f)⟩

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

/-! ### Shulman's equivalence criterion -/

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

/-- Transfer `IsEquivalence` of `Fiber.mapSquare` across functor equalities. -/
private theorem isEquivalence_mapSquare_of_eq
    {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]
    {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F₁ F₂ : 𝒳 ⥤ 𝒴} {f₁ f₂ : 𝒮 ⥤ 𝒯}
    {w₁ : F₁ ⋙ q = p ⋙ f₁} {w₂ : F₂ ⋙ q = p ⋙ f₂} (hF : F₁ = F₂) (hf : f₁ = f₂) (S : 𝒮)
    (h : (CategoryTheory.Functor.Fiber.mapSquare w₁ S).IsEquivalence) :
    (CategoryTheory.Functor.Fiber.mapSquare w₂ S).IsEquivalence := by
  subst hF hf
  exact h

/-- If `e : Bicategory.Equivalence D E` has source whose `srcTgt D` is an isofibration (for
instance, when `D` is an equipment), then `e.hom` induces equivalences on all globular
hom-categories `LooseHom a b` (Shulman [Sh, Proposition 7.7]). -/
theorem isEquivalence_mapHomFunctor_of_equivalence (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have hF : e.toCompatibleEquivalences.toFiberCompatibleEquivalence.equiv.functor =
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow := by
    rw [CompatibleEquivalences.toFiberCompatibleEquivalence_equiv,
      e.toCompatibleEquivalences_looseArrow, e.toLooseArrow_functor]
  have hf : (e.toCompatibleEquivalences.tight.prod e.toCompatibleEquivalences.tight).functor =
      e.hom.toFunctor.prod e.hom.toFunctor := by
    rw [e.toCompatibleEquivalences_tight, CategoryTheory.Equivalence.prod_functor,
      e.toTight_functor]
  have hsq := isEquivalence_mapSquare_of_eq
    (w₁ := e.toCompatibleEquivalences.toFiberCompatibleEquivalence.functor_comp)
    (w₂ := e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt)
    hF hf (a, b)
    (e.toCompatibleEquivalences.toFiberCompatibleEquivalence.isEquivalence_mapSquare (a, b))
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
  rw [DblCat.exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences F]
  have hfib : Nonempty (CompatibleEquivalences F) ↔
      ∃ (e₀ : CategoryTheory.Equivalence D E) (_ : e₀.functor = F.toFunctor)
        (e : CategoryTheory.Functor.CompatibleEquivalence
          (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀)),
        e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow :=
    ⟨fun ⟨C⟩ => ⟨C.tight, C.tight_functor, C.toFiberCompatibleEquivalence, by
        rw [CompatibleEquivalences.toFiberCompatibleEquivalence_equiv, C.looseArrow_functor]⟩,
      fun ⟨e₀, ht, e, hl⟩ =>
        ⟨CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ ht e hl⟩⟩
  rw [hfib]
  constructor
  · rintro ⟨e₀, ht, e, hl⟩
    have hprod : (e₀.prod e₀).functor = F.toFunctor.prod F.toFunctor := by
      rw [CategoryTheory.Equivalence.prod_functor, ht]
    have w : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ PseudoDoubleCategory.srcTgt E =
        PseudoDoubleCategory.srcTgt D ⋙ (e₀.prod e₀).functor := by
      rw [hprod]
      exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    obtain ⟨hcart, hsq⟩ :=
      (CategoryTheory.Functor.CompatibleEquivalence.exists_compatibleEquivalence_over_iff w).mp
        ⟨e, hl⟩
    refine ⟨ht ▸ e₀.isEquivalence_functor, fun u φ _ => ?_, fun a b => ?_⟩
    · rw [← hprod]
      exact hcart u φ
    · exact (PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
        F.toPrelaxDoubleFunctor a b).mp
        (isEquivalence_mapSquare_of_eq rfl hprod (a, b) (hsq (a, b)))
  · rintro ⟨hF, hcart, hhom⟩
    let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
    have he₀ : e₀.functor = F.toFunctor := rfl
    have hprod : (e₀.prod e₀).functor = F.toFunctor.prod F.toFunctor :=
      CategoryTheory.Equivalence.prod_functor e₀ e₀
    have w : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ PseudoDoubleCategory.srcTgt E =
        PseudoDoubleCategory.srcTgt D ⋙ (e₀.prod e₀).functor := by
      rw [hprod]
      exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    obtain ⟨e, he⟩ :=
      (CategoryTheory.Functor.CompatibleEquivalence.exists_compatibleEquivalence_over_iff w).mpr
        ⟨fun u φ _ => by rw [hprod]; exact hcart u φ,
          fun ⟨a, b⟩ => (PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
            F.toPrelaxDoubleFunctor a b).mpr (hhom a b)⟩
    exact ⟨e₀, he₀, e, he⟩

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
