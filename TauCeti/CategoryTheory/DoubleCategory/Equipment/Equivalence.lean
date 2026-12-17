/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Equivalences and transport of equipments

This module develops the characterization of equivalences of equipments and transport of the
equipment property along equivalences of pseudo double categories (Shulman [Sh, §7]):

* `TauCeti.isIsofibration_srcTgt_iff_nonempty_companion` and
  `TauCeti.isIsofibration_srcTgt_iff_nonempty_conjoint`: `PseudoDoubleCategory.srcTgt D` is an
  isofibration iff every tight isomorphism admits a companion, equivalently a conjoint.
* `TauCeti.hasCompanions_of_equivalence`, `TauCeti.hasConjoints_of_equivalence`,
  `TauCeti.isEquipment_of_equivalence`, `TauCeti.isEquipment_of_equivalence_of_isIsofibration`, and
  `TauCeti.isEquipment_iff_of_equivalence`: an equivalence in `DblCat` into an equipment makes the
  domain an equipment whenever every tight isomorphism of the domain admits a companion
  (equivalently, `srcTgt D` is an isofibration).
* `TauCeti.PseudoDoubleFunctor.isCartesianCell_mapCell_of_isEquipment` and
  `TauCeti.PseudoDoubleFunctor.isStronglyCartesian_mapLooseArrow_map_of_isEquipment`: a pseudo
  double functor out of an equipment preserves cartesian cells without requiring its codomain to be
  an equipment.
* `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor`: the
  fiber functor on `srcTgt` induced by a prelax double functor is an equivalence iff the induced
  functor on globular hom-categories is an equivalence.
* `TauCeti.DblCat.CompatibleEquivalences.toFiberCompatibleEquivalence` and
  `TauCeti.DblCat.CompatibleEquivalences.ofFiberCompatibleEquivalence`: equivalence between
  compatible double equivalences in `DblCat` and `Functor.CompatibleEquivalence` over `srcTgt`.
* `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`,
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`,
  `TauCeti.DblCat.isEquipment_of_isEquivalence_mapHomFunctor`, and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`: Shulman's characterization of equivalences of
  equipments (Propositions 7.5, 7.7, and Corollary 7.9): a pseudo double functor `F : D ⟶ E` out
  of an equipment into a double category whose `srcTgt` is an isofibration (in particular, between
  equipments) is part of an equivalence iff its tight functor is an equivalence and every induced
  functor `F.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an equivalence.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Isofibration characterization of `srcTgt` -/

section Isofibration

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Every tight isomorphism in `D` has a companion iff every tight isomorphism in `D` has a
conjoint. -/
theorem nonempty_companion_iso_iff_nonempty_conjoint_iso :
    (∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) ↔
      (∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom)) := by
  constructor
  · intro h a b e
    obtain ⟨C⟩ := h e.symm
    exact ⟨C.toConjointInv e.symm⟩
  · intro h a b e
    obtain ⟨G⟩ := h e.symm
    exact ⟨G.toCompanionInv e.symm⟩

variable (D)

/-- The source–target functor `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every
tight isomorphism in `D` admits a companion. -/
theorem isIsofibration_srcTgt_iff_nonempty_companion :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom) := by
  rw [Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso]
  constructor
  · intro h a b e
    obtain ⟨X, φ, hφ⟩ := h ⟨b, b, looseId b⟩ (a, b) (e.prod (Iso.refl b))
    have hdom := @IsHomLift.domain_eq _ _ _ _ (PseudoDoubleCategory.srcTgt D) _ _ _ _
      (e.prod (Iso.refl b)).hom φ hφ.toIsHomLift
    rcases X with ⟨a', b', m⟩
    rw [srcTgt_obj] at hdom
    obtain ⟨ha', hb'⟩ := Prod.ext_iff.mp hdom
    dsimp only at ha' hb'
    subst a' b'
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ :=
      hφ.toIsHomLift
    have hφ' : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ := hφ
    have : IsCartesianCell (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ) :=
      (isStronglyCartesian_srcTgt_iff φ).mp hφ'
    exact ⟨Companion.ofRestriction (Restriction.ofIsCartesianCell
      (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ))⟩
  · intro h Y R e
    rcases R with ⟨a, b⟩
    let e₁ : a ≅ Y.src := (CategoryTheory.Prod.fst D D).mapIso e
    let e₂ : b ≅ Y.tgt := (CategoryTheory.Prod.snd D D).mapIso e
    obtain ⟨C₁⟩ := h e₁
    obtain ⟨C₂⟩ := nonempty_companion_iso_iff_nonempty_conjoint_iso.mp h e₂
    let R' := Restriction.ofCompanionConjoint C₁ Y.loose C₂
    have he : e.hom = CategoryTheory.Prod.mkHom e₁.hom e₂.hom := Prod.ext rfl rfl
    refine ⟨⟨a, b, R'.loose⟩, ⟨e₁.hom, e₂.hom, R'.cell⟩, ?_⟩
    rw [he]
    exact IsCartesianCell.isStronglyCartesian R'.cell

/-- The source–target functor `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every
tight isomorphism in `D` admits a conjoint. -/
theorem isIsofibration_srcTgt_iff_nonempty_conjoint :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom) :=
  (isIsofibration_srcTgt_iff_nonempty_companion D).trans
    nonempty_companion_iso_iff_nonempty_conjoint_iso

end Isofibration

/-! ### Transport of companions, conjoints, and equipments across equivalences -/

section Transport

variable {D E : DblCat.{u, v, w, x}}

private theorem tightness_unit_conj {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) {a b : D} (f : a ⟶ b) :
    e.toTight.unitIso.hom.app a ≫ e.inv.map (e.hom.map f) ≫ e.toTight.unitIso.inv.app b = f := by
  let η : 𝟭 D ≅ e.hom.toFunctor ⋙ e.inv.toFunctor := e.toTight.unitIso
  have hnat : f ≫ η.hom.app b = η.hom.app a ≫ e.inv.map (e.hom.map f) := η.hom.naturality f
  calc e.toTight.unitIso.hom.app a ≫ e.inv.map (e.hom.map f) ≫ e.toTight.unitIso.inv.app b
    _ = (η.hom.app a ≫ e.inv.map (e.hom.map f)) ≫ η.inv.app b := (Category.assoc _ _ _).symm
    _ = (f ≫ η.hom.app b) ≫ η.inv.app b := by rw [hnat]
    _ = f := by rw [Category.assoc, Iso.hom_inv_id_app]; exact Category.comp_id f

/-- If `D` and `E` are equivalent in `DblCat`, `E` has companions, and every tight isomorphism of
`D` has a companion, then `D` has companions. -/
theorem hasCompanions_of_equivalence (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨C₁⟩ := hiso (e.toTight.unitIso.app a)
    let C₂ := e.inv.mapCompanion (Companion.choose (e.hom.map f))
    obtain ⟨C₃⟩ := hiso (e.toTight.unitIso.app b).symm
    exact ⟨(C₁.comp (C₂.comp C₃)).cast (tightness_unit_conj e f)⟩

/-- If `D` and `E` are equivalent in `DblCat`, `E` has conjoints, and every tight isomorphism of
`D` has a conjoint, then `D` has conjoints. -/
theorem hasConjoints_of_equivalence (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨G₁⟩ := hiso (e.toTight.unitIso.app a)
    let G₂ := e.inv.mapConjoint (Conjoint.choose (e.hom.map f))
    obtain ⟨G₃⟩ := hiso (e.toTight.unitIso.app b).symm
    exact ⟨(G₁.comp (G₂.comp G₃)).cast (tightness_unit_conj e f)⟩

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and every tight isomorphism of
`D` has a companion, then `D` is an equipment (Shulman [Sh, §7]). -/
theorem isEquipment_of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  haveI : HasCompanions D := hasCompanions_of_equivalence e hiso
  haveI : HasConjoints D :=
    hasConjoints_of_equivalence e (nonempty_companion_iso_iff_nonempty_conjoint_iso.mp hiso)
  IsEquipment.of_hasCompanions_hasConjoints

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and `srcTgt D` is an
isofibration, then `D` is an equipment. -/
theorem isEquipment_of_equivalence_of_isIsofibration (e : Bicategory.Equivalence D E)
    [IsEquipment E] [(PseudoDoubleCategory.srcTgt D).IsIsofibration] : IsEquipment D :=
  isEquipment_of_equivalence e ((isIsofibration_srcTgt_iff_nonempty_companion D).mp inferInstance)

/-- Across an equivalence in `DblCat` between pseudo double categories whose `srcTgt` functors are
isofibrations, `D` is an equipment iff `E` is an equipment. -/
theorem isEquipment_iff_of_equivalence (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => isEquipment_of_equivalence_of_isIsofibration e.symm,
    fun _ => isEquipment_of_equivalence_of_isIsofibration e⟩

end Transport

/-! ### Cartesian preservation out of an equipment -/

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A pseudo double functor out of an equipment preserves cartesian cells, without assuming that the
codomain is an equipment. -/
theorem isCartesianCell_mapCell_of_isEquipment [IsEquipment D] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] : IsCartesianCell (F.mapCell α) :=
  F.toLax.isCartesianCell_mapCell_of_companion_of_conjoint
    (Companion.choose f) (Conjoint.choose g)
    (F.mapCompanion (Companion.choose f)) (F.mapConjoint (Conjoint.choose g)) α

/-- A pseudo double functor out of an equipment sends strongly cartesian morphisms for `srcTgt D`
to strongly cartesian morphisms for `srcTgt E`, without assuming `IsEquipment E`. -/
theorem isStronglyCartesian_mapLooseArrow_map_of_isEquipment [IsEquipment D]
    (F : PseudoDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [h : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  subst_hom_lift (PseudoDoubleCategory.srcTgt D) u φ
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨c, d, n⟩
  rcases φ with ⟨f, g, α⟩
  have : IsCartesianCell α := (isCartesianCell_iff_isStronglyCartesian α).mpr h
  have : IsCartesianCell (F.mapCell α) := F.isCartesianCell_mapCell_of_isEquipment α
  exact IsCartesianCell.isStronglyCartesian (F.mapCell α)

end PseudoDoubleFunctor

/-! ### Fiber functors and `mapHomFunctor` -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under `LooseArrow.looseHomToFiber`, the fiber functor induced by `F.mapLooseArrow` over
`(a, b)` agrees strictly with `F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙ Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => Subtype.ext rfl) fun {m n} α => ?_
  have hL : ((LooseArrow.looseHomToFiber a b ⋙
      Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).map α).val =
      ⟨F.map (𝟙 a), F.map (𝟙 b), F.mapCell α⟩ := rfl
  have hR : ((F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).map α).val =
      ⟨𝟙 (F.obj a), 𝟙 (F.obj b), (F.mapCell α).cast (F.map_id a) (F.map_id b)⟩ := by
    rw [CategoryTheory.Functor.comp_map, PrelaxDoubleFunctor.mapHomFunctor_map,
      PrelaxDoubleFunctor.mapGlobular_def]
    rfl
  exact LooseArrow.fiber_hom_hext (Subtype.ext rfl) (Subtype.ext rfl)
    (by rw [hL, hR]; exact heq_of_eq (F.map_id a))
    (by rw [hL, hR]; exact heq_of_eq (F.map_id b))
    (by rw [hL, hR]; exact (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm)

/-- The fiber functor `Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)` is an equivalence iff
`F.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have h₁ : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]
    exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have h₂ : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]
    exact (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  have hsq := looseHomToFiber_comp_mapSquare F a b
  constructor
  · intro _
    have : (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
      hsq ▸ inferInstance
    exact CategoryTheory.Functor.isEquivalence_of_comp_right (F.mapHomFunctor a b)
      (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence :=
      hsq.symm ▸ inferInstance
    exact CategoryTheory.Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

end PrelaxDoubleFunctor

/-! ### Bridge to `Functor.CompatibleEquivalence` -/

namespace DblCat.CompatibleEquivalences

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E}

private theorem prod_conj_eqToHom_fst {C : Type*} [Category* C] {P Q R S : C × C}
    (h₁ : P = Q) (f : Q ⟶ R) (h₂ : R = S) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂).1 =
      eqToHom (congrArg Prod.fst h₁) ≫ f.1 ≫ eqToHom (congrArg Prod.fst h₂) := by
  subst h₁ h₂
  simp

private theorem prod_conj_eqToHom_snd {C : Type*} [Category* C] {P Q R S : C × C}
    (h₁ : P = Q) (f : Q ⟶ R) (h₂ : R = S) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂).2 =
      eqToHom (congrArg Prod.snd h₁) ≫ f.2 ≫ eqToHom (congrArg Prod.snd h₂) := by
  subst h₁ h₂
  simp

private theorem prod_heq {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : D}
    (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂')
    {x : (a₁ ⟶ a₂) × (b₁ ⟶ b₂)} {y : (a₁' ⟶ a₂') × (b₁' ⟶ b₂')}
    (h₁ : x.1 ≍ y.1) (h₂ : x.2 ≍ y.2) : x ≍ y := by
  subst ha₁ ha₂ hb₁ hb₂
  exact heq_of_eq (Prod.ext (eq_of_heq h₁) (eq_of_heq h₂))

/-- View `DblCat.CompatibleEquivalences F` as a `Functor.CompatibleEquivalence` between the
source–target functors `srcTgt D` and `srcTgt E` over `C.tight.prod C.tight`. -/
def toFiberCompatibleEquivalence (C : CompatibleEquivalences F) :
    CategoryTheory.Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    rw [C.looseArrow_functor, Equivalence.prod_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := by
    refine CategoryTheory.Functor.ext (fun Y => Prod.ext
      (CategoryTheory.Functor.congr_obj C.inverse_src Y)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y))
      fun {Y₁ Y₂} φ => ?_
    have h₁ : ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.src D).map φ) ≍
        ((PseudoDoubleCategory.src E ⋙ C.tight.inverse).map φ) :=
      (conj_eqToHom_iff_heq' _ _ (CategoryTheory.Functor.congr_obj C.inverse_src Y₁)
        (CategoryTheory.Functor.congr_obj C.inverse_src Y₂).symm).mp (by
        simpa using CategoryTheory.Functor.congr_hom C.inverse_src φ)
    have h₂ : ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D).map φ) ≍
        ((PseudoDoubleCategory.tgt E ⋙ C.tight.inverse).map φ) :=
      (conj_eqToHom_iff_heq' _ _ (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₁)
        (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₂).symm).mp (by
        simpa using CategoryTheory.Functor.congr_hom C.inverse_tgt φ)
    refine (conj_eqToHom_iff_heq' _ _ _ _).mpr ?_
    exact prod_heq (CategoryTheory.Functor.congr_obj C.inverse_src Y₁)
      (CategoryTheory.Functor.congr_obj C.inverse_src Y₂)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₁)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₂) h₁ h₂
  unit_isHomLift X := by
    have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
        PseudoDoubleCategory.src D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor,
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src]
    have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
        PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor,
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt]
    refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt D)
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) rfl ?_ ?_
    · exact Prod.ext
        ((CategoryTheory.Functor.congr_obj C.inverse_src _).trans
          (congrArg C.tight.inverse.obj (CategoryTheory.Functor.congr_obj hsrc X)))
        ((CategoryTheory.Functor.congr_obj C.inverse_tgt _).trans
          (congrArg C.tight.inverse.obj (CategoryTheory.Functor.congr_obj htgt X)))
    · refine Prod.ext ?_ ?_
      · rw [prod_conj_eqToHom_fst, PseudoDoubleCategory.srcTgt_map]
        exact ((conj_eqToHom_iff_heq' ((C.tight.prod C.tight).unit.app
            ((PseudoDoubleCategory.srcTgt D).obj X)).1
            (C.looseArrow.unitIso.hom.app X).left rfl _).mpr (C.unitIso_hom_left X).symm)
      · rw [prod_conj_eqToHom_snd, PseudoDoubleCategory.srcTgt_map]
        exact ((conj_eqToHom_iff_heq' ((C.tight.prod C.tight).unit.app
            ((PseudoDoubleCategory.srcTgt D).obj X)).2
            (C.looseArrow.unitIso.hom.app X).right rfl _).mpr (C.unitIso_hom_right X).symm)
  counit_isHomLift Y := by
    have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
        PseudoDoubleCategory.src D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor,
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src]
    have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
        PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor,
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt]
    refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt E)
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) ?_ rfl ?_
    · exact Prod.ext
        ((CategoryTheory.Functor.congr_obj hsrc _).trans
          (congrArg C.tight.functor.obj (CategoryTheory.Functor.congr_obj C.inverse_src Y)))
        ((CategoryTheory.Functor.congr_obj htgt _).trans
          (congrArg C.tight.functor.obj (CategoryTheory.Functor.congr_obj C.inverse_tgt Y)))
    · refine Prod.ext ?_ ?_
      · rw [prod_conj_eqToHom_fst, PseudoDoubleCategory.srcTgt_map]
        exact ((conj_eqToHom_iff_heq' ((C.tight.prod C.tight).counit.app
            ((PseudoDoubleCategory.srcTgt E).obj Y)).1
            (C.looseArrow.counitIso.hom.app Y).left _ rfl).mpr (C.counitIso_hom_left Y).symm)
      · rw [prod_conj_eqToHom_snd, PseudoDoubleCategory.srcTgt_map]
        exact ((conj_eqToHom_iff_heq' ((C.tight.prod C.tight).counit.app
            ((PseudoDoubleCategory.srcTgt E).obj Y)).2
            (C.looseArrow.counitIso.hom.app Y).right _ rfl).mpr (C.counitIso_hom_right Y).symm)

@[simp]
theorem toFiberCompatibleEquivalence_equiv (C : CompatibleEquivalences F) :
    C.toFiberCompatibleEquivalence.equiv = C.looseArrow :=
  (rfl)

/-- Reconstruct `DblCat.CompatibleEquivalences F` from a `Functor.CompatibleEquivalence` between
`srcTgt D` and `srcTgt E` over `e₀.prod e₀`. -/
def ofFiberCompatibleEquivalence (e₀ : D ≌ E) (h₀ : e₀.functor = F.toFunctor)
    (ec : CategoryTheory.Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (h₁ : ec.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := ec.equiv
  tight_functor := h₀
  looseArrow_functor := h₁
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) ec.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) ec.inverse_comp
  unitIso_hom_left X := by
    have hlift := ec.unit_isHomLift X
    have hfac := IsHomLift.fac (PseudoDoubleCategory.srcTgt D)
      ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (ec.equiv.unit.app X)
    have h1 := congrArg Prod.fst hfac
    rw [prod_conj_eqToHom_fst, PseudoDoubleCategory.srcTgt_map] at h1
    have hunit1 : ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)).1 =
        e₀.unitIso.hom.app X.src := rfl
    rw [hunit1] at h1
    simp only [eqToHom_refl, Category.id_comp] at h1
    have h1' : e₀.unitIso.hom.app X.src = (ec.equiv.unitIso.hom.app X).left ≫ eqToHom _ := h1
    exact ((conj_eqToHom_iff_heq' (e₀.unitIso.hom.app X.src)
        (ec.equiv.unitIso.hom.app X).left rfl _).mp (by simpa using h1')).symm
  unitIso_hom_right X := by
    have hlift := ec.unit_isHomLift X
    have hfac := IsHomLift.fac (PseudoDoubleCategory.srcTgt D)
      ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (ec.equiv.unit.app X)
    have h2 := congrArg Prod.snd hfac
    rw [prod_conj_eqToHom_snd, PseudoDoubleCategory.srcTgt_map] at h2
    have hunit2 : ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)).2 =
        e₀.unitIso.hom.app X.tgt := rfl
    rw [hunit2] at h2
    simp only [eqToHom_refl, Category.id_comp] at h2
    have h2' : e₀.unitIso.hom.app X.tgt = (ec.equiv.unitIso.hom.app X).right ≫ eqToHom _ := h2
    exact ((conj_eqToHom_iff_heq' (e₀.unitIso.hom.app X.tgt)
        (ec.equiv.unitIso.hom.app X).right rfl _).mp (by simpa using h2')).symm

@[simp]
theorem ofFiberCompatibleEquivalence_tight (e₀ : D ≌ E) (h₀ : e₀.functor = F.toFunctor)
    (ec : CategoryTheory.Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (h₁ : ec.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence e₀ h₀ ec h₁).tight = e₀ :=
  (rfl)

@[simp]
theorem ofFiberCompatibleEquivalence_looseArrow (e₀ : D ≌ E) (h₀ : e₀.functor = F.toFunctor)
    (ec : CategoryTheory.Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (h₁ : ec.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence e₀ h₀ ec h₁).looseArrow = ec.equiv :=
  (rfl)

end DblCat.CompatibleEquivalences

end TauCeti

/-! ### Characterization of equivalences of equipments (Shulman, Corollary 7.9) -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

/-- An equivalence in `DblCat` out of a pseudo double category whose `srcTgt` functor is an
isofibration (in particular, out of an equipment) induces an equivalence on every globular
hom-category (Shulman [Sh, Proposition 7.5]). -/
theorem isEquivalence_mapHomFunctor {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let C := e.toCompatibleEquivalences
  let ec := C.toFiberCompatibleEquivalence
  have hfun : (C.tight.prod C.tight).functor = e.hom.toFunctor.prod e.hom.toFunctor := by
    rw [Equivalence.prod_functor, C.tight_functor]
  have hfib : (Functor.Fiber.mapSquare ec.functor_comp (a, b)).IsEquivalence :=
    ec.isEquivalence_mapSquare (a, b)
  have hcongr : ∀ {F₁ F₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E}
      (_ : F₁ = F₂) (_ : f₁ = f₂)
      (w₁ : F₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
      (_ : F₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
      (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
        (Functor.Fiber.mapSquare ‹_› (a, b)).IsEquivalence := by
    rintro F₁ F₂ f₁ f₂ rfl rfl w₁ _w₂ h
    exact h
  have : (Functor.Fiber.mapSquare e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      (a, b)).IsEquivalence :=
    hcongr C.looseArrow_functor hfun ec.functor_comp
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hfib
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    a b).mp this

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory _root_.CategoryTheory.Bicategory

/-- A pseudo double functor `F : D ⟶ E` from an equipment into a pseudo double category whose
`srcTgt` is an isofibration extends to an equivalence in `DblCat` whenever `F.toFunctor` is an
equivalence and every induced functor on globular hom-categories `F.mapHomFunctor a b` is an
equivalence (Shulman [Sh, Proposition 7.7]). -/
theorem exists_equivalence_hom_eq_of_isEquivalence_mapHomFunctor
    {D E : DblCat.{u, v, w, x}} [IsEquipment D]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    ∃ e : Bicategory.Equivalence D E, e.hom = F := by
  let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
  have hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((e₀.prod e₀).functor.map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
    intro R S X Y u φ _
    have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
    have hprod : (e₀.prod e₀).functor = F.toFunctor.prod F.toFunctor := rfl
    have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
        ((e₀.prod e₀).functor.map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
      rw [hprod]
      exact F.isStronglyCartesian_mapLooseArrow_map_of_isEquipment u φ
    exact CategoryTheory.Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _
  have hfib' : ∀ S : D × D,
      (CategoryTheory.Functor.Fiber.mapSquare
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt S).IsEquivalence :=
    fun S => (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
      S.1 S.2).mpr (hfib S.1 S.2)
  let ec := CategoryTheory.Functor.CompatibleEquivalence.ofMapSquare
    (e₀ := e₀.prod e₀) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart hfib'
  let C := CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ rfl ec
    (CategoryTheory.Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)
  exact ⟨C.toEquivalence, C.toEquivalence_hom⟩

/-- A pseudo double functor `F : D ⟶ E` from an equipment into a pseudo double category whose
`srcTgt` is an isofibration is part of an equivalence in `DblCat` iff `F.toFunctor` is an
equivalence and every induced functor on globular hom-categories is an equivalence
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment
    {D E : DblCat.{u, v, w, x}} [IsEquipment D]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨hF, hfib⟩
    exact exists_equivalence_hom_eq_of_isEquivalence_mapHomFunctor F hfib

/-- If `D` is an equipment, `srcTgt E` is an isofibration, and a pseudo double functor `F : D ⟶ E`
is an equivalence on tight categories and on every globular hom-category, then `E` is an
equipment. -/
theorem isEquipment_of_isEquivalence_mapHomFunctor
    {D E : DblCat.{u, v, w, x}} [IsEquipment D]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    IsEquipment E := by
  obtain ⟨e, _⟩ := exists_equivalence_hom_eq_of_isEquivalence_mapHomFunctor F hfib
  exact isEquipment_of_equivalence_of_isIsofibration e.symm

end TauCeti.DblCat

namespace TauCeti.EquipCat

open CategoryTheory _root_.CategoryTheory.Bicategory

/-- Equivalences in `EquipCat` are in bijection with equivalences in `DblCat` between the
underlying pseudo double categories. -/
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    Bicategory.Equivalence D E ≃ Bicategory.Equivalence D.toDblCat E.toDblCat where
  toFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := by
        apply Iso.ext
        have h := e.left_triangle_hom
        simp only [Bicategory.leftZigzagIso_hom, Bicategory.leftZigzag, bicategoricalComp,
          Iso.trans_hom, Iso.symm_hom] at h ⊢
        simpa [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          Bicategory.Strict.associator_eqToIso, EquipCat.whiskerLeft_def,
          EquipCat.whiskerRight_def, DblCat.whiskerLeft_def, DblCat.whiskerRight_def] using h }
  invFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := by
        apply Iso.ext
        have h := e.left_triangle_hom
        simp only [Bicategory.leftZigzagIso_hom, Bicategory.leftZigzag, bicategoricalComp,
          Iso.trans_hom, Iso.symm_hom] at h ⊢
        simpa [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          Bicategory.Strict.associator_eqToIso, EquipCat.whiskerLeft_def,
          EquipCat.whiskerRight_def, DblCat.whiskerLeft_def, DblCat.whiskerRight_def] using h }
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

@[simp]
theorem equivalenceEquivDblCat_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

theorem equivalenceEquivDblCat_apply_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    HEq (equivalenceEquivDblCat D E e).unit e.unit := by
  unfold equivalenceEquivDblCat
  rfl

theorem equivalenceEquivDblCat_apply_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    HEq (equivalenceEquivDblCat D E e).counit e.counit := by
  unfold equivalenceEquivDblCat
  rfl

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

theorem equivalenceEquivDblCat_symm_apply_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    HEq ((equivalenceEquivDblCat D E).symm e).unit e.unit := by
  unfold equivalenceEquivDblCat
  rfl

theorem equivalenceEquivDblCat_symm_apply_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    HEq ((equivalenceEquivDblCat D E).symm e).counit e.counit := by
  unfold equivalenceEquivDblCat
  rfl

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in
`EquipCat` iff `F.toFunctor` is an equivalence and every induced functor on globular hom-categories
`F.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      (∃ e : Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F) :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  exact h.trans (DblCat.exists_equivalence_hom_eq_iff_of_isEquipment (D := D.toDblCat)
    (E := E.toDblCat) F)

end TauCeti.EquipCat
