/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Equivalences of equipments and transfer of the equipment property

A pseudo double category `D` whose source–target functor `srcTgt D : LooseArrow D ⥤ D × D` is
an isofibration is precisely one in which every tight isomorphism has a companion (equivalently,
a conjoint). Under this hypothesis, `IsEquipment` transfers along any natural isomorphism
`𝟭 D ≅ H` whose values on `H.map f` have companions and conjoints, and in particular transfers
backwards along any equivalence `Bicategory.Equivalence D E` in `DblCat` from an equipment `E`
to `D`.

On the functor side, the fiber functors `Functor.Fiber.mapSquare` induced by a prelax double
functor `F` over `srcTgt` are identified with
`F.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)`.
For lax, oplax, and pseudo double functors between equipments, this yields local-to-global
detection of faithfulness, fullness, and equivalences on `LooseArrow` via the fibered-category
criteria in `TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic`. Bridging
`DblCat.CompatibleEquivalences` with `Functor.CompatibleEquivalence` gives Shulman's Corollary 7.9:
a pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
(and in `EquipCat`) iff `F.toFunctor` is an equivalence of tight categories and every
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence.

## Main declarations

* `TauCeti.isIsofibration_srcTgt_iff_nonempty_companion_iso`: `srcTgt D` is an isofibration iff
  every tight isomorphism in `D` admits a companion.
* `TauCeti.IsEquipment.of_natIso` and `TauCeti.DblCat.isEquipment_of_equivalence`: transfer of
  `IsEquipment` along natural isomorphisms and equivalences in `DblCat` when tight isomorphisms
  have companions.
* `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff`: identification of fiber functors
  over `srcTgt` with `mapHomFunctor`.
* `TauCeti.LaxDoubleFunctor.isEquivalence_mapLooseArrow`,
  `TauCeti.OplaxDoubleFunctor.isEquivalence_mapLooseArrow`, and
  `TauCeti.PseudoDoubleFunctor.isEquivalence_mapLooseArrow`: detection of equivalences on
  `LooseArrow` from the tight functor and `mapHomFunctor`.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_looseHom` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_looseHom`: Shulman's
  characterization of equivalences between equipments.

## References

* A. Grothendieck and M. Raynaud, *SGA 1* (Exposé VI).
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

/-! ### Isofibration characterization and transfer of `IsEquipment` -/

section Isofibration

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Every tight isomorphism has a companion iff every tight isomorphism has a conjoint. -/
theorem nonempty_companion_iso_iff_nonempty_conjoint_iso :
    (∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom) :=
  ⟨fun h _ _ e => let ⟨F⟩ := h e.symm; ⟨F.toConjointInv e.symm⟩,
    fun h _ _ e => let ⟨G⟩ := h e.symm; ⟨G.toCompanionInv e.symm⟩⟩

/-- The source–target functor `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every
tight isomorphism in `D` has a companion. -/
theorem isIsofibration_srcTgt_iff_nonempty_companion_iso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom) := by
  rw [Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso]
  constructor
  · intro h a b e
    obtain ⟨⟨a', b', m⟩, φ, hφ⟩ :=
      h ⟨b, b, looseId b⟩ (a, b) (CategoryTheory.Iso.prod e (Iso.refl b))
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Iso.prod e (Iso.refl b)).hom φ := hφ.toIsHomLift
    have hdom := IsHomLift.domain_eq
      (PseudoDoubleCategory.srcTgt D) (CategoryTheory.Iso.prod e (Iso.refl b)).hom φ
    obtain ⟨ha', hb'⟩ := Prod.mk.inj hdom
    dsimp only at ha' hb'
    subst a' b'
    have hφ' : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
        (CategoryTheory.Prod.mkHom e.hom (𝟙 b)) φ := hφ
    have hcart : IsCartesianCell (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ) :=
      (isStronglyCartesian_srcTgt_iff φ).mp hφ'
    exact ⟨Companion.ofRestriction (Restriction.ofIsCartesianCell
      (LooseArrow.cellOfIsHomLift (f := e.hom) (g := 𝟙 b) φ))⟩
  · intro h ⟨c, d, n⟩ ⟨a, b⟩ e
    obtain ⟨F⟩ := h ((CategoryTheory.Prod.fst D D).mapIso e)
    obtain ⟨G⟩ := (nonempty_companion_iso_iff_nonempty_conjoint_iso D).mp h
      ((CategoryTheory.Prod.snd D D).mapIso e)
    let R := Restriction.ofCompanionConjoint F n G
    exact ⟨⟨a, b, R.loose⟩, ⟨e.hom.1, e.hom.2, R.cell⟩, R.isCartesianCell.isStronglyCartesian⟩

end Isofibration

section Transfer

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Transfer `HasCompanions` along a natural isomorphism `η : 𝟭 D ≅ H` when every `H.map f`
has a companion and every tight isomorphism has a companion. -/
theorem HasCompanions.of_natIso (H : D ⥤ D) (η : 𝟭 D ≅ H)
    (hH : ∀ {a b : D} (f : a ⟶ b), Nonempty (Companion (H.map f)))
    (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hH f
    obtain ⟨C₃⟩ := hiso (η.app b).symm
    have hf : (η.hom.app a ≫ H.map f) ≫ η.inv.app b = f := by
      simp
    exact ⟨((C₁.comp C₂).comp C₃).cast hf⟩

/-- Transfer `HasConjoints` along a natural isomorphism `η : 𝟭 D ≅ H` when every `H.map f`
has a conjoint and every tight isomorphism has a conjoint. -/
theorem HasConjoints.of_natIso (H : D ⥤ D) (η : 𝟭 D ≅ H)
    (hH : ∀ {a b : D} (f : a ⟶ b), Nonempty (Conjoint (H.map f)))
    (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom)) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hH f
    obtain ⟨C₃⟩ := hiso (η.app b).symm
    have hf : (η.hom.app a ≫ H.map f) ≫ η.inv.app b = f := by
      simp
    exact ⟨((C₁.comp C₂).comp C₃).cast hf⟩

/-- Transfer `IsEquipment` along a natural isomorphism `η : 𝟭 D ≅ H` when every `H.map f`
has a companion and a conjoint and every tight isomorphism has a companion. -/
theorem IsEquipment.of_natIso (H : D ⥤ D) (η : 𝟭 D ≅ H)
    (hcomp : ∀ {a b : D} (f : a ⟶ b), Nonempty (Companion (H.map f)))
    (hconj : ∀ {a b : D} (f : a ⟶ b), Nonempty (Conjoint (H.map f)))
    (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :
    IsEquipment D :=
  have : HasCompanions D := HasCompanions.of_natIso H η hcomp hiso
  have : HasConjoints D := HasConjoints.of_natIso H η hconj
    ((nonempty_companion_iso_iff_nonempty_conjoint_iso D).mp hiso)
  IsEquipment.of_hasCompanions_hasConjoints

end Transfer

namespace DblCat

/-- If `D` and `E` are equivalent in `DblCat`, `E` has companions, and every tight isomorphism
of `D` has a companion, then `D` has companions. -/
theorem hasCompanions_of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [HasCompanions E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    HasCompanions D :=
  HasCompanions.of_natIso (e.toTight.functor ⋙ e.toTight.inverse) e.toTight.unitIso
    (fun f => ⟨e.inv.mapCompanion (Companion.choose (e.hom.map f))⟩) hiso

/-- If `D` and `E` are equivalent in `DblCat`, `E` has conjoints, and every tight isomorphism
of `D` has a companion, then `D` has conjoints. -/
theorem hasConjoints_of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [HasConjoints E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    HasConjoints D :=
  HasConjoints.of_natIso (e.toTight.functor ⋙ e.toTight.inverse) e.toTight.unitIso
    (fun f => ⟨e.inv.mapConjoint (Conjoint.choose (e.hom.map f))⟩)
    ((nonempty_companion_iso_iff_nonempty_conjoint_iso D).mp hiso)

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and every tight isomorphism
of `D` has a companion, then `D` is an equipment (Shulman [Sh, §7]). -/
theorem isEquipment_of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [IsEquipment E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D :=
  have : HasCompanions D := hasCompanions_of_equivalence e hiso
  have : HasConjoints D := hasConjoints_of_equivalence e hiso
  IsEquipment.of_hasCompanions_hasConjoints

/-- Across an equivalence in `DblCat` between double categories whose tight isomorphisms admit
companions, one side is an equipment iff the other is. -/
theorem isEquipment_iff_of_equivalence {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    (hD : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom))
    (hE : ∀ {a b : E} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => isEquipment_of_equivalence e.symm hE, fun _ => isEquipment_of_equivalence e hD⟩

end DblCat

/-! ### Fiber-square identification and local-to-global criteria -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- `Functor.Fiber.mapSquare` over `srcTgt` agrees with `mapHomFunctor` under `looseHomToFiber`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun {m n} α => ?_
  refine LooseArrow.fiber_hom_hext rfl rfl (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b)) ?_
  have h1 : (Functor.Fiber.fiberInclusion.map
      ((Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).map
        ((LooseArrow.looseHomToFiber a b).map α))).cell = F.mapCell α := rfl
  have h2 : (Functor.Fiber.fiberInclusion.map
      ((LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).map
        ((F.mapHomFunctor a b).map α))).cell = F.mapGlobular α := rfl
  exact (heq_of_eq h1).trans ((Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm.trans
    (heq_of_eq ((mapGlobular_def F α).symm.trans h2.symm)))

/-- `F.mapHomFunctor a b` factors through `Functor.Fiber.mapSquare` and the fiber equivalences. -/
theorem mapHomFunctor_eq_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    F.mapHomFunctor a b =
      LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
  rw [← Functor.assoc, F.looseHomToFiber_comp_mapSquare, Functor.assoc,
    LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id]

/-- `Functor.Fiber.mapSquare` factors through `F.mapHomFunctor a b` and the fiber equivalences. -/
theorem mapSquare_eq_comp_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      LooseArrow.fiberToLooseHom a b ⋙
        (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)) := by
  rw [← F.looseHomToFiber_comp_mapSquare, ← Functor.assoc,
    LooseArrow.fiberToLooseHom_comp_looseHomToFiber, Functor.id_comp]

/-- `Functor.Fiber.mapSquare` at `(a, b)` is faithful iff `F.mapHomFunctor a b` is faithful. -/
theorem faithful_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Faithful ↔
      (F.mapHomFunctor a b).Faithful := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [F.mapHomFunctor_eq_comp_mapSquare]; infer_instance
  · rw [F.mapSquare_eq_comp_mapHomFunctor]; infer_instance

/-- `Functor.Fiber.mapSquare` at `(a, b)` is full iff `F.mapHomFunctor a b` is full. -/
theorem full_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Full ↔
      (F.mapHomFunctor a b).Full := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [F.mapHomFunctor_eq_comp_mapSquare]; infer_instance
  · rw [F.mapSquare_eq_comp_mapHomFunctor]; infer_instance

/-- `Functor.Fiber.mapSquare` at `(a, b)` is essentially surjective iff `F.mapHomFunctor a b` is
essentially surjective. -/
theorem essSurj_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).EssSurj ↔
      (F.mapHomFunctor a b).EssSurj := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [F.mapHomFunctor_eq_comp_mapSquare]; infer_instance
  · rw [F.mapSquare_eq_comp_mapHomFunctor]; infer_instance

/-- `Functor.Fiber.mapSquare` at `(a, b)` is an equivalence iff `F.mapHomFunctor a b` is an
equivalence. -/
theorem isEquivalence_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have : (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_functor]; infer_instance
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse]; infer_instance
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [F.mapHomFunctor_eq_comp_mapSquare]; infer_instance
  · rw [F.mapSquare_eq_comp_mapHomFunctor]; infer_instance

/-- If `F.mapLooseArrow` is faithful, then every hom-category functor `F.mapHomFunctor a b` is
faithful. -/
theorem faithful_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.mapLooseArrow.Faithful]
    (a b : D) : (F.mapHomFunctor a b).Faithful :=
  (F.faithful_mapSquare_iff a b).mp
    (Functor.Fiber.faithful_mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- If `F.mapLooseArrow` is full and `F.toFunctor` is faithful, then every hom-category functor
`F.mapHomFunctor a b` is full. -/
theorem full_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.mapLooseArrow.Full]
    [F.toFunctor.Faithful] (a b : D) : (F.mapHomFunctor a b).Full := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    { map_injective := fun h => Prod.ext (F.toFunctor.map_injective (congrArg Prod.fst h))
        (F.toFunctor.map_injective (congrArg Prod.snd h)) }
  exact (F.full_mapSquare_iff a b).mp
    (Functor.Fiber.full_mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- When `srcTgt E` is an isofibration and `F.toFunctor` is essentially surjective, essential
surjectivity on all globular hom-categories implies essential surjectivity of `F.mapLooseArrow`. -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] [F.toFunctor.EssSurj]
    (h : ∀ a b : D, (F.mapHomFunctor a b).EssSurj) : F.mapLooseArrow.EssSurj := by
  have : (F.toFunctor.prod F.toFunctor).EssSurj :=
    { mem_essImage := fun p => ⟨(F.toFunctor.objPreimage p.1, F.toFunctor.objPreimage p.2),
        ⟨CategoryTheory.Iso.prod (F.toFunctor.objObjPreimageIso p.1)
          (F.toFunctor.objObjPreimageIso p.2)⟩⟩ }
  exact Functor.essSurj_of_mapSquare F.mapLooseArrow_comp_srcTgt fun p =>
    (F.essSurj_mapSquare_iff p.1 p.2).mpr (h p.1 p.2)

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [IsEquipment D] [IsEquipment E]

/-- A lax double functor between equipments whose tight functor and hom-category functors are
faithful induces a faithful functor on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem faithful_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    { map_injective := fun h => Prod.ext (F.toFunctor.map_injective (congrArg Prod.fst h))
        (F.toFunctor.map_injective (congrArg Prod.snd h)) }
  exact Functor.faithful_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ _ => by
      have := F.isStronglyCartesian_mapLooseArrow_map u φ
      infer_instance)
    fun p => (F.toPrelaxDoubleFunctor.faithful_mapSquare_iff p.1 p.2).mpr (h p.1 p.2)

/-- A lax double functor between equipments whose tight functor and hom-category functors are
full induces a full functor on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem full_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : (F.toFunctor.prod F.toFunctor).Full :=
    { map_surjective := fun f =>
        ⟨(F.toFunctor.preimage f.1, F.toFunctor.preimage f.2), Prod.ext (F.toFunctor.map_preimage _)
          (F.toFunctor.map_preimage _)⟩ }
  exact Functor.full_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ _ => by
      have := F.isStronglyCartesian_mapLooseArrow_map u φ
      infer_instance)
    fun p => (F.toPrelaxDoubleFunctor.full_mapSquare_iff p.1 p.2).mpr (h p.1 p.2)

/-- A lax double functor between equipments whose tight functor and hom-category functors are
equivalences induces an equivalence on `LooseArrow` (Shulman [Sh, Proposition 7.7]). -/
theorem isEquivalence_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
    F.faithful_mapLooseArrow fun a b => (h a b).faithful
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
    F.full_mapLooseArrow fun a b => (h a b).full
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.EssSurj :=
    F.toPrelaxDoubleFunctor.essSurj_mapLooseArrow fun a b => (h a b).essSurj
  {}

end LaxDoubleFunctor

namespace OplaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [IsEquipment D] [IsEquipment E]

/-- An oplax double functor between equipments whose tight functor and hom-category functors are
faithful induces a faithful functor on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem faithful_mapLooseArrow (F : OplaxDoubleFunctor D E) [F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : (F.toFunctor.prod F.toFunctor).op.Faithful :=
    { map_injective := fun hfg => Quiver.Hom.unop_inj <| Prod.ext
        (F.toFunctor.map_injective (congrArg (fun k => k.unop.1) hfg))
        (F.toFunctor.map_injective (congrArg (fun k => k.unop.2) hfg)) }
  let wop : F.toPrelaxDoubleFunctor.mapLooseArrow.op ⋙ (PseudoDoubleCategory.srcTgt E).op =
      (PseudoDoubleCategory.srcTgt D).op ⋙ (F.toFunctor.prod F.toFunctor).op :=
    congrArg Functor.op F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  have hfib : ∀ S : (D × D)ᵒᵖ, (Functor.Fiber.mapSquare wop S).Faithful := fun S => by
    have := (F.toPrelaxDoubleFunctor.faithful_mapSquare_iff S.unop.1 S.unop.2).mpr
      (h S.unop.1 S.unop.2)
    have : (Functor.Fiber.unopFunctor (PseudoDoubleCategory.srcTgt D) S.unop).IsEquivalence :=
      (Functor.Fiber.opEquivalence (PseudoDoubleCategory.srcTgt D) S.unop).isEquivalence_inverse
    have : (Functor.Fiber.opFunctor (PseudoDoubleCategory.srcTgt E)
        ((F.toFunctor.prod F.toFunctor).obj S.unop)).IsEquivalence :=
      (Functor.Fiber.opEquivalence (PseudoDoubleCategory.srcTgt E) _).isEquivalence_functor
    have heq : Functor.Fiber.mapSquare wop S =
        Functor.Fiber.unopFunctor (PseudoDoubleCategory.srcTgt D) S.unop ⋙
          ((Functor.Fiber.mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
              S.unop).op ⋙
            Functor.Fiber.opFunctor (PseudoDoubleCategory.srcTgt E)
              ((F.toFunctor.prod F.toFunctor).obj S.unop)) := rfl
    rw [heq]
    infer_instance
  have hop : F.toPrelaxDoubleFunctor.mapLooseArrow.op.Faithful :=
    Functor.faithful_of_mapSquare wop
      (fun u φ _ => by
        have := F.isStronglyCartesian_mapLooseArrow_op_map u φ
        infer_instance)
      hfib
  exact { map_injective := fun h =>
    Quiver.Hom.op_inj (hop.map_injective (congrArg Quiver.Hom.op h)) }

/-- An oplax double functor between equipments whose tight functor and hom-category functors are
full induces a full functor on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem full_mapLooseArrow (F : OplaxDoubleFunctor D E) [F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : (F.toFunctor.prod F.toFunctor).op.Full :=
    { map_surjective := fun f =>
        ⟨Quiver.Hom.op (F.toFunctor.preimage f.unop.1, F.toFunctor.preimage f.unop.2),
          Quiver.Hom.unop_inj
            (Prod.ext (F.toFunctor.map_preimage _) (F.toFunctor.map_preimage _))⟩ }
  let wop : F.toPrelaxDoubleFunctor.mapLooseArrow.op ⋙ (PseudoDoubleCategory.srcTgt E).op =
      (PseudoDoubleCategory.srcTgt D).op ⋙ (F.toFunctor.prod F.toFunctor).op :=
    congrArg Functor.op F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  have hfib : ∀ S : (D × D)ᵒᵖ, (Functor.Fiber.mapSquare wop S).Full := fun S => by
    have := (F.toPrelaxDoubleFunctor.full_mapSquare_iff S.unop.1 S.unop.2).mpr
      (h S.unop.1 S.unop.2)
    have : (Functor.Fiber.unopFunctor (PseudoDoubleCategory.srcTgt D) S.unop).IsEquivalence :=
      (Functor.Fiber.opEquivalence (PseudoDoubleCategory.srcTgt D) S.unop).isEquivalence_inverse
    have : (Functor.Fiber.opFunctor (PseudoDoubleCategory.srcTgt E)
        ((F.toFunctor.prod F.toFunctor).obj S.unop)).IsEquivalence :=
      (Functor.Fiber.opEquivalence (PseudoDoubleCategory.srcTgt E) _).isEquivalence_functor
    have heq : Functor.Fiber.mapSquare wop S =
        Functor.Fiber.unopFunctor (PseudoDoubleCategory.srcTgt D) S.unop ⋙
          ((Functor.Fiber.mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
              S.unop).op ⋙
            Functor.Fiber.opFunctor (PseudoDoubleCategory.srcTgt E)
              ((F.toFunctor.prod F.toFunctor).obj S.unop)) := rfl
    rw [heq]
    infer_instance
  have hop : F.toPrelaxDoubleFunctor.mapLooseArrow.op.Full :=
    Functor.full_of_mapSquare wop
      (fun u φ _ => by
        have := F.isStronglyCartesian_mapLooseArrow_op_map u φ
        infer_instance)
      hfib
  exact { map_surjective := fun f =>
    ⟨(Functor.preimage F.toPrelaxDoubleFunctor.mapLooseArrow.op f.op).unop,
      Quiver.Hom.op_inj (Functor.map_preimage F.toPrelaxDoubleFunctor.mapLooseArrow.op f.op)⟩ }

/-- An oplax double functor between equipments whose tight functor and hom-category functors are
equivalences induces an equivalence on `LooseArrow` (Shulman [Sh, Proposition 7.7]). -/
theorem isEquivalence_mapLooseArrow (F : OplaxDoubleFunctor D E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
    F.faithful_mapLooseArrow fun a b => (h a b).faithful
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
    F.full_mapLooseArrow fun a b => (h a b).full
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.EssSurj :=
    F.toPrelaxDoubleFunctor.essSurj_mapLooseArrow fun a b => (h a b).essSurj
  {}

end OplaxDoubleFunctor

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [IsEquipment D] [IsEquipment E]

/-- A pseudo double functor between equipments whose tight functor and hom-category functors are
faithful induces a faithful functor on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem faithful_mapLooseArrow (F : PseudoDoubleFunctor D E) [F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
  @LaxDoubleFunctor.faithful_mapLooseArrow _ _ _ _ _ _ _ _ F.toLax ‹_› h

/-- A pseudo double functor between equipments whose tight functor and hom-category functors are
full induces a full functor on `LooseArrow` (Shulman [Sh, Proposition 7.5]). -/
theorem full_mapLooseArrow (F : PseudoDoubleFunctor D E) [F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
  @LaxDoubleFunctor.full_mapLooseArrow _ _ _ _ _ _ _ _ F.toLax ‹_› h

/-- A pseudo double functor between equipments whose tight functor and hom-category functors are
equivalences induces an equivalence on `LooseArrow` (Shulman [Sh, Proposition 7.7]). -/
theorem isEquivalence_mapLooseArrow (F : PseudoDoubleFunctor D E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  @LaxDoubleFunctor.isEquivalence_mapLooseArrow _ _ _ _ _ _ _ _ F.toLax ‹_› h

end PseudoDoubleFunctor

/-! ### Shulman Corollary 7.9 in `DblCat` and `EquipCat` -/

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

private theorem CompatibleEquivalences.inverse_comp_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  refine CategoryTheory.Functor.ext (fun Y => ?_) fun {Y₁ Y₂} φ => ?_
  · exact Prod.ext (Functor.congr_obj C.inverse_src Y) (Functor.congr_obj C.inverse_tgt Y)
  · refine Prod.ext ?_ ?_
    · simp only [Functor.comp_map, CategoryTheory.Equivalence.prod_inverse, Functor.prod_map,
        CategoryTheory.prod_comp, CategoryTheory.eqToHom_fst]
      exact Functor.congr_hom C.inverse_src φ
    · simp only [Functor.comp_map, CategoryTheory.Equivalence.prod_inverse, Functor.prod_map,
        CategoryTheory.prod_comp, CategoryTheory.eqToHom_snd]
      exact Functor.congr_hom C.inverse_tgt φ

private theorem CompatibleEquivalences.unit_isHomLift_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) := by
  have hsrc : (C.looseArrow.inverse ⋙ PseudoDoubleCategory.src D).obj
      (C.looseArrow.functor.obj X) = C.tight.inverse.obj (C.tight.functor.obj X.src) := by
    rw [Functor.congr_obj C.inverse_src (C.looseArrow.functor.obj X), Functor.comp_obj]
    have hcomp : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
        PseudoDoubleCategory.src D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor, F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src]
    exact congrArg C.tight.inverse.obj (Functor.congr_obj hcomp X)
  have htgt : (C.looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D).obj
      (C.looseArrow.functor.obj X) = C.tight.inverse.obj (C.tight.functor.obj X.tgt) := by
    rw [Functor.congr_obj C.inverse_tgt (C.looseArrow.functor.obj X), Functor.comp_obj]
    have hcomp : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
        PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor, F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt]
    exact congrArg C.tight.inverse.obj (Functor.congr_obj hcomp X)
  refine IsHomLift.of_commsq _ _ _ rfl (Prod.ext hsrc htgt) ?_
  refine Prod.ext ?_ ?_
  · have hu := (conj_eqToHom_iff_heq' _ _ rfl hsrc).mpr (C.unitIso_hom_left X).symm
    simp only [eqToHom_refl, Category.id_comp] at hu
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_fst, eqToHom_refl,
      Category.id_comp, Equivalence.unit, CategoryTheory.Equivalence.prod_unitIso,
      NatIso.prod_hom, NatTrans.prod_app_fst]
    exact hu.symm
  · have hu := (conj_eqToHom_iff_heq' _ _ rfl htgt).mpr (C.unitIso_hom_right X).symm
    simp only [eqToHom_refl, Category.id_comp] at hu
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_snd, eqToHom_refl,
      Category.id_comp, Equivalence.unit, CategoryTheory.Equivalence.prod_unitIso,
      NatIso.prod_hom, NatTrans.prod_app_snd]
    exact hu.symm

private theorem CompatibleEquivalences.counit_isHomLift_srcTgt {F : D ⟶ E}
    (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) := by
  have hsrc : (PseudoDoubleCategory.src E).obj
      (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)) =
      C.tight.functor.obj (C.tight.inverse.obj Y.src) := by
    have hcomp : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
        PseudoDoubleCategory.src D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor, F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src]
    exact (Functor.congr_obj hcomp _).trans
      (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_src Y))
  have htgt : (PseudoDoubleCategory.tgt E).obj
      (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)) =
      C.tight.functor.obj (C.tight.inverse.obj Y.tgt) := by
    have hcomp : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
        PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
      rw [C.looseArrow_functor, C.tight_functor, F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt]
    exact (Functor.congr_obj hcomp _).trans
      (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_tgt Y))
  refine IsHomLift.of_commsq _ _ _ (Prod.ext hsrc htgt) rfl ?_
  refine Prod.ext ?_ ?_
  · have hc := (conj_eqToHom_iff_heq' _ _ hsrc rfl).mpr (C.counitIso_hom_left Y)
    simp only [eqToHom_refl, Category.comp_id] at hc
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_fst, eqToHom_refl,
      Category.comp_id, Equivalence.counit, CategoryTheory.Equivalence.prod_counitIso,
      NatIso.prod_hom, NatTrans.prod_app_fst]
    exact hc
  · have hc := (conj_eqToHom_iff_heq' _ _ htgt rfl).mpr (C.counitIso_hom_right Y)
    simp only [eqToHom_refl, Category.comp_id] at hc
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_snd, eqToHom_refl,
      Category.comp_id, Equivalence.counit, CategoryTheory.Equivalence.prod_counitIso,
      NatIso.prod_hom, NatTrans.prod_app_snd]
    exact hc

/-- View unpacked `DblCat.CompatibleEquivalences` as a `Functor.CompatibleEquivalence` over
`srcTgt`. -/
def CompatibleEquivalences.toFiberedCompatibleEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    dsimp only [CategoryTheory.Equivalence.prod_functor]
    rw [C.looseArrow_functor, C.tight_functor,
      F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt]
  inverse_comp := C.inverse_comp_srcTgt
  unit_isHomLift := C.unit_isHomLift_srcTgt
  counit_isHomLift := C.counit_isHomLift_srcTgt

@[simp]
theorem CompatibleEquivalences.toFiberedCompatibleEquivalence_equiv {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.toFiberedCompatibleEquivalence.equiv = C.looseArrow := (rfl)

/-- Package a `Functor.CompatibleEquivalence` over `srcTgt` into `DblCat.CompatibleEquivalences`. -/
def CompatibleEquivalences.ofFiberedCompatibleEquivalence {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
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
    have := e.unit_isHomLift X
    have hfac := IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
      ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (e.equiv.unit.app X)
    have hfst := congrArg Prod.fst hfac
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_fst, Equivalence.unit,
      CategoryTheory.Equivalence.prod_unitIso, NatIso.prod_hom, NatTrans.prod_app_fst] at hfst
    exact (conj_eqToHom_iff_heq' _ _ _ _).mp hfst
  unitIso_hom_right X := by
    have := e.unit_isHomLift X
    have hfac := IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
      ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X)) (e.equiv.unit.app X)
    have hsnd := congrArg Prod.snd hfac
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_snd, Equivalence.unit,
      CategoryTheory.Equivalence.prod_unitIso, NatIso.prod_hom, NatTrans.prod_app_snd] at hsnd
    exact (conj_eqToHom_iff_heq' _ _ _ _).mp hsnd

@[simp]
theorem CompatibleEquivalences.ofFiberedCompatibleEquivalence_tight {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFiberedCompatibleEquivalence e₀ ht e hl).tight = e₀ := (rfl)

@[simp]
theorem CompatibleEquivalences.ofFiberedCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (CompatibleEquivalences.ofFiberedCompatibleEquivalence e₀ ht e hl).looseArrow = e.equiv :=
  (rfl)

/-- When `srcTgt D` is an isofibration (in particular, when `D` is an equipment), an equivalence
`e : Bicategory.Equivalence D E` in `DblCat` induces equivalences on all globular hom-categories. -/
theorem isEquivalence_mapHomFunctor_of_equivalence (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let C := e.toCompatibleEquivalences
  have heqv := C.toFiberedCompatibleEquivalence.isEquivalence_mapSquare (a, b)
  have hsq : ∀ {F₁ F₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E},
      F₁ = F₂ → f₁ = f₂ →
      ∀ (w₁ : F₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
        (w₂ : F₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
      (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
      (Functor.Fiber.mapSquare w₂ (a, b)).IsEquivalence := by
    intro _ _ _ _ rfl rfl _ _
    exact id
  have h1 : C.toFiberedCompatibleEquivalence.equiv.functor =
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow := C.looseArrow_functor
  have h2 : (C.tight.prod C.tight).functor =
      e.hom.toFunctor.prod e.hom.toFunctor := by
    dsimp only [CategoryTheory.Equivalence.prod_functor]
    rw [C.tight_functor]
  have heqv' := hsq h1 h2 C.toFiberedCompatibleEquivalence.functor_comp
    e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt heqv
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mp heqv'

/-- Build `CompatibleEquivalences F` between equipments from `F.toFunctor.IsEquivalence` and
equivalences on all globular hom-categories. -/
noncomputable def compatibleEquivalencesOfTightAndLooseHom [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  let e₀ := F.toFunctor.asEquivalence
  let e := Functor.CompatibleEquivalence.ofMapSquare
    (e₀ := e₀.prod e₀) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ _ => by
      have hcart : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
          ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
        F.isStronglyCartesian_mapLooseArrow_map u φ
      have heq : (e₀.prod e₀).functor = F.toFunctor.prod F.toFunctor := by
        dsimp only [CategoryTheory.Equivalence.prod_functor]
        rw [Functor.asEquivalence_functor]
      rw [heq]
      infer_instance)
    (fun p => (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff p.1 p.2).mpr (h p.1 p.2))
  CompatibleEquivalences.ofFiberedCompatibleEquivalence e₀ rfl e
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)

@[simp]
theorem compatibleEquivalencesOfTightAndLooseHom_tight [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (compatibleEquivalencesOfTightAndLooseHom F h).tight = F.toFunctor.asEquivalence := by
  dsimp only [compatibleEquivalencesOfTightAndLooseHom]
  exact CompatibleEquivalences.ofFiberedCompatibleEquivalence_tight _ _ _ _

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `DblCat` iff `F.toFunctor` is an equivalence of tight categories and each
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence of globular hom-categories
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_looseHom
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor,
      fun a b => isEquivalence_mapHomFunctor_of_equivalence e a b⟩
  · rintro ⟨_, h⟩
    exact (exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences F).mpr
      ⟨compatibleEquivalencesOfTightAndLooseHom F h⟩

end DblCat

namespace EquipCat

/-- Equivalences in `EquipCat` are the same as equivalences between the underlying pseudo double
categories in `DblCat`. -/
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
`EquipCat` iff `F.toFunctor` is an equivalence of tight categories and each
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence of globular hom-categories
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_looseHom
    {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [← DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_looseHom
    (D := D.toDblCat) (E := E.toDblCat) F]
  exact ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
    fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩

end EquipCat

end TauCeti
