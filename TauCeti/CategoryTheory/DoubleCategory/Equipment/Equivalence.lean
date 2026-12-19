/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence

/-!
# Equivalences of equipments

This module develops two results of Shulman [Sh, §7] on equivalences involving equipments:

* **Transport of companions and conjoints**: if `F : D ⥤ E` is a functor,
  `G : LaxDoubleFunctor E D` is normal, and `η : 𝟭 D ≅ F ⋙ G.toFunctor`, then
  `HasCompanions.of_natIso` transfers `HasCompanions E` to `D` provided the components of `η`
  and `η⁻¹` have companions. Dually, `HasConjoints.of_natIso` transfers `HasConjoints E`
  provided those components have conjoints.
* **Transport of the equipment property**: `IsEquipment.of_natIso` transfers `IsEquipment E`
  along such a natural isomorphism when every tight isomorphism of `D` has a companion.
  `IsEquipment.of_equivalence` applies this to an equivalence in `DblCat`.
* **Characterization of equivalences between equipments**: a pseudo double functor `F : D ⟶ E`
  between equipments belongs to an equivalence in `DblCat` (equivalently in `EquipCat`) if and only
  if its underlying tight functor `F.toFunctor` is an equivalence of categories and each induced
  functor `F.toPrelaxDoubleFunctor.mapHomFunctor a b` on globular hom-categories is an equivalence
  ([Sh, Corollary 7.9], together with the intermediate comparisons of [Sh, Propositions 7.5 and
  7.7]).

The hypothesis on tight isomorphisms cannot be dropped: an equivalence need not provide loose
arrows between distinct isomorphic objects. `TauCeti.CodiscreteTightDouble Bool` is equivalent
in `DblCat` to the terminal double category, which is an equipment, but its tight isomorphism
between the two distinct objects has no companion.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)), §7,
  Propositions 7.5 and 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section NatIso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Let `G : E → D` be a normal lax double functor and `η : 𝟭 D ≅ F ⋙ G` a natural isomorphism
of tight functors. If every tight arrow of `E` has a companion and the components of `η` and of
its inverse have companions, then every tight arrow of `D` has a companion. -/
theorem HasCompanions.of_natIso [HasCompanions E] (G : LaxDoubleFunctor E D) [G.IsNormal]
    {F : D ⥤ E} (η : 𝟭 D ≅ F ⋙ G.toFunctor) (hhom : ∀ a, Nonempty (Companion (η.hom.app a)))
    (hinv : ∀ a, Nonempty (Companion (η.inv.app a))) : HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨Ca⟩ := hhom a
    obtain ⟨Cb⟩ := hinv b
    obtain ⟨CF⟩ := HasCompanions.nonempty_companion (F.map f)
    -- `NatIso.naturality_2 η f` is `η_a ≫ G (F f) ≫ η_b⁻¹ = f`, up to the `rfl` lemmas
    -- `Functor.comp_map` and `Functor.id_map`.
    exact ⟨(Ca.comp ((G.mapCompanion CF).comp Cb)).cast (NatIso.naturality_2 η f)⟩

/-- Let `G : E → D` be a normal lax double functor and `η : 𝟭 D ≅ F ⋙ G` a natural isomorphism
of tight functors. If every tight arrow of `E` has a conjoint and the components of `η` and of
its inverse have conjoints, then every tight arrow of `D` has a conjoint. -/
theorem HasConjoints.of_natIso [HasConjoints E] (G : LaxDoubleFunctor E D) [G.IsNormal]
    {F : D ⥤ E} (η : 𝟭 D ≅ F ⋙ G.toFunctor) (hhom : ∀ a, Nonempty (Conjoint (η.hom.app a)))
    (hinv : ∀ a, Nonempty (Conjoint (η.inv.app a))) : HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨Ca⟩ := hhom a
    obtain ⟨Cb⟩ := hinv b
    obtain ⟨CF⟩ := HasConjoints.nonempty_conjoint (F.map f)
    -- `NatIso.naturality_2 η f` is `η_a ≫ G (F f) ≫ η_b⁻¹ = f`, up to the `rfl` lemmas
    -- `Functor.comp_map` and `Functor.id_map`.
    exact ⟨(Ca.comp ((G.mapConjoint CF).comp Cb)).cast (NatIso.naturality_2 η f)⟩

end NatIso

/-- If `𝟭 D ≅ F ⋙ G.toFunctor` for a normal lax double functor `G : LaxDoubleFunctor E D` from an
equipment `E`, and every tight isomorphism of `D` has a companion, then `D` is an equipment. -/
theorem IsEquipment.of_natIso
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    [IsEquipment E] (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal]
    (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D := by
  have : HasCompanions D := HasCompanions.of_natIso G η (fun a ↦ hiso (η.app a))
    (fun a ↦ hiso (η.app a).symm)
  have : HasConjoints D :=
    HasConjoints.of_natIso G η
      (fun a ↦ (nonempty_companion_iso_iff_nonempty_conjoint_iso.mp hiso) (η.app a))
      (fun a ↦ (nonempty_companion_iso_iff_nonempty_conjoint_iso.mp hiso) (η.app a).symm)
  exact IsEquipment.of_hasCompanions_hasConjoints

section Equivalence

variable {D E : DblCat.{u, v, w, x}}

/-- A pseudo double category `D` equivalent in `DblCat` to an equipment is an equipment, provided
every tight isomorphism of `D` has a companion. -/
theorem IsEquipment.of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E]
    (h : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  IsEquipment.of_natIso e.toTight.functor e.inv.toLax e.toTight.unitIso h

/-- A pseudo double category equivalent in `DblCat` to an equipment is an equipment iff each of
its tight isomorphisms has a companion. -/
theorem isEquipment_iff_of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E] :
    IsEquipment D ↔ ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom) :=
  ⟨fun _ _ _ i => HasCompanions.nonempty_companion i.hom, IsEquipment.of_equivalence e⟩

end Equivalence

/-! ### Action on globular hom-categories and loose-arrow categories -/

namespace PrelaxDoubleFunctor

section HomAndLooseArrow

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- If `F.toFunctor` is fully faithful, `F.mapLooseArrow` is essentially surjective, and every
tight isomorphism in `D` has a companion, then `F.mapHomFunctor a b` is essentially surjective. -/
theorem essSurj_mapHomFunctor (F : PrelaxDoubleFunctor D E)
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom))
    [F.toFunctor.Full] [F.toFunctor.Faithful] [F.mapLooseArrow.EssSurj] (a b : D) :
    (F.mapHomFunctor a b).EssSurj where
  mem_essImage n := by
    let X : LooseArrow D := F.mapLooseArrow.objPreimage ⟨F.obj a, F.obj b, n⟩
    let θIso : F.mapLooseArrow.obj X ≅ ⟨F.obj a, F.obj b, n⟩ :=
      F.mapLooseArrow.objObjPreimageIso ⟨F.obj a, F.obj b, n⟩
    let e₁ : F.obj X.src ≅ F.obj a := (PseudoDoubleCategory.src E).mapIso θIso
    let e₂ : F.obj X.tgt ≅ F.obj b := (PseudoDoubleCategory.tgt E).mapIso θIso
    let i₁ : X.src ≅ a := F.toFunctor.preimageIso e₁
    let i₂ : X.tgt ≅ b := F.toFunctor.preimageIso e₂
    obtain ⟨C₁⟩ := hiso i₁.symm
    obtain ⟨C₂⟩ := hiso i₂
    let R : Restriction i₁.inv X.loose i₂.inv :=
      Restriction.ofCompanionConjoint C₁ X.loose (C₂.toConjointInv i₂)
    have hf₁ : F.toFunctor.mapIso i₁.symm ≪≫ e₁ = Iso.refl (F.obj a) := by
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.refl_hom, i₁,
        Functor.preimageIso_inv, Functor.map_preimage, Iso.inv_hom_id]
    have hf₂ : F.toFunctor.mapIso i₂.symm ≪≫ e₂ = Iso.refl (F.obj b) := by
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.refl_hom, i₂,
        Functor.preimageIso_inv, Functor.map_preimage, Iso.inv_hom_id]
    let γ : GlobularIso (F.mapLoose R.loose) n :=
      (F.mapCellIso (R.toCellIso (e₁ := i₁.symm) (e₂ := i₂.symm))).trans
        (LooseArrow.isoToCellIso θIso) hf₁ hf₂
    exact ⟨R.loose, ⟨γ.toIso⟩⟩

/-- If `F.toFunctor` is fully faithful, `F.mapLooseArrow` is an equivalence, and every tight
isomorphism in `D` has a companion, then every `F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapHomFunctor (F : PrelaxDoubleFunctor D E)
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom))
    [F.toFunctor.Full] [F.toFunctor.Faithful] [F.mapLooseArrow.IsEquivalence] (a b : D) :
    (F.mapHomFunctor a b).IsEquivalence :=
  { faithful := F.faithful_mapHomFunctor a b
    full := F.full_mapHomFunctor a b
    essSurj := F.essSurj_mapHomFunctor hiso a b }

private noncomputable def loosePreimageCellIso (F : PrelaxDoubleFunctor D E)
    {a b : D} (Y : LooseArrow E) (e₁ : F.obj a ≅ Y.src) (e₂ : F.obj b ≅ Y.tgt)
    (C₁ : Companion e₁.hom) (C₂ : Conjoint e₂.hom) [(F.mapHomFunctor a b).EssSurj] :
    Σ m : LooseHom a b, CellIso (F.mapLoose m) Y.loose e₁ e₂ :=
  let R := Restriction.ofCompanionConjoint C₁ Y.loose C₂
  let m := (F.mapHomFunctor a b).objPreimage R.loose
  let γ := ((F.mapHomFunctor a b).objObjPreimageIso R.loose).toGlobularIso
  ⟨m, γ.trans (R.toCellIso (e₁ := e₁) (e₂ := e₂)) (Iso.refl_trans e₁) (Iso.refl_trans e₂)⟩

/-- If `F.toFunctor` and every `F.mapHomFunctor a b` are essentially surjective, and every tight
isomorphism in `E` has a companion, then `F.mapLooseArrow` is essentially surjective. -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    (hiso : ∀ {a b : E} (i : a ≅ b), Nonempty (Companion i.hom))
    [F.toFunctor.EssSurj] [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    F.mapLooseArrow.EssSurj where
  mem_essImage Y := by
    let a : D := F.toFunctor.objPreimage Y.src
    let b : D := F.toFunctor.objPreimage Y.tgt
    let e₁ : F.obj a ≅ Y.src := F.toFunctor.objObjPreimageIso Y.src
    let e₂ : F.obj b ≅ Y.tgt := F.toFunctor.objObjPreimageIso Y.tgt
    obtain ⟨C₁⟩ := hiso e₁
    obtain ⟨C₂⟩ := hiso e₂.symm
    obtain ⟨m, δ⟩ := loosePreimageCellIso F Y e₁ e₂ C₁ (C₂.toConjointInv e₂.symm)
    exact ⟨⟨a, b, m⟩, ⟨δ.toLooseArrowIso⟩⟩

/-! ### Frame-compatible equivalence on loose-arrow categories -/

private noncomputable def looseArrowCounitIsoApp [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [∀ a b : D, (F.mapHomFunctor a b).EssSurj]
    (Y : LooseArrow E) :
    Σ X : LooseArrow D, F.mapLooseArrow.obj X ≅ Y :=
  let e₀ := F.toFunctor.asEquivalence
  let e₁ : F.obj (e₀.inverse.obj Y.src) ≅ Y.src := e₀.counitIso.app Y.src
  let e₂ : F.obj (e₀.inverse.obj Y.tgt) ≅ Y.tgt := e₀.counitIso.app Y.tgt
  let preimage := loosePreimageCellIso F Y e₁ e₂
    (Companion.choose e₁.hom) (Conjoint.choose e₂.hom)
  ⟨⟨e₀.inverse.obj Y.src, e₀.inverse.obj Y.tgt, preimage.1⟩, preimage.2.toLooseArrowIso⟩

private theorem looseArrowCounitIsoApp_snd_hom_left [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [∀ a b : D, (F.mapHomFunctor a b).EssSurj]
    (Y : LooseArrow E) :
    (looseArrowCounitIsoApp F Y).2.hom.left =
      F.toFunctor.asEquivalence.counitIso.hom.app Y.src :=
  CellIso.toLooseArrowIso_hom_left _

private theorem looseArrowCounitIsoApp_snd_hom_right [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [∀ a b : D, (F.mapHomFunctor a b).EssSurj]
    (Y : LooseArrow E) :
    (looseArrowCounitIsoApp F Y).2.hom.right =
      F.toFunctor.asEquivalence.counitIso.hom.app Y.tgt :=
  CellIso.toLooseArrowIso_hom_right _

private theorem looseArrowCounitIsoApp_snd_inv_left [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [∀ a b : D, (F.mapHomFunctor a b).EssSurj]
    (Y : LooseArrow E) :
    (looseArrowCounitIsoApp F Y).2.inv.left =
      F.toFunctor.asEquivalence.counitIso.inv.app Y.src :=
  CellIso.toLooseArrowIso_inv_left _

private theorem looseArrowCounitIsoApp_snd_inv_right [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [∀ a b : D, (F.mapHomFunctor a b).EssSurj]
    (Y : LooseArrow E) :
    (looseArrowCounitIsoApp F Y).2.inv.right =
      F.toFunctor.asEquivalence.counitIso.inv.app Y.tgt :=
  CellIso.toLooseArrowIso_inv_right _

private noncomputable def looseArrowInverse [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    LooseArrow E ⥤ LooseArrow D where
  obj Y := (looseArrowCounitIsoApp F Y).1
  map {Y Z} ψ :=
    F.mapLooseArrow.preimage
      ((looseArrowCounitIsoApp F Y).2.hom ≫ ψ ≫ (looseArrowCounitIsoApp F Z).2.inv)
  map_id Y := by
    apply F.mapLooseArrow.map_injective
    rw [Functor.map_preimage, Category.id_comp, Iso.hom_inv_id]
    exact (CategoryTheory.Functor.map_id F.mapLooseArrow _).symm
  map_comp ψ χ := by
    apply F.mapLooseArrow.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem looseArrowInverse_map_left [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] {Y Z : LooseArrow E} (ψ : Y ⟶ Z) :
    ((looseArrowInverse F).map ψ).left = F.toFunctor.asEquivalence.inverse.map ψ.left := by
  apply F.toFunctor.map_injective
  have hmap := congrArg LooseArrow.Hom.left (F.mapLooseArrow.map_preimage
    ((looseArrowCounitIsoApp F Y).2.hom ≫ ψ ≫ (looseArrowCounitIsoApp F Z).2.inv))
  simp only [mapLooseArrow_map, LooseArrow.comp_left,
    looseArrowCounitIsoApp_snd_hom_left, looseArrowCounitIsoApp_snd_inv_left] at hmap
  exact hmap.trans (Functor.fun_inv_map F.toFunctor Y.src Z.src ψ.left).symm

private theorem looseArrowInverse_map_right [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] {Y Z : LooseArrow E} (ψ : Y ⟶ Z) :
    ((looseArrowInverse F).map ψ).right = F.toFunctor.asEquivalence.inverse.map ψ.right := by
  apply F.toFunctor.map_injective
  have hmap := congrArg LooseArrow.Hom.right (F.mapLooseArrow.map_preimage
    ((looseArrowCounitIsoApp F Y).2.hom ≫ ψ ≫ (looseArrowCounitIsoApp F Z).2.inv))
  simp only [mapLooseArrow_map, LooseArrow.comp_right,
    looseArrowCounitIsoApp_snd_hom_right, looseArrowCounitIsoApp_snd_inv_right] at hmap
  exact hmap.trans (Functor.fun_inv_map F.toFunctor Y.tgt Z.tgt ψ.right).symm

/-- Construct an equivalence `LooseArrow D ≌ LooseArrow E` whose forward functor is
`F.mapLooseArrow` and whose inverse functor and counit are strictly compatible with `src`, `tgt`,
and `F.toFunctor.asEquivalence`. -/
noncomputable def looseArrowEquivalence [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    LooseArrow D ≌ LooseArrow E where
  functor := F.mapLooseArrow
  inverse := looseArrowInverse F
  unitIso := NatIso.ofComponents
    (fun X =>
      (F.mapLooseArrow.preimageIso (looseArrowCounitIsoApp F (F.mapLooseArrow.obj X)).2).symm)
    (fun φ => by
      apply F.mapLooseArrow.map_injective
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        Iso.symm_hom, Functor.preimageIso_inv, looseArrowInverse]
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage]
      simp only [Functor.preimageIso_inv, Functor.map_preimage, Iso.inv_hom_id_assoc])
  counitIso := NatIso.ofComponents
    (fun Y => (looseArrowCounitIsoApp F Y).2)
    (fun ψ => by
      dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
        looseArrowInverse]
      rw [Functor.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  functor_unitIso_comp X :=
    (congrArg (· ≫ (looseArrowCounitIsoApp F (F.mapLooseArrow.obj X)).2.hom)
      (F.mapLooseArrow.map_preimage
        (looseArrowCounitIsoApp F (F.mapLooseArrow.obj X)).2.inv)).trans
      (Iso.inv_hom_id _)

@[simp]
theorem looseArrowEquivalence_functor [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    F.looseArrowEquivalence.functor = F.mapLooseArrow := (rfl)

/-- The inverse of `F.looseArrowEquivalence` commutes strictly with `src`. -/
theorem looseArrowEquivalence_inverse_comp_src [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    F.looseArrowEquivalence.inverse ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ F.toFunctor.asEquivalence.inverse :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ =>
    heq_of_eq (looseArrowInverse_map_left F ψ)

/-- The inverse of `F.looseArrowEquivalence` commutes strictly with `tgt`. -/
theorem looseArrowEquivalence_inverse_comp_tgt [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    F.looseArrowEquivalence.inverse ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ F.toFunctor.asEquivalence.inverse :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ =>
    heq_of_eq (looseArrowInverse_map_right F ψ)

/-- The left frame of the counit of `F.looseArrowEquivalence` agrees heterogeneously with the
tight counit. -/
theorem looseArrowEquivalence_counitIso_hom_app_left [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full] [F.mapLooseArrow.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] (Y : LooseArrow E) :
    (F.looseArrowEquivalence.counitIso.hom.app Y).left ≍
      F.toFunctor.asEquivalence.counitIso.hom.app Y.src :=
  heq_of_eq (looseArrowCounitIsoApp_snd_hom_left F Y)

/-- The right frame of the counit of `F.looseArrowEquivalence` agrees heterogeneously with the
tight counit. -/
theorem looseArrowEquivalence_counitIso_hom_app_right [IsEquipment E]
    (F : PrelaxDoubleFunctor D E) [F.toFunctor.IsEquivalence] [F.mapLooseArrow.Full]
    [F.mapLooseArrow.Faithful] [∀ a b : D, (F.mapHomFunctor a b).EssSurj] (Y : LooseArrow E) :
    (F.looseArrowEquivalence.counitIso.hom.app Y).right ≍
      F.toFunctor.asEquivalence.counitIso.hom.app Y.tgt :=
  heq_of_eq (looseArrowCounitIsoApp_snd_hom_right F Y)

end HomAndLooseArrow

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

section Equipments

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [IsEquipment D] [IsEquipment E]

omit [IsEquipment E] in
/-- Express the action of a lax double functor on any cell `α` via its action on the globular lift
of `α` through the chosen restriction of its codomain. -/
theorem mapCell_eq_vcomp_mapGlobular_lift (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    let R := Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)
    F.mapCell α =
      vcomp (F.mapGlobular (R.lift α (Category.id_comp f) (Category.id_comp g)))
        (F.mapCell R.cell) (Category.id_comp _) (Category.id_comp _) := by
  intro R
  rw [PrelaxDoubleFunctor.mapGlobular_vcomp, R.lift_vcomp]

/-- A lax double functor between equipments that is faithful on `LooseHom a b` is injective on
every cell type with domain `m : Loose a b` and fixed tight frames. -/
theorem mapCell_injective (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [(F.mapHomFunctor a b).Faithful] :
    Function.Injective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro α β h
  let R := Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)
  have hEq := (F.mapCell_eq_vcomp_mapGlobular_lift α).symm.trans
    (h.trans (F.mapCell_eq_vcomp_mapGlobular_lift β))
  have hglob := (F.mapHomFunctor a b).map_injective
    (IsCartesianCell.vcomp_ext (F.mapCell R.cell) (Category.id_comp _) (Category.id_comp _) hEq)
  have h1 := congrArg (fun ξ => vcomp ξ R.cell (Category.id_comp f) (Category.id_comp g)) hglob
  exact (R.lift_vcomp α (Category.id_comp f) (Category.id_comp g)).symm.trans
    (h1.trans (R.lift_vcomp β (Category.id_comp f) (Category.id_comp g)))

/-- A lax double functor between equipments that is full on `LooseHom a b` is surjective on every
cell type with domain `m : Loose a b` and fixed tight frames. -/
theorem mapCell_surjective (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [(F.mapHomFunctor a b).Full] :
    Function.Surjective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro β
  let R := Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)
  let θ : Globular (F.mapLoose m) (F.mapLoose R.loose) :=
    (F.mapRestriction R).lift β (Category.id_comp _) (Category.id_comp _)
  obtain ⟨γ, hγ⟩ := (F.mapHomFunctor a b).map_surjective θ
  refine ⟨vcomp γ R.cell (Category.id_comp f) (Category.id_comp g), ?_⟩
  rw [← PrelaxDoubleFunctor.mapGlobular_vcomp, ← mapRestriction_cell F R]
  exact (congrArg (fun ξ => vcomp ξ (F.mapRestriction R).cell
      (Category.id_comp _) (Category.id_comp _)) hγ).trans
    ((F.mapRestriction R).lift_vcomp β (Category.id_comp _) (Category.id_comp _))

/-- A lax double functor between equipments that is faithful on tight arrows and on each globular
hom-category is faithful on loose-arrow categories. -/
theorem faithful_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.Faithful]
    [∀ a b : D, (F.mapHomFunctor a b).Faithful] : F.mapLooseArrow.Faithful where
  map_injective {X Y} φ ψ h := by
    have hl : φ.left = ψ.left := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left h)
    have hr : φ.right = ψ.right := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right h)
    refine LooseArrow.Hom.ext hl hr ?_
    refine F.mapCell_injective ?_
    rw [PrelaxDoubleFunctor.mapCell_cast]
    exact LooseArrow.cell_cast_eq_of_eq h

/-- A lax double functor between equipments that is full on tight arrows and on each globular
hom-category is full on loose-arrow categories. -/
theorem full_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.Full]
    [∀ a b : D, (F.mapHomFunctor a b).Full] : F.mapLooseArrow.Full where
  map_surjective {X Y} ψ := by
    obtain ⟨f, hf⟩ := F.toFunctor.map_surjective ψ.left
    obtain ⟨g, hg⟩ := F.toFunctor.map_surjective ψ.right
    obtain ⟨α, hα⟩ := F.mapCell_surjective (ψ.cell.cast hf.symm hg.symm)
    refine ⟨⟨f, g, α⟩, LooseArrow.Hom.ext' hf hg ?_⟩
    refine (Cell.cast_eq_iff_heq (F.mapCell α) ψ.cell hf hg).mp ?_
    exact (congrArg (fun γ => Cell.cast γ hf hg) hα).trans
      ((Cell.cast_cast ψ.cell hf.symm hg.symm hf hg).trans (Cell.cast_rfl ψ.cell))

/-- A lax double functor between equipments is an equivalence on loose-arrow categories when it is
an equivalence on tight categories and on each globular hom-category. -/
theorem isEquivalence_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.mapHomFunctor a b).IsEquivalence] : F.mapLooseArrow.IsEquivalence :=
  { faithful := F.faithful_mapLooseArrow
    full := F.full_mapLooseArrow
    essSurj := F.toPrelaxDoubleFunctor.essSurj_mapLooseArrow (fun i => ⟨Companion.choose i.hom⟩) }

end Equipments

end LaxDoubleFunctor

/-! ### Shulman's characterization of equivalences between equipments -/

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

/-- Build `CompatibleEquivalences F` for a pseudo double functor between equipments from
equivalences on the tight category and on every globular hom-category. -/
noncomputable def compatibleEquivalencesOfEquipments [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
    [hT : F.toFunctor.IsEquivalence]
    [hH : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    CompatibleEquivalences F :=
  -- The lax and pseudo functors have definitionally identical underlying prelax functors,
  -- as recorded by `PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor`.
  have : F.toLax.toFunctor.IsEquivalence := hT
  have : ∀ a b : D, (F.toLax.mapHomFunctor a b).IsEquivalence := hH
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.toLax.full_mapLooseArrow
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.toLax.faithful_mapLooseArrow
  CompatibleEquivalences.ofCounit
    F.toFunctor.asEquivalence
    F.toPrelaxDoubleFunctor.looseArrowEquivalence
    rfl
    F.toPrelaxDoubleFunctor.looseArrowEquivalence_functor
    F.toPrelaxDoubleFunctor.looseArrowEquivalence_inverse_comp_src
    F.toPrelaxDoubleFunctor.looseArrowEquivalence_inverse_comp_tgt
    F.toPrelaxDoubleFunctor.looseArrowEquivalence_counitIso_hom_app_left
    F.toPrelaxDoubleFunctor.looseArrowEquivalence_counitIso_hom_app_right

@[simp]
theorem compatibleEquivalencesOfEquipments_tight [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
    [hT : F.toFunctor.IsEquivalence]
    [hH : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    (compatibleEquivalencesOfEquipments F).tight = F.toFunctor.asEquivalence := by
  dsimp only [compatibleEquivalencesOfEquipments]
  exact CompatibleEquivalences.ofCounit_tight _ _ _ _ _ _ _ _

@[simp]
theorem compatibleEquivalencesOfEquipments_looseArrow [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) [hT : F.toFunctor.IsEquivalence]
    [hH : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    have : F.toLax.toFunctor.IsEquivalence := hT
    have : ∀ a b : D, (F.toLax.mapHomFunctor a b).IsEquivalence := hH
    let : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.toLax.full_mapLooseArrow
    let : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.toLax.faithful_mapLooseArrow
    (compatibleEquivalencesOfEquipments F).looseArrow =
      F.toPrelaxDoubleFunctor.looseArrowEquivalence := by
  dsimp only [compatibleEquivalencesOfEquipments]
  exact CompatibleEquivalences.ofCounit_looseArrow _ _ _ _ _ _ _ _

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
if and only if its tight functor and all of its globular hom-category functors are equivalences
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    have : e.hom.toFunctor.IsEquivalence := e.toTight.isEquivalence_functor
    have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
      e.toLooseArrow.isEquivalence_functor
    exact ⟨inferInstance, fun a b =>
      e.hom.toPrelaxDoubleFunctor.isEquivalence_mapHomFunctor
        (fun i => ⟨Companion.choose i.hom⟩) a b⟩
  · rintro ⟨hT, hH⟩
    have := hT
    have := hH
    exact ⟨(compatibleEquivalencesOfEquipments F).toEquivalence,
      (compatibleEquivalencesOfEquipments F).toEquivalence_hom⟩

end DblCat

namespace EquipCat

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is part of an equivalence in `EquipCat` if
and only if its tight functor and all of its globular hom-category functors are equivalences
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
    {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  refine Iff.trans ?_
    (DblCat.exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
      (D := D.toDblCat) (E := E.toDblCat) F)
  exact ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e,
      by simpa only [equivalenceEquivDblCat_hom] using he⟩,
    fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e,
      by simpa only [equivalenceEquivDblCat_symm_hom] using he⟩⟩

end EquipCat

end TauCeti
