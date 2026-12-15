/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence

/-!
# Equivalences of equipments and invariance of the equipment property

This module proves two main results from Shulman's theory of double equivalences between
equipments:

* **Invariance of equipments under equivalence** (`TauCeti.isEquipment_of_equivalence`): if `D` is
  equivalent to an equipment `E` in `DblCat` and every tight isomorphism in `D` has a companion,
  then `D` is an equipment.
* **Characterization of equivalences between equipments**
  (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom`): a pseudo double
  functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat` (equivalently, in
  `EquipCat`) iff its underlying tight functor `F.toFunctor` is an equivalence of categories and
  every globular hom-functor `F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence of
  categories.

Supporting results extract hom-category equivalences from loose-arrow equivalences
(`PrelaxDoubleFunctor.essSurj_mapHomFunctor`, `PrelaxDoubleFunctor.isEquivalence_mapHomFunctor`)
and prove that a lax double functor between equipments that is locally an equivalence on globular
hom-categories is fully faithful on cells (`LaxDoubleFunctor.mapCell_injective`,
`LaxDoubleFunctor.mapCell_surjective`) and induces an equivalence on loose-arrow categories
(`LaxDoubleFunctor.isEquivalence_mapLooseArrow`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §7, especially Propositions 7.5 and 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Invariance of the equipment property under double equivalence -/

section Invariance

variable {D E : DblCat.{u, v, w, x}}

/-- If `D` is equivalent to `E` in `DblCat`, `E` has all companions, and every tight
isomorphism in `D` has a companion, then `D` has all companions. -/
theorem hasCompanions_of_equivalence (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    let η := e.toTight.unitIso
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hiso (η.app b).symm
    obtain ⟨CE⟩ := HasCompanions.nonempty_companion (e.hom.map f)
    -- `e.toTight.functor` and `e.toTight.inverse` are definitionally `e.hom.toFunctor` and
    -- `e.inv.toFunctor` (`toTight_functor`, `toTight_inverse`).
    have hnat :
        (η.app a).hom ≫ e.toTight.inverse.map (e.toTight.functor.map f) ≫ (η.app b).inv = f := by
      have h := (η.hom.naturality f).symm
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h
      simp only [Iso.app_hom, Iso.app_inv]
      rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id f
    exact ⟨(C₁.comp ((e.inv.mapCompanion CE).comp C₂)).cast hnat⟩

/-- If `D` is equivalent to `E` in `DblCat`, `E` has all conjoints, and every tight isomorphism
in `D` has a conjoint, then `D` has all conjoints. -/
theorem hasConjoints_of_equivalence (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    let η := e.toTight.unitIso
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hiso (η.app b).symm
    obtain ⟨CE⟩ := HasConjoints.nonempty_conjoint (e.hom.map f)
    -- `e.toTight.functor` and `e.toTight.inverse` are definitionally `e.hom.toFunctor` and
    -- `e.inv.toFunctor` (`toTight_functor`, `toTight_inverse`).
    have hnat :
        (η.app a).hom ≫ e.toTight.inverse.map (e.toTight.functor.map f) ≫ (η.app b).inv = f := by
      have h := (η.hom.naturality f).symm
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h
      simp only [Iso.app_hom, Iso.app_inv]
      rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id f
    exact ⟨(C₁.comp ((e.inv.mapConjoint CE).comp C₂)).cast hnat⟩

/-- If `D` is equivalent to an equipment `E` in `DblCat` and every tight isomorphism in `D` has a
companion, then `D` is an equipment (Shulman [Sh, §7]). -/
theorem isEquipment_of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D := by
  have : HasCompanions D := hasCompanions_of_equivalence e hiso
  have : HasConjoints D :=
    hasConjoints_of_equivalence e (fun i => (hiso i.symm).map (Companion.toConjointInv i.symm))
  exact IsEquipment.of_hasCompanions_hasConjoints

/-- When `D` is equivalent to an equipment `E` in `DblCat`, `D` is an equipment iff every tight
isomorphism in `D` has a companion. -/
theorem isEquipment_iff_forall_nonempty_companion_of_equivalence
    (e : Bicategory.Equivalence D E) [IsEquipment E] :
    IsEquipment D ↔ ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom) :=
  ⟨fun _ _ _ i => HasCompanions.nonempty_companion i.hom, isEquipment_of_equivalence e⟩

end Invariance

/-! ### Hom-category and loose-arrow equivalences -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- If `D` is an equipment and `F : PrelaxDoubleFunctor D E` is fully faithful on tight arrows
and essentially surjective on `LooseArrow`, then `F.mapHomFunctor a b` is essentially surjective
on each globular hom-category. -/
theorem essSurj_mapHomFunctor (F : PrelaxDoubleFunctor D E) [IsEquipment D]
    [F.toFunctor.Full] [F.toFunctor.Faithful] [F.mapLooseArrow.EssSurj] (a b : D) :
    (F.mapHomFunctor a b).EssSurj where
  mem_essImage n := by
    let X := F.mapLooseArrow.objPreimage ⟨F.obj a, F.obj b, n⟩
    let θ : F.mapLooseArrow.obj X ≅ ⟨F.obj a, F.obj b, n⟩ :=
      F.mapLooseArrow.objObjPreimageIso ⟨F.obj a, F.obj b, n⟩
    let iIso : F.obj a ≅ F.obj X.src :=
      @asIso _ _ _ _ θ.inv.left (LooseArrow.isIso_left θ.inv)
    let jIso : F.obj b ≅ F.obj X.tgt :=
      @asIso _ _ _ _ θ.inv.right (LooseArrow.isIso_right θ.inv)
    let i : a ≅ X.src := F.toFunctor.preimageIso iIso
    let j : b ≅ X.tgt := F.toFunctor.preimageIso jIso
    let m : Loose a b := IsEquipment.restrict i.hom X.loose j.hom
    let ρ : Cell m X.loose i.hom j.hom := IsEquipment.restrictCell i.hom X.loose j.hom
    have : IsIsoCell ρ := IsCartesianCell.isIsoCell_of_isIso ρ
    let φ : (⟨a, b, m⟩ : LooseArrow D) ⟶ X := ⟨i.hom, j.hom, ρ⟩
    have : IsIso φ := LooseArrow.isIso_of_isIsoCell φ
    let ψ₀ : F.mapLooseArrow.obj ⟨a, b, m⟩ ⟶ ⟨F.obj a, F.obj b, n⟩ :=
      F.mapLooseArrow.map φ ≫ θ.hom
    let ψ : (⟨F.obj a, F.obj b, F.mapLoose m⟩ : LooseArrow E) ⟶ ⟨F.obj a, F.obj b, n⟩ := ψ₀
    have : IsIso ψ := inferInstanceAs (IsIso (F.mapLooseArrow.map φ ≫ θ.hom))
    have : IsIso ψ.left := LooseArrow.isIso_left ψ
    have : IsIso ψ.right := LooseArrow.isIso_right ψ
    have : IsIsoCell ψ.cell := LooseArrow.isIsoCell_cell ψ
    have hf : ψ.left = 𝟙 (F.obj a) := by
      have hi : F.map i.hom = iIso.hom := F.toFunctor.map_preimage iIso.hom
      have hid : iIso.hom ≫ θ.hom.left = 𝟙 (F.obj a) := congrArg LooseArrow.Hom.left θ.inv_hom_id
      exact (congrArg (· ≫ θ.hom.left) hi).trans hid
    have hg : ψ.right = 𝟙 (F.obj b) := by
      have hj : F.map j.hom = jIso.hom := F.toFunctor.map_preimage jIso.hom
      have hid : jIso.hom ≫ θ.hom.right = 𝟙 (F.obj b) := congrArg LooseArrow.Hom.right θ.inv_hom_id
      exact (congrArg (· ≫ θ.hom.right) hj).trans hid
    let γ : (F.mapHomFunctor a b).obj m ⟶ n := ψ.cell.cast hf hg
    have : IsIsoCell (γ : Globular (F.mapLoose m) n) := isIsoCell_cast ψ.cell hf hg
    have : IsIso γ := (Globular.isIsoCell_iff_isIso (γ : Globular (F.mapLoose m) n)).mp
      inferInstance
    exact ⟨m, ⟨asIso γ⟩⟩

/-- If `D` is an equipment, `F.toFunctor` is fully faithful, and `F.mapLooseArrow` is an
equivalence, then `F.mapHomFunctor a b` is an equivalence on each globular hom-category. -/
theorem isEquivalence_mapHomFunctor (F : PrelaxDoubleFunctor D E) [IsEquipment D]
    [F.toFunctor.Full] [F.toFunctor.Faithful] [F.mapLooseArrow.IsEquivalence] (a b : D) :
    (F.mapHomFunctor a b).IsEquivalence :=
  @Functor.IsEquivalence.mk _ _ _ _ (F.mapHomFunctor a b)
    (F.faithful_mapHomFunctor a b) (F.full_mapHomFunctor a b) (F.essSurj_mapHomFunctor a b)

/-- If `E` is an equipment and `F` is essentially surjective on tight objects and on every
globular hom-category, then `F.mapLooseArrow` is essentially surjective. -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    [F.toFunctor.EssSurj] [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    F.mapLooseArrow.EssSurj where
  mem_essImage Y := by
    let a := F.toFunctor.objPreimage Y.src
    let b := F.toFunctor.objPreimage Y.tgt
    let e₁ : F.obj a ≅ Y.src := F.toFunctor.objObjPreimageIso Y.src
    let e₂ : F.obj b ≅ Y.tgt := F.toFunctor.objObjPreimageIso Y.tgt
    let n' : Loose (F.obj a) (F.obj b) := IsEquipment.restrict e₁.hom Y.loose e₂.hom
    let ρ : Cell n' Y.loose e₁.hom e₂.hom := IsEquipment.restrictCell e₁.hom Y.loose e₂.hom
    let m : Loose a b := (F.mapHomFunctor a b).objPreimage n'
    let ι : (F.mapHomFunctor a b).obj m ≅ n' := (F.mapHomFunctor a b).objObjPreimageIso n'
    have : IsIsoCell (ι.hom : Globular (F.mapLoose m) n') :=
      Globular.isIsoCell_of_isIso ι.hom
    have : IsIsoCell ρ := IsCartesianCell.isIsoCell_of_isIso ρ
    let φ : F.mapLooseArrow.obj ⟨a, b, m⟩ ⟶ Y :=
      ⟨e₁.hom, e₂.hom, vcomp (ι.hom : Globular (F.mapLoose m) n') ρ
        (Category.id_comp e₁.hom) (Category.id_comp e₂.hom)⟩
    have : IsIso φ.left := inferInstanceAs (IsIso e₁.hom)
    have : IsIso φ.right := inferInstanceAs (IsIso e₂.hom)
    have : IsIsoCell φ.cell := isIsoCell_vcomp_of_eq (ι.hom : Globular (F.mapLoose m) n') ρ _ _
    have : IsIso φ := LooseArrow.isIso_of_isIsoCell φ
    exact ⟨⟨a, b, m⟩, ⟨asIso φ⟩⟩

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax double functor between equipments that is faithful on globular hom-categories is
injective on cells with fixed boundaries (Shulman [Sh, Proposition 7.5]). -/
theorem mapCell_injective (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful]
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} :
    Function.Injective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro α β hαβ
  let r := IsEquipment.restrictCell f n g
  let α' : Globular m (IsEquipment.restrict f n g) :=
    IsCartesianCell.lift r α (Category.id_comp f) (Category.id_comp g)
  let β' : Globular m (IsEquipment.restrict f n g) :=
    IsCartesianCell.lift r β (Category.id_comp f) (Category.id_comp g)
  have hα' : vcomp α' r (Category.id_comp f) (Category.id_comp g) = α :=
    IsCartesianCell.lift_vcomp r α _ _
  have hβ' : vcomp β' r (Category.id_comp f) (Category.id_comp g) = β :=
    IsCartesianCell.lift_vcomp r β _ _
  have : IsCartesianCell (F.mapCell r) := F.isCartesianCell_mapCell r
  have hcomp : vcomp (F.toPrelaxDoubleFunctor.mapGlobular α') (F.mapCell r)
      (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      vcomp (F.toPrelaxDoubleFunctor.mapGlobular β') (F.mapCell r)
        (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) := by
    rw [PrelaxDoubleFunctor.mapGlobular_vcomp, PrelaxDoubleFunctor.mapGlobular_vcomp,
      hα', hβ', hαβ]
  have hmap : (F.toPrelaxDoubleFunctor.mapHomFunctor a b).map α' =
      (F.toPrelaxDoubleFunctor.mapHomFunctor a b).map β' :=
    IsCartesianCell.vcomp_ext (F.mapCell r) _ _ hcomp
  have hglob : α' = β' := (F.toPrelaxDoubleFunctor.mapHomFunctor a b).map_injective hmap
  rw [← hα', ← hβ', hglob]

/-- A lax double functor between equipments that is full on globular hom-categories is
surjective on cells with fixed boundaries (Shulman [Sh, Proposition 7.5]). -/
theorem mapCell_surjective (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full]
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} :
    Function.Surjective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro β
  let r := IsEquipment.restrictCell f n g
  have : IsCartesianCell (F.mapCell r) := F.isCartesianCell_mapCell r
  let β' : Globular (F.mapLoose m) (F.mapLoose (IsEquipment.restrict f n g)) :=
    IsCartesianCell.lift (F.mapCell r) β (Category.id_comp (F.map f)) (Category.id_comp (F.map g))
  have hβ' : vcomp β' (F.mapCell r) (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      β :=
    IsCartesianCell.lift_vcomp (F.mapCell r) β _ _
  obtain ⟨α', hα'⟩ := (F.toPrelaxDoubleFunctor.mapHomFunctor a b).map_surjective β'
  refine ⟨vcomp α' r (Category.id_comp f) (Category.id_comp g), ?_⟩
  rw [← PrelaxDoubleFunctor.mapGlobular_vcomp,
    ← PrelaxDoubleFunctor.mapHomFunctor_map (F := F.toPrelaxDoubleFunctor), hα', hβ']

/-- A lax double functor between equipments that is faithful on tight arrows and on every globular
hom-category is faithful on `LooseArrow`. -/
theorem faithful_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Faithful] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful where
  map_injective {X Y} {φ ψ} h := by
    have hl : φ.left = ψ.left := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left h)
    have hr : φ.right = ψ.right := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right h)
    have hc : F.mapCell (φ.cell.cast hl hr) = F.mapCell ψ.cell := by
      rw [F.toPrelaxDoubleFunctor.mapCell_cast]
      exact eq_of_heq ((Cell.cast_heq _ _ _).trans (congr_arg_heq LooseArrow.Hom.cell h))
    exact LooseArrow.Hom.ext hl hr (F.mapCell_injective hc)

/-- A lax double functor between equipments that is full on tight arrows and on every globular
hom-category is full on `LooseArrow`. -/
theorem full_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Full] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full where
  map_surjective {X Y} ψ := by
    obtain ⟨f, hf⟩ := F.toFunctor.map_surjective ψ.left
    obtain ⟨g, hg⟩ := F.toFunctor.map_surjective ψ.right
    obtain ⟨α, hα⟩ := F.mapCell_surjective (ψ.cell.cast hf.symm hg.symm)
    refine ⟨⟨f, g, α⟩, LooseArrow.Hom.ext' hf hg ?_⟩
    exact (heq_of_eq hα).trans (Cell.cast_heq ψ.cell hf.symm hg.symm)

/-- A lax double functor between equipments that is an equivalence on tight categories and on
every globular hom-category induces an equivalence on `LooseArrow`
(Shulman [Sh, Proposition 7.5]). -/
theorem isEquivalence_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  @Functor.IsEquivalence.mk _ _ _ _ F.toPrelaxDoubleFunctor.mapLooseArrow
    F.faithful_mapLooseArrow F.full_mapLooseArrow F.toPrelaxDoubleFunctor.essSurj_mapLooseArrow

end LaxDoubleFunctor

/-! ### Equivalences between equipments -/

namespace DblCat

variable {D E : DblCat.{u, v, w, x}} [IsEquipment D] [IsEquipment E]

private theorem full_mapLooseArrow_of_isEquivalence (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
  @LaxDoubleFunctor.full_mapLooseArrow _ _ _ _ _ _ F.toLax _ _
    (inferInstanceAs F.toFunctor.Full)
    (fun a b => inferInstanceAs (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full)

private theorem faithful_mapLooseArrow_of_isEquivalence (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
  @LaxDoubleFunctor.faithful_mapLooseArrow _ _ _ _ _ _ F.toLax _ _
    (inferInstanceAs F.toFunctor.Faithful)
    (fun a b => inferInstanceAs (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful)

private noncomputable abbrev equipmentInvObj (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence]
    (Y : LooseArrow E) : LooseArrow D :=
  let e₀ := F.toFunctor.asEquivalence
  let a := e₀.inverse.obj Y.src
  let b := e₀.inverse.obj Y.tgt
  ⟨a, b, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).objPreimage
    (IsEquipment.restrict (e₀.counitIso.hom.app Y.src) Y.loose (e₀.counitIso.hom.app Y.tgt))⟩

private noncomputable def equipmentCounitIso (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence]
    (Y : LooseArrow E) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.obj (equipmentInvObj F Y) ≅ Y :=
  let e₀ := F.toFunctor.asEquivalence
  let a := e₀.inverse.obj Y.src
  let b := e₀.inverse.obj Y.tgt
  let n' := IsEquipment.restrict (e₀.counitIso.hom.app Y.src) Y.loose (e₀.counitIso.hom.app Y.tgt)
  let ρ :=
    IsEquipment.restrictCell (e₀.counitIso.hom.app Y.src) Y.loose (e₀.counitIso.hom.app Y.tgt)
  let ι := (F.toPrelaxDoubleFunctor.mapHomFunctor a b).objObjPreimageIso n'
  have : IsIsoCell (ι.hom : Globular (F.mapLoose (equipmentInvObj F Y).loose) n') :=
    Globular.isIsoCell_of_isIso ι.hom
  have : IsIsoCell ρ := IsCartesianCell.isIsoCell_of_isIso ρ
  let φ : F.toPrelaxDoubleFunctor.mapLooseArrow.obj (equipmentInvObj F Y) ⟶ Y :=
    ⟨e₀.counitIso.hom.app Y.src, e₀.counitIso.hom.app Y.tgt,
      vcomp (ι.hom : Globular (F.mapLoose (equipmentInvObj F Y).loose) n') ρ
        (Category.id_comp _) (Category.id_comp _)⟩
  have : IsIso φ.left := inferInstanceAs (IsIso (e₀.counitIso.hom.app Y.src))
  have : IsIso φ.right := inferInstanceAs (IsIso (e₀.counitIso.hom.app Y.tgt))
  have : IsIsoCell φ.cell := isIsoCell_vcomp_of_eq
    (ι.hom : Globular (F.mapLoose (equipmentInvObj F Y).loose) n') ρ _ _
  have : IsIso φ := LooseArrow.isIso_of_isIsoCell φ
  asIso φ

private noncomputable def equipmentInvFunctor (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    LooseArrow E ⥤ LooseArrow D :=
  have := full_mapLooseArrow_of_isEquivalence F
  have := faithful_mapLooseArrow_of_isEquivalence F
  { obj := equipmentInvObj F
    map {Y₁ Y₂} ψ := F.toPrelaxDoubleFunctor.mapLooseArrow.preimage
      ((equipmentCounitIso F Y₁).hom ≫ ψ ≫ (equipmentCounitIso F Y₂).inv)
    map_id Y := by
      apply F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective
      rw [Functor.map_preimage, Category.id_comp, Iso.hom_inv_id]
      exact (F.toPrelaxDoubleFunctor.mapLooseArrow.map_id (equipmentInvObj F Y)).symm
    map_comp {Y₁ Y₂ Y₃} ψ₁ ψ₂ := by
      apply F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective
      simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_assoc] }

private theorem equipmentInvFunctor_map_left (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence]
    {Y₁ Y₂ : LooseArrow E} (ψ : Y₁ ⟶ Y₂) :
    ((equipmentInvFunctor F).map ψ).left = F.toFunctor.asEquivalence.inverse.map ψ.left := by
  have := full_mapLooseArrow_of_isEquivalence F
  have := faithful_mapLooseArrow_of_isEquivalence F
  have hpre0 : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipmentInvFunctor F).map ψ) =
      (equipmentCounitIso F Y₁).hom ≫ ψ ≫ (equipmentCounitIso F Y₂).inv :=
    F.toPrelaxDoubleFunctor.mapLooseArrow.map_preimage _
  have hmap : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipmentInvFunctor F).map ψ) ≫
      (equipmentCounitIso F Y₂).hom = (equipmentCounitIso F Y₁).hom ≫ ψ := by
    have h := congrArg (· ≫ (equipmentCounitIso F Y₂).hom) hpre0
    dsimp only [equipmentInvFunctor] at h
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  have hmul : F.map ((equipmentInvFunctor F).map ψ).left ≫
      ((equipmentCounitIso F Y₂).hom.left :
        F.obj ((equipmentInvFunctor F).obj Y₂).src ⟶ Y₂.src) =
      ((equipmentCounitIso F Y₁).hom.left :
        F.obj ((equipmentInvFunctor F).obj Y₁).src ⟶ Y₁.src) ≫ ψ.left :=
    congrArg LooseArrow.Hom.left hmap
  have hnat := F.toFunctor.asEquivalence.counitIso.hom.naturality ψ.left
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Functor.asEquivalence_functor] at hnat
  have hcancel : F.map ((equipmentInvFunctor F).map ψ).left ≫
      ((equipmentCounitIso F Y₂).hom.left : F.obj ((equipmentInvFunctor F).obj Y₂).src ⟶ Y₂.src) =
      F.map (F.toFunctor.asEquivalence.inverse.map ψ.left) ≫
        ((equipmentCounitIso F Y₂).hom.left :
          F.obj ((equipmentInvFunctor F).obj Y₂).src ⟶ Y₂.src) :=
    hmul.trans hnat.symm
  have : IsIso ((equipmentCounitIso F Y₂).hom.left :
      F.obj ((equipmentInvFunctor F).obj Y₂).src ⟶ Y₂.src) :=
    LooseArrow.isIso_left (equipmentCounitIso F Y₂).hom
  exact F.toFunctor.map_injective ((cancel_mono ((equipmentCounitIso F Y₂).hom.left :
    F.obj ((equipmentInvFunctor F).obj Y₂).src ⟶ Y₂.src)).mp hcancel)

private theorem equipmentInvFunctor_map_right (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence]
    {Y₁ Y₂ : LooseArrow E} (ψ : Y₁ ⟶ Y₂) :
    ((equipmentInvFunctor F).map ψ).right = F.toFunctor.asEquivalence.inverse.map ψ.right := by
  have := full_mapLooseArrow_of_isEquivalence F
  have := faithful_mapLooseArrow_of_isEquivalence F
  have hpre0 : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipmentInvFunctor F).map ψ) =
      (equipmentCounitIso F Y₁).hom ≫ ψ ≫ (equipmentCounitIso F Y₂).inv :=
    F.toPrelaxDoubleFunctor.mapLooseArrow.map_preimage _
  have hmap : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipmentInvFunctor F).map ψ) ≫
      (equipmentCounitIso F Y₂).hom = (equipmentCounitIso F Y₁).hom ≫ ψ := by
    have h := congrArg (· ≫ (equipmentCounitIso F Y₂).hom) hpre0
    dsimp only [equipmentInvFunctor] at h
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  have hmul : F.map ((equipmentInvFunctor F).map ψ).right ≫
      ((equipmentCounitIso F Y₂).hom.right :
        F.obj ((equipmentInvFunctor F).obj Y₂).tgt ⟶ Y₂.tgt) =
      ((equipmentCounitIso F Y₁).hom.right :
        F.obj ((equipmentInvFunctor F).obj Y₁).tgt ⟶ Y₁.tgt) ≫ ψ.right :=
    congrArg LooseArrow.Hom.right hmap
  have hnat := F.toFunctor.asEquivalence.counitIso.hom.naturality ψ.right
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Functor.asEquivalence_functor] at hnat
  have hcancel : F.map ((equipmentInvFunctor F).map ψ).right ≫
      ((equipmentCounitIso F Y₂).hom.right : F.obj ((equipmentInvFunctor F).obj Y₂).tgt ⟶ Y₂.tgt) =
      F.map (F.toFunctor.asEquivalence.inverse.map ψ.right) ≫
        ((equipmentCounitIso F Y₂).hom.right :
          F.obj ((equipmentInvFunctor F).obj Y₂).tgt ⟶ Y₂.tgt) :=
    hmul.trans hnat.symm
  have : IsIso ((equipmentCounitIso F Y₂).hom.right :
      F.obj ((equipmentInvFunctor F).obj Y₂).tgt ⟶ Y₂.tgt) :=
    LooseArrow.isIso_right (equipmentCounitIso F Y₂).hom
  exact F.toFunctor.map_injective ((cancel_mono ((equipmentCounitIso F Y₂).hom.right :
    F.obj ((equipmentInvFunctor F).obj Y₂).tgt ⟶ Y₂.tgt)).mp hcancel)

private theorem equipmentInvFunctor_comp_src (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    equipmentInvFunctor F ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ F.toFunctor.asEquivalence.inverse := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun Y₁ Y₂ ψ => eq_of_heq ?_)
  dsimp only [Functor.comp_map, PseudoDoubleCategory.src_map]
  exact (heq_of_eq (equipmentInvFunctor_map_left F ψ)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private theorem equipmentInvFunctor_comp_tgt (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    equipmentInvFunctor F ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ F.toFunctor.asEquivalence.inverse := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun Y₁ Y₂ ψ => eq_of_heq ?_)
  dsimp only [Functor.comp_map, PseudoDoubleCategory.tgt_map]
  exact (heq_of_eq (equipmentInvFunctor_map_right F ψ)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private noncomputable def equipmentLooseArrowEquiv (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    LooseArrow D ≌ LooseArrow E :=
  have := full_mapLooseArrow_of_isEquivalence F
  have := faithful_mapLooseArrow_of_isEquivalence F
  { functor := F.toPrelaxDoubleFunctor.mapLooseArrow
    inverse := equipmentInvFunctor F
    unitIso := NatIso.ofComponents
      (fun X => (F.toPrelaxDoubleFunctor.mapLooseArrow.preimageIso
        (equipmentCounitIso F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X))).symm)
      (fun {X₁ X₂} φ => F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective <| by
        dsimp only [equipmentInvFunctor]
        simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, Iso.symm_hom,
          Functor.preimageIso_inv, Functor.map_preimage, Iso.inv_hom_id_assoc])
    counitIso := NatIso.ofComponents (equipmentCounitIso F)
      (fun {Y₁ Y₂} ψ => by
        dsimp only [equipmentInvFunctor]
        simp only [Functor.comp_map, Functor.id_map, Functor.map_preimage, Category.assoc,
          Iso.inv_hom_id, Category.comp_id])
    functor_unitIso_comp X := by
      dsimp only [NatIso.ofComponents, Functor.comp_obj, equipmentInvFunctor]
      rw [Iso.symm_hom, Functor.preimageIso_inv, Functor.map_preimage]
      exact (equipmentCounitIso F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X)).inv_hom_id }

/-- Construct compatible tight and loose-arrow equivalences for a pseudo double functor between
equipments that is an equivalence on tight categories and on every globular hom-category
(Shulman [Sh, Propositions 7.5 and 7.7]). -/
noncomputable def CompatibleEquivalences.ofEquipment (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    CompatibleEquivalences F :=
  CompatibleEquivalences.ofCounit F.toFunctor.asEquivalence (equipmentLooseArrowEquiv F)
    rfl rfl (equipmentInvFunctor_comp_src F) (equipmentInvFunctor_comp_tgt F)
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem CompatibleEquivalences.ofEquipment_tight (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    (CompatibleEquivalences.ofEquipment F).tight = F.toFunctor.asEquivalence :=
  CompatibleEquivalences.ofCounit_tight _ _ _ _ _ _ _ _

/-- A pseudo double functor between equipments is the forward part of an equivalence in `DblCat`
iff its underlying tight functor is an equivalence and it induces an equivalence on every
globular hom-category (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    have ht : e.hom.toFunctor.IsEquivalence := by
      rw [← e.toTight_functor]
      infer_instance
    have hl : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
      rw [← e.toLooseArrow_functor]
      infer_instance
    exact ⟨ht, fun a b => e.hom.toPrelaxDoubleFunctor.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨_, _⟩
    exact (exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences F).mpr
      ⟨CompatibleEquivalences.ofEquipment F⟩

end DblCat

namespace EquipCat

variable {D E : EquipCat.{u, v, w, x}}

/-- Equivalences in `EquipCat` correspond bijectively to equivalences between the underlying
pseudo double categories in `DblCat`. -/
-- Exposed so `hom` and `inv` reduce in the types of the `unit` and `counit` lemmas.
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
theorem equivalenceEquivDblCat_hom (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_unit (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).unit = e.unit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_counit (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).counit = e.counit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_unit (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).unit = e.unit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_counit (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).counit = e.counit :=
  (rfl)

/-- A pseudo double functor between equipments is the forward part of an equivalence in `EquipCat`
iff its underlying tight functor is an equivalence and it induces an equivalence on every
globular hom-category (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, he⟩
    exact (DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom F).mp
      ⟨equivalenceEquivDblCat D E e, he⟩
  · intro h
    obtain ⟨e, he⟩ := (DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom F).mpr h
    exact ⟨(equivalenceEquivDblCat D E).symm e, he⟩

end EquipCat

end TauCeti
