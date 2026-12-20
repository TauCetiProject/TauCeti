/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence

/-!
# Equivalences and invariance of equipments

This module develops two results about double functors and equivalences involving equipments:

1. **Transfer of companions, conjoints, and equipments.** Because normal lax and oplax double
   functors preserve companions and conjoints, a pseudo double category `D` whose tight
   isomorphisms admit companions is an equipment whenever there is a normal lax or oplax double
   functor `E → D` from an equipment `E` that is full and essentially surjective on tight
   categories. In particular, this holds when `D` and `E` are equivalent in `DblCat`.
2. **Characterization of equivalences between equipments.** For a pseudo double functor
   `F : D ⟶ E` between equipments, `F` is the forward part of an equivalence in `DblCat` if and
   only if its tight functor `F.toFunctor` is an equivalence of categories and each induced functor
   `F.toPrelaxDoubleFunctor.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` on
   globular hom-categories is an equivalence of categories.

## Main declarations

* `TauCeti.nonempty_companion_hom_iff_nonempty_conjoint_inv`: for a tight isomorphism `e`,
  companions of `e.hom` exist iff conjoints of `e.inv` exist.
* `TauCeti.LaxDoubleFunctor.isEquipment_of_full_essSurj`,
  `TauCeti.OplaxDoubleFunctor.isEquipment_of_full_essSurj`, and
  `CategoryTheory.Bicategory.Equivalence.isEquipment`: transfer of the equipment property along
  tightly full and essentially surjective normal double functors and along equivalences in
  `DblCat` (together with the `HasCompanions` and `HasConjoints` forms).
* `TauCeti.PrelaxDoubleFunctor.faithful_mapHomFunctor`,
  `TauCeti.PrelaxDoubleFunctor.full_mapHomFunctor`, and
  `TauCeti.PrelaxDoubleFunctor.essSurj_mapLooseArrow`: comparison between local properties on
  globular hom-categories and properties of `mapLooseArrow`.
* `TauCeti.LaxDoubleFunctor.faithful_mapLooseArrow`,
  `TauCeti.LaxDoubleFunctor.full_mapLooseArrow`, and
  `TauCeti.LaxDoubleFunctor.isEquivalence_mapLooseArrow`: local properties on globular
  hom-categories detect the corresponding properties on `mapLooseArrow` between equipments.
* `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`: equivalences out of an
  equipment induce equivalences on all globular hom-categories.
* `TauCeti.DblCat.compatibleEquivalencesOfIsEquivalence`,
  `TauCeti.DblCat.equivalenceOfIsEquivalence`, and
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom`: characterization of
  equivalences between equipments by tight and globular hom-category equivalences.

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

/-! ### Transfer of companions, conjoints, and equipments -/

section Transfer

/-- For a tight isomorphism `e : a ≅ b`, `e.hom` admits a companion if and only if `e.inv`
admits a conjoint. -/
theorem nonempty_companion_hom_iff_nonempty_conjoint_inv
    {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
    {a b : D} (e : a ≅ b) :
    Nonempty (Companion e.hom) ↔ Nonempty (Conjoint e.inv) :=
  ⟨fun ⟨F⟩ => ⟨F.toConjointInv e⟩, fun ⟨G⟩ => ⟨G.toCompanionInv e.symm⟩⟩

private theorem hasCompanions_of_functor_full_essSurj
    {E : Type u₁} [Category.{v₁} E]
    {D : Type u₂} [Category.{v₂} D] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} D]
    (G : E ⥤ D) [G.Full] [G.EssSurj]
    (hmap : ∀ {x y : E} (g : x ⟶ y), Nonempty (Companion (G.map g)))
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    let e₁ : a ≅ G.obj (G.objPreimage a) := (G.objObjPreimageIso a).symm
    let e₂ : G.obj (G.objPreimage b) ≅ b := G.objObjPreimageIso b
    let g : G.objPreimage a ⟶ G.objPreimage b := G.preimage (e₁.inv ≫ f ≫ e₂.inv)
    obtain ⟨C₁⟩ := hiso e₁
    obtain ⟨Cg⟩ := hmap g
    obtain ⟨C₂⟩ := hiso e₂
    have hf : e₁.hom ≫ G.map g ≫ e₂.hom = f := by
      simp [g]
    exact ⟨(C₁.comp (Cg.comp C₂)).cast hf⟩

private theorem hasConjoints_of_functor_full_essSurj
    {E : Type u₁} [Category.{v₁} E]
    {D : Type u₂} [Category.{v₂} D] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} D]
    (G : E ⥤ D) [G.Full] [G.EssSurj]
    (hmap : ∀ {x y : E} (g : x ⟶ y), Nonempty (Conjoint (G.map g)))
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    let e₁ : a ≅ G.obj (G.objPreimage a) := (G.objObjPreimageIso a).symm
    let e₂ : G.obj (G.objPreimage b) ≅ b := G.objObjPreimageIso b
    let g : G.objPreimage a ⟶ G.objPreimage b := G.preimage (e₁.inv ≫ f ≫ e₂.inv)
    obtain ⟨C₁⟩ := hiso e₁
    obtain ⟨Cg⟩ := hmap g
    obtain ⟨C₂⟩ := hiso e₂
    have hf : e₁.hom ≫ G.map g ≫ e₂.hom = f := by
      simp [g]
    exact ⟨(C₁.comp (Cg.comp C₂)).cast hf⟩

end Transfer

namespace LaxDoubleFunctor

variable {E : Type u₁} [Category.{v₁} E] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} E]
  {D : Type u₂} [Category.{v₂} D] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} D]

/-- Transfer `HasCompanions` along a normal lax double functor whose tight functor is full and
essentially surjective, assuming every tight isomorphism in the target has a companion. -/
theorem hasCompanions_of_full_essSurj (G : LaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D :=
  hasCompanions_of_functor_full_essSurj G.toFunctor
    (fun g => ⟨G.mapCompanion (Companion.choose g)⟩) hiso

/-- Transfer `HasConjoints` along a normal lax double functor whose tight functor is full and
essentially surjective, assuming every tight isomorphism in the target has a conjoint. -/
theorem hasConjoints_of_full_essSurj (G : LaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D :=
  hasConjoints_of_functor_full_essSurj G.toFunctor
    (fun g => ⟨G.mapConjoint (Conjoint.choose g)⟩) hiso

/-- Transfer `IsEquipment` along a normal lax double functor whose tight functor is full and
essentially surjective, assuming every tight isomorphism in the target has a companion. -/
theorem isEquipment_of_full_essSurj (G : LaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  haveI : HasCompanions D := G.hasCompanions_of_full_essSurj hiso
  haveI : HasConjoints D := G.hasConjoints_of_full_essSurj fun i =>
    (nonempty_companion_hom_iff_nonempty_conjoint_inv i.symm).mp (hiso i.symm)
  ⟨⟩

end LaxDoubleFunctor

namespace OplaxDoubleFunctor

variable {E : Type u₁} [Category.{v₁} E] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} E]
  {D : Type u₂} [Category.{v₂} D] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} D]

/-- Transfer `HasCompanions` along a normal oplax double functor whose tight functor is full and
essentially surjective, assuming every tight isomorphism in the target has a companion. -/
theorem hasCompanions_of_full_essSurj (G : OplaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D :=
  hasCompanions_of_functor_full_essSurj G.toFunctor
    (fun g => ⟨G.mapCompanion (Companion.choose g)⟩) hiso

/-- Transfer `HasConjoints` along a normal oplax double functor whose tight functor is full and
essentially surjective, assuming every tight isomorphism in the target has a conjoint. -/
theorem hasConjoints_of_full_essSurj (G : OplaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D :=
  hasConjoints_of_functor_full_essSurj G.toFunctor
    (fun g => ⟨G.mapConjoint (Conjoint.choose g)⟩) hiso

/-- Transfer `IsEquipment` along a normal oplax double functor whose tight functor is full and
essentially surjective, assuming every tight isomorphism in the target has a companion. -/
theorem isEquipment_of_full_essSurj (G : OplaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  haveI : HasCompanions D := G.hasCompanions_of_full_essSurj hiso
  haveI : HasConjoints D := G.hasConjoints_of_full_essSurj fun i =>
    (nonempty_companion_hom_iff_nonempty_conjoint_inv i.symm).mp (hiso i.symm)
  ⟨⟩

end OplaxDoubleFunctor

/-! ### Local properties and loose-arrow functors -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- If `F.mapLooseArrow` is faithful, then `F` is faithful on every globular hom-category. -/
theorem faithful_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.mapLooseArrow.Faithful]
    (a b : D) : (F.mapHomFunctor a b).Faithful where
  map_injective {m n α β} h := by
    have hcell : F.mapCell α = F.mapCell β := by
      rw [F.mapCell_globular α, F.mapCell_globular β]
      exact congrArg (fun γ => Cell.cast γ (F.map_id a).symm (F.map_id b).symm) h
    have hmap :
        F.mapLooseArrow.map (⟨𝟙 a, 𝟙 b, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, n⟩) =
          F.mapLooseArrow.map (⟨𝟙 a, 𝟙 b, β⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, n⟩) :=
      LooseArrow.Hom.ext' rfl rfl (heq_of_eq hcell)
    have hhom := F.mapLooseArrow.map_injective hmap
    exact eq_of_heq (congr_arg_heq LooseArrow.Hom.cell hhom)

/-- If `F.toFunctor` is faithful and `F.mapLooseArrow` is full, then `F` is full on every globular
hom-category. -/
theorem full_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.toFunctor.Faithful]
    [F.mapLooseArrow.Full] (a b : D) : (F.mapHomFunctor a b).Full where
  map_surjective {m n} β := by
    let ψ : F.mapLooseArrow.obj ⟨a, b, m⟩ ⟶ F.mapLooseArrow.obj ⟨a, b, n⟩ :=
      ⟨F.map (𝟙 a), F.map (𝟙 b), β.cast (F.map_id a).symm (F.map_id b).symm⟩
    obtain ⟨φ, hφ⟩ := F.mapLooseArrow.map_surjective ψ
    rcases φ with ⟨f, g, γ⟩
    have hf : f = 𝟙 a := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left hφ)
    have hg : g = 𝟙 b := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right hφ)
    subst hf hg
    refine ⟨γ, ?_⟩
    have hcell : F.mapCell γ = β.cast (F.map_id a).symm (F.map_id b).symm :=
      eq_of_heq (congr_arg_heq LooseArrow.Hom.cell hφ)
    rw [mapHomFunctor_map, mapGlobular_def, hcell]
    exact (Cell.cast_cast _ _ _ _ _).trans (Cell.cast_rfl _)

/-- If `E` is an equipment, `F.toFunctor` is essentially surjective, and `F` is essentially
surjective on every globular hom-category, then `F.mapLooseArrow` is essentially surjective. -/
theorem essSurj_mapLooseArrow [IsEquipment E] (F : PrelaxDoubleFunctor D E)
    [F.toFunctor.EssSurj] [∀ a b : D, (F.mapHomFunctor a b).EssSurj] :
    F.mapLooseArrow.EssSurj where
  mem_essImage Y := by
    rcases Y with ⟨x, y, n⟩
    let a : D := F.toFunctor.objPreimage x
    let b : D := F.toFunctor.objPreimage y
    let e₁ : F.obj a ≅ x := F.toFunctor.objObjPreimageIso x
    let e₂ : F.obj b ≅ y := F.toFunctor.objObjPreimageIso y
    let R : Restriction e₁.hom n e₂.hom :=
      Restriction.ofIsCartesianCell (IsEquipment.restrictCell e₁.hom n e₂.hom)
    let m : LooseHom a b := (F.mapHomFunctor a b).objPreimage R.loose
    let iso₁ : GlobularIso (F.mapLoose m) R.loose :=
      ((F.mapHomFunctor a b).objObjPreimageIso R.loose).toGlobularIso
    let iso₂ : CellIso R.loose n e₁ e₂ := R.toCellIso
    refine ⟨⟨a, b, m⟩, ⟨(iso₁.trans iso₂ (Iso.refl_trans e₁) (Iso.refl_trans e₂)).toLooseArrowIso⟩⟩

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Between equipments, a lax double functor that is faithful on `LooseHom a b` is injective on
cells with source `m : Loose a b`. -/
theorem mapCell_injective [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [(F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful] :
    Function.Injective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro α₁ α₂ h
  let R : Restriction f n g := Restriction.ofIsCartesianCell (IsEquipment.restrictCell f n g)
  let γ₁ : Globular m R.loose := R.lift α₁ (Category.id_comp f) (Category.id_comp g)
  let γ₂ : Globular m R.loose := R.lift α₂ (Category.id_comp f) (Category.id_comp g)
  have hF : F.toPrelaxDoubleFunctor.mapGlobular γ₁ = F.toPrelaxDoubleFunctor.mapGlobular γ₂ := by
    apply IsCartesianCell.vcomp_ext (F.mapCell R.cell) (Category.id_comp _) (Category.id_comp _)
    rw [F.toPrelaxDoubleFunctor.mapGlobular_vcomp, F.toPrelaxDoubleFunctor.mapGlobular_vcomp,
      R.lift_vcomp, R.lift_vcomp, h]
  have hγ : γ₁ = γ₂ := (F.toPrelaxDoubleFunctor.mapHomFunctor a b).map_injective hF
  calc
    α₁ = vcomp γ₁ R.cell (Category.id_comp f) (Category.id_comp g) := (R.lift_vcomp _ _ _).symm
    _ = vcomp γ₂ R.cell (Category.id_comp f) (Category.id_comp g) := by rw [hγ]
    _ = α₂ := R.lift_vcomp _ _ _

/-- Between equipments, a lax double functor that is full on `LooseHom a b` is surjective on
cells with source `m : Loose a b`. -/
theorem mapCell_surjective [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [(F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full] :
    Function.Surjective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro β
  let R : Restriction f n g := Restriction.ofIsCartesianCell (IsEquipment.restrictCell f n g)
  let FR : Restriction (F.map f) (F.mapLoose n) (F.map g) := F.mapRestriction R
  let δ : Globular (F.mapLoose m) (F.mapLoose R.loose) :=
    FR.lift β (Category.id_comp _) (Category.id_comp _)
  obtain ⟨γ, hγ⟩ := (F.toPrelaxDoubleFunctor.mapHomFunctor a b).map_surjective δ
  refine ⟨vcomp γ R.cell (Category.id_comp f) (Category.id_comp g), ?_⟩
  rw [← F.toPrelaxDoubleFunctor.mapGlobular_vcomp]
  have hγ' : F.toPrelaxDoubleFunctor.mapGlobular γ = δ := hγ
  rw [hγ']
  exact FR.lift_vcomp β (Category.id_comp _) (Category.id_comp _)

/-- Between equipments, a lax double functor that is faithful on tight arrows and on every
globular hom-category is faithful on `LooseArrow`. -/
theorem faithful_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Faithful] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful where
  map_injective {X Y φ₁ φ₂} h := by
    rcases φ₁ with ⟨f₁, g₁, α₁⟩
    rcases φ₂ with ⟨f₂, g₂, α₂⟩
    have hf : f₁ = f₂ := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left h)
    have hg : g₁ = g₂ := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right h)
    subst hf hg
    have hcell : F.mapCell α₁ = F.mapCell α₂ :=
      eq_of_heq (congr_arg_heq LooseArrow.Hom.cell h)
    have hα : α₁ = α₂ := F.mapCell_injective hcell
    subst hα
    rfl

/-- Between equipments, a lax double functor that is full on tight arrows and on every globular
hom-category is full on `LooseArrow`. -/
theorem full_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Full] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full where
  map_surjective {X Y} ψ := by
    rcases ψ with ⟨f', g', β⟩
    obtain ⟨f, hf⟩ := F.toFunctor.map_surjective f'
    obtain ⟨g, hg⟩ := F.toFunctor.map_surjective g'
    subst hf hg
    obtain ⟨α, hα⟩ := F.mapCell_surjective (m := X.loose) (n := Y.loose) (f := f) (g := g) β
    exact ⟨⟨f, g, α⟩, LooseArrow.Hom.ext' rfl rfl (heq_of_eq hα)⟩

/-- Between equipments, a lax double functor that is an equivalence on tight categories and on
every globular hom-category is an equivalence on `LooseArrow`. -/
theorem isEquivalence_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  { faithful := F.faithful_mapLooseArrow
    full := F.full_mapLooseArrow
    essSurj := F.toPrelaxDoubleFunctor.essSurj_mapLooseArrow }

end LaxDoubleFunctor

end TauCeti

/-! ### Consequences for equivalences in `DblCat` -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti PseudoDoubleCategoryStruct

variable {D E : DblCat.{u, v, w, x}}

/-- Transfer `HasCompanions` backwards along an equivalence in `DblCat`, assuming every tight
isomorphism in `D` has a companion. -/
theorem hasCompanions (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D :=
  haveI : e.inv.toLax.toFunctor.IsEquivalence := e.toTight.isEquivalence_inverse
  e.inv.toLax.hasCompanions_of_full_essSurj hiso

/-- Transfer `HasConjoints` backwards along an equivalence in `DblCat`, assuming every tight
isomorphism in `D` has a conjoint. -/
theorem hasConjoints (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D :=
  haveI : e.inv.toLax.toFunctor.IsEquivalence := e.toTight.isEquivalence_inverse
  e.inv.toLax.hasConjoints_of_full_essSurj hiso

/-- Transfer `IsEquipment` backwards along an equivalence in `DblCat`, assuming every tight
isomorphism in `D` has a companion. -/
theorem isEquipment (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  haveI : e.inv.toLax.toFunctor.IsEquivalence := e.toTight.isEquivalence_inverse
  e.inv.toLax.isEquipment_of_full_essSurj hiso

private theorem mapIso_unit_trans_counit_eq_refl (e : Bicategory.Equivalence D E) (a : D)
    {ε : e.hom.toFunctor.obj (e.inv.toFunctor.obj (e.hom.toFunctor.obj a)) ≅ e.hom.toFunctor.obj a}
    (hε : ε.hom = e.counit.hom.app (e.hom.obj a)) :
    e.hom.toFunctor.mapIso (e.toTight.unitIso.app a) ≪≫ ε = Iso.refl (e.hom.obj a) := by
  apply Iso.ext
  have hη : (e.toTight.unitIso.app a).hom = e.unit.hom.app a :=
    NatTrans.congr_app e.toTight_unitIso_hom a
  have hlt := e.adj.toTight.left_triangle_components a
  rw [e.adj.toTight_unit, e.adj.toTight_counit] at hlt
  exact (Iso.trans_hom _ _).trans (by
    rw [Functor.mapIso_hom, hε, hη, Iso.refl_hom]
    exact hlt)

/-- An equivalence in `DblCat` out of an equipment is essentially surjective on every globular
hom-category. -/
theorem essSurj_mapHomFunctor [IsEquipment D] (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).EssSurj where
  mem_essImage n := by
    let ηa : a ≅ e.inv.obj (e.hom.obj a) := e.toTight.unitIso.app a
    let ηb : b ≅ e.inv.obj (e.hom.obj b) := e.toTight.unitIso.app b
    let R : Restriction ηa.hom (e.inv.mapLoose n) ηb.hom :=
      Restriction.ofIsCartesianCell (IsEquipment.restrictCell ηa.hom (e.inv.mapLoose n) ηb.hom)
    let c₁ : CellIso (e.hom.mapLoose R.loose) (e.hom.mapLoose (e.inv.mapLoose n))
        (e.hom.toFunctor.mapIso ηa) (e.hom.toFunctor.mapIso ηb) :=
      e.hom.toPrelaxDoubleFunctor.mapCellIso R.toCellIso
    let ε : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.obj
        (e.inv.toPrelaxDoubleFunctor.mapLooseArrow.obj ⟨e.hom.obj a, e.hom.obj b, n⟩) ≅
        ⟨e.hom.obj a, e.hom.obj b, n⟩ :=
      e.toLooseArrow.counitIso.app ⟨e.hom.obj a, e.hom.obj b, n⟩
    let c₂ : CellIso (e.hom.mapLoose (e.inv.mapLoose n)) n
        ((PseudoDoubleCategory.src E).mapIso ε) ((PseudoDoubleCategory.tgt E).mapIso ε) :=
      LooseArrow.isoToCellIso ε
    have hf : e.hom.toFunctor.mapIso ηa ≪≫ (PseudoDoubleCategory.src E).mapIso ε =
        Iso.refl (e.hom.obj a) :=
      mapIso_unit_trans_counit_eq_refl e a
        ((NatTrans.congr_app e.toLooseArrow_counitIso_hom_whiskerRight_src
          ⟨e.hom.obj a, e.hom.obj b, n⟩).trans (by rw [e.toTight_counitIso_hom]; rfl))
    have hg : e.hom.toFunctor.mapIso ηb ≪≫ (PseudoDoubleCategory.tgt E).mapIso ε =
        Iso.refl (e.hom.obj b) :=
      mapIso_unit_trans_counit_eq_refl e b
        ((NatTrans.congr_app e.toLooseArrow_counitIso_hom_whiskerRight_tgt
          ⟨e.hom.obj a, e.hom.obj b, n⟩).trans (by rw [e.toTight_counitIso_hom]; rfl))
    exact ⟨R.loose, ⟨GlobularIso.toIso (c₁.trans c₂ hf hg)⟩⟩

/-- An equivalence in `DblCat` out of an equipment induces an equivalence on every globular
hom-category. -/
theorem isEquivalence_mapHomFunctor [IsEquipment D] (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  have : e.hom.toFunctor.Faithful := e.toTight.faithful_functor
  have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.Full := e.toLooseArrow.full_functor
  have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := e.toLooseArrow.faithful_functor
  { faithful := e.hom.toPrelaxDoubleFunctor.faithful_mapHomFunctor a b
    full := e.hom.toPrelaxDoubleFunctor.full_mapHomFunctor a b
    essSurj := e.essSurj_mapHomFunctor a b }

end CategoryTheory.Bicategory.Equivalence

/-! ### Characterization of equivalences between equipments -/

namespace TauCeti.DblCat

open CategoryTheory PseudoDoubleCategoryStruct

variable {D E : DblCat.{u, v, w, x}} [IsEquipment E]

section InvConstruction

variable (F : D ⟶ E) [F.toFunctor.IsEquivalence]
  [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence]

private noncomputable def invLooseObj (Y : LooseArrow E) : LooseArrow D :=
  let e := F.toFunctor.asEquivalence
  let a := e.inverse.obj Y.src
  let b := e.inverse.obj Y.tgt
  let R := IsEquipment.restrict (e.counitIso.app Y.src).hom Y.loose (e.counitIso.app Y.tgt).hom
  ⟨a, b, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).objPreimage R⟩

private noncomputable def counitLooseApp (Y : LooseArrow E) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.obj (invLooseObj F Y) ≅ Y :=
  let e := F.toFunctor.asEquivalence
  let a := e.inverse.obj Y.src
  let b := e.inverse.obj Y.tgt
  let R : Restriction (e.counitIso.app Y.src).hom Y.loose (e.counitIso.app Y.tgt).hom :=
    Restriction.ofIsCartesianCell
      (IsEquipment.restrictCell (e.counitIso.app Y.src).hom Y.loose (e.counitIso.app Y.tgt).hom)
  let iso₁ : GlobularIso
      (F.mapLoose ((F.toPrelaxDoubleFunctor.mapHomFunctor a b).objPreimage R.loose)) R.loose :=
    ((F.toPrelaxDoubleFunctor.mapHomFunctor a b).objObjPreimageIso R.loose).toGlobularIso
  let iso₂ : CellIso R.loose Y.loose (e.counitIso.app Y.src) (e.counitIso.app Y.tgt) :=
    R.toCellIso
  (iso₁.trans iso₂ (Iso.refl_trans _) (Iso.refl_trans _)).toLooseArrowIso

private theorem counitLooseApp_hom_left (Y : LooseArrow E) :
    (counitLooseApp F Y).hom.left = F.toFunctor.asEquivalence.counitIso.hom.app Y.src := by
  dsimp only [counitLooseApp]
  rw [CellIso.toLooseArrowIso_hom_left]
  rfl

private theorem counitLooseApp_hom_right (Y : LooseArrow E) :
    (counitLooseApp F Y).hom.right = F.toFunctor.asEquivalence.counitIso.hom.app Y.tgt := by
  dsimp only [counitLooseApp]
  rw [CellIso.toLooseArrowIso_hom_right]
  rfl

private theorem counitLooseApp_inv_left (Y : LooseArrow E) :
    (counitLooseApp F Y).inv.left = F.toFunctor.asEquivalence.counitIso.inv.app Y.src := by
  dsimp only [counitLooseApp]
  rw [CellIso.toLooseArrowIso_inv_left]
  rfl

private theorem counitLooseApp_inv_right (Y : LooseArrow E) :
    (counitLooseApp F Y).inv.right = F.toFunctor.asEquivalence.counitIso.inv.app Y.tgt := by
  dsimp only [counitLooseApp]
  rw [CellIso.toLooseArrowIso_inv_right]
  rfl

variable [IsEquipment D]

private theorem full_mapLooseArrow_aux : F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
  haveI : F.toLax.toFunctor.Full := ‹F.toFunctor.IsEquivalence›.full
  haveI : ∀ a b : D, (F.toLax.toPrelaxDoubleFunctor.mapHomFunctor a b).Full := fun a b =>
    (‹∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence› a b).full
  F.toLax.full_mapLooseArrow

private theorem faithful_mapLooseArrow_aux : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
  haveI : F.toLax.toFunctor.Faithful := ‹F.toFunctor.IsEquivalence›.faithful
  haveI : ∀ a b : D, (F.toLax.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful := fun a b =>
    (‹∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence› a b).faithful
  F.toLax.faithful_mapLooseArrow

private noncomputable def invLooseFunctor : LooseArrow E ⥤ LooseArrow D :=
  letI := full_mapLooseArrow_aux F
  letI := faithful_mapLooseArrow_aux F
  { obj := invLooseObj F
    map {Y₁ Y₂} ψ := F.toPrelaxDoubleFunctor.mapLooseArrow.preimage
      ((counitLooseApp F Y₁).hom ≫ ψ ≫ (counitLooseApp F Y₂).inv)
    map_id Y := F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective <| by
      rw [Functor.map_preimage, Functor.map_id, Category.id_comp, Iso.hom_inv_id]
    map_comp {X Y Z} φ ψ := F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective <| by
      rw [Functor.map_preimage, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id_assoc] }

private theorem invLooseFunctor_comp_src :
    invLooseFunctor F ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ F.toFunctor.asEquivalence.inverse := by
  have := full_mapLooseArrow_aux F
  have := faithful_mapLooseArrow_aux F
  refine Functor.hext (fun _ => rfl) fun Y₁ Y₂ ψ => heq_of_eq <| F.toFunctor.map_injective ?_
  have h := congrArg LooseArrow.Hom.left
    (F.toPrelaxDoubleFunctor.mapLooseArrow.map_preimage
      ((counitLooseApp F Y₁).hom ≫ ψ ≫ (counitLooseApp F Y₂).inv))
  simp only [invLooseFunctor, Functor.comp_map, PseudoDoubleCategory.src_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_left,
    counitLooseApp_hom_left, counitLooseApp_inv_left,
    Functor.asEquivalence_inverse, Functor.inv,
    Functor.asEquivalence_counitIso_hom_app,
    Functor.asEquivalence_counitIso_inv_app] at h ⊢
  exact h.trans (F.toFunctor.map_preimage _).symm

private theorem invLooseFunctor_comp_tgt :
    invLooseFunctor F ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ F.toFunctor.asEquivalence.inverse := by
  have := full_mapLooseArrow_aux F
  have := faithful_mapLooseArrow_aux F
  refine Functor.hext (fun _ => rfl) fun Y₁ Y₂ ψ => heq_of_eq <| F.toFunctor.map_injective ?_
  have h := congrArg LooseArrow.Hom.right
    (F.toPrelaxDoubleFunctor.mapLooseArrow.map_preimage
      ((counitLooseApp F Y₁).hom ≫ ψ ≫ (counitLooseApp F Y₂).inv))
  simp only [invLooseFunctor, Functor.comp_map, PseudoDoubleCategory.tgt_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_right,
    counitLooseApp_hom_right, counitLooseApp_inv_right,
    Functor.asEquivalence_inverse, Functor.inv,
    Functor.asEquivalence_counitIso_hom_app,
    Functor.asEquivalence_counitIso_inv_app] at h ⊢
  exact h.trans (F.toFunctor.map_preimage _).symm

private noncomputable def looseArrowEquivalenceOfIsEquivalence : LooseArrow D ≌ LooseArrow E :=
  letI := full_mapLooseArrow_aux F
  letI := faithful_mapLooseArrow_aux F
  { functor := F.toPrelaxDoubleFunctor.mapLooseArrow
    inverse := invLooseFunctor F
    unitIso := NatIso.ofComponents
      (fun X => (F.toPrelaxDoubleFunctor.mapLooseArrow.preimageIso
        (counitLooseApp F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X))).symm)
      (fun {X Y} φ => F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective <| by
        -- Reduce functor/iso wrappers so `map_comp` and `map_preimage` match uniformly.
        dsimp only [invLooseFunctor, NatIso.ofComponents_hom_app, Iso.symm_hom,
          Functor.preimageIso_inv, Functor.id_obj, Functor.id_map,
          Functor.comp_obj, Functor.comp_map]
        rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_inv, Functor.preimageIso_inv,
          Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
        simp only [Iso.inv_hom_id_assoc])
    counitIso := NatIso.ofComponents (counitLooseApp F) fun {Y₁ Y₂} ψ => by
      dsimp only [invLooseFunctor, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
        Functor.id_map]
      rw [Functor.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    functor_unitIso_comp X := by
      dsimp only [invLooseFunctor, NatIso.ofComponents_hom_app, Iso.symm_hom,
        Functor.preimageIso_inv, Functor.comp_obj, Functor.id_obj]
      exact (congrArg (· ≫ (counitLooseApp F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X)).hom)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map_preimage _)).trans (Iso.inv_hom_id _) }

end InvConstruction

variable [IsEquipment D]

/-- Compatible ordinary equivalences on tight categories and categories of loose arrows assembled
from equivalences on the tight category and on every globular hom-category between equipments. -/
noncomputable def compatibleEquivalencesOfIsEquivalence (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    CompatibleEquivalences F :=
  CompatibleEquivalences.ofCounit
    F.toFunctor.asEquivalence
    (looseArrowEquivalenceOfIsEquivalence F)
    rfl
    rfl
    (invLooseFunctor_comp_src F)
    (invLooseFunctor_comp_tgt F)
    (fun Y => heq_of_eq (counitLooseApp_hom_left F Y))
    (fun Y => heq_of_eq (counitLooseApp_hom_right F Y))

@[simp]
theorem compatibleEquivalencesOfIsEquivalence_tight (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    (compatibleEquivalencesOfIsEquivalence F).tight = F.toFunctor.asEquivalence :=
  CompatibleEquivalences.ofCounit_tight _ _ _ _ _ _ _ _

/-- Upgrade a pseudo double functor between equipments that is an equivalence on tight categories
and on every globular hom-category to an equivalence in `DblCat` (Shulman, Corollary 7.9). -/
noncomputable def equivalenceOfIsEquivalence (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    CategoryTheory.Bicategory.Equivalence D E :=
  (compatibleEquivalencesOfIsEquivalence F).toEquivalence

@[simp]
theorem equivalenceOfIsEquivalence_hom (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    (equivalenceOfIsEquivalence F).hom = F :=
  (compatibleEquivalencesOfIsEquivalence F).toEquivalence_hom

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `DblCat` if and only if its tight functor and all of its induced functors on globular
hom-categories are equivalences of categories (Shulman, Corollary 7.9). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom (F : D ⟶ E) :
    (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨hT, hH⟩
    have := hT
    have := hH
    exact ⟨equivalenceOfIsEquivalence F, equivalenceOfIsEquivalence_hom F⟩

end TauCeti.DblCat
