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

/-!
# Equivalences of equipments

This module develops invariance of the equipment property under equivalences of pseudo double
categories and Shulman's characterization of equivalences between equipments:

* **Transport of equipments**: if `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and
  every tight isomorphism in `D` admits a companion, then `D` is an equipment
  (`DblCat.isEquipment_of_equivalence`). More generally, companions, conjoints, and the equipment
  property pull back along any normal lax double functor `G : LaxDoubleFunctor E D` equipped with a
  tight functor `F : D ⥤ E` and a natural isomorphism `𝟭 D ≅ F ⋙ G.toFunctor`.
* **Local fullness and faithfulness**: for a normal lax (in particular, pseudo) double functor
  between equipments, `F.mapLooseArrow` is faithful (resp. full and faithful) iff both `F.toFunctor`
  and every globular hom-functor `F.mapHomFunctor a b` are faithful (resp. full and faithful).
  Conversely, for a prelax double functor with `F.toFunctor` fully faithful and `F.mapLooseArrow`
  an equivalence, each `F.mapHomFunctor a b` is an equivalence when tight isomorphisms in `D`
  admit companions.
* **Equivalences between equipments**: a pseudo double functor `F : D ⟶ E` between equipments is
  part of an equivalence in `DblCat` (equivalently, in `EquipCat`) iff `F.toFunctor` is an
  equivalence of categories and each globular hom-functor `F.mapHomFunctor a b` is an equivalence
  (`DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`, `EquipCat.exists_equivalence_hom_eq_iff`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5 and 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Transport of companions, conjoints, and equipments -/

section Transport

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

private theorem natIso_conj_eq {D : Type u₁} [Category.{v₁} D]
    {E : Type u₂} [Category.{v₂} E] {F : D ⥤ E} {G : E ⥤ D}
    (η : 𝟭 D ≅ F ⋙ G) {a b : D} (f : a ⟶ b) :
    (η.hom.app a ≫ G.map (F.map f)) ≫ η.inv.app b = f := by
  have h := η.hom.naturality f
  dsimp at h
  simpa [Category.assoc] using (congrArg (· ≫ η.inv.app b) h).symm

/-- If every tight arrow in `E` has a companion, every tight isomorphism in `D` has a companion,
and `𝟭 D ≅ F ⋙ G.toFunctor` for a normal lax double functor `G : LaxDoubleFunctor E D`, then
every tight arrow in `D` has a companion. -/
theorem HasCompanions.of_natIso [HasCompanions E] (F : D ⥤ E) (G : LaxDoubleFunctor E D)
    [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D where
  nonempty_companion {a b} f :=
    ⟨(((hiso (η.app a)).some.comp
      (G.mapCompanion (Companion.choose (F.map f)))).comp
      (hiso (η.app b).symm).some).cast (natIso_conj_eq η f)⟩

/-- If every tight arrow in `E` has a conjoint, every tight isomorphism in `D` has a conjoint,
and `𝟭 D ≅ F ⋙ G.toFunctor` for a normal lax double functor `G : LaxDoubleFunctor E D`, then
every tight arrow in `D` has a conjoint. -/
theorem HasConjoints.of_natIso [HasConjoints E] (F : D ⥤ E) (G : LaxDoubleFunctor E D)
    [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D where
  nonempty_conjoint {a b} f :=
    ⟨(((hiso (η.app a)).some.comp
      (G.mapConjoint (Conjoint.choose (F.map f)))).comp
      (hiso (η.app b).symm).some).cast (natIso_conj_eq η f)⟩

/-- If `E` is an equipment, every tight isomorphism in `D` has a companion, and
`𝟭 D ≅ F ⋙ G.toFunctor` for a normal lax double functor `G : LaxDoubleFunctor E D`, then `D` is an
equipment. -/
theorem IsEquipment.of_natIso [IsEquipment E] (F : D ⥤ E) (G : LaxDoubleFunctor E D)
    [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D := by
  have : HasCompanions D := HasCompanions.of_natIso F G η hiso
  have : HasConjoints D :=
    HasConjoints.of_natIso F G η fun i => ⟨(hiso i.symm).some.toConjointInv i.symm⟩
  exact IsEquipment.of_hasCompanions_hasConjoints

end Transport

namespace DblCat

open CategoryTheory.Bicategory

/-- If `D` and `E` are equivalent in `DblCat`, every tight arrow in `E` has a companion, and
every tight isomorphism in `D` has a companion, then every tight arrow in `D` has a companion. -/
theorem hasCompanions_of_equivalence {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : HasCompanions D :=
  HasCompanions.of_natIso e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- If `D` and `E` are equivalent in `DblCat`, every tight arrow in `E` has a conjoint, and
every tight isomorphism in `D` has a conjoint, then every tight arrow in `D` has a conjoint. -/
theorem hasConjoints_of_equivalence {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) : HasConjoints D :=
  HasConjoints.of_natIso e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and every tight isomorphism in
`D` has a companion, then `D` is an equipment. -/
theorem isEquipment_of_equivalence {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  IsEquipment.of_natIso e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Equivalent pseudo double categories whose tight isomorphisms admit companions are simultaneously
equipments. -/
theorem isEquipment_iff_of_equivalence {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E)
    (hD : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom))
    (hE : ∀ {a b : E} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => isEquipment_of_equivalence e.symm hE, fun _ => isEquipment_of_equivalence e hD⟩

end DblCat

/-! ### Local fullness, faithfulness, and essential surjectivity -/

section LocalEquivalence

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

namespace PrelaxDoubleFunctor

/-- If `F.toFunctor` is fully faithful, `F.mapLooseArrow` is essentially surjective, and tight
isomorphisms in `D` admit companions, then each globular hom-functor `F.mapHomFunctor a b` is
essentially surjective (Shulman [Sh, Proposition 7.5]). -/
theorem essSurj_mapHomFunctor_of_essSurj_mapLooseArrow
    (F : PrelaxDoubleFunctor D E) [F.toFunctor.Full] [F.toFunctor.Faithful]
    [F.mapLooseArrow.EssSurj]
    (hiso : ∀ {x y : D} (i : x ≅ y), Nonempty (Companion i.hom)) (a b : D) :
    (F.mapHomFunctor a b).EssSurj := by
  refine ⟨fun q => ?_⟩
  let Y : LooseArrow.{u₂, v₂, w₂, x₂} E := ⟨F.obj a, F.obj b, q⟩
  let X := F.mapLooseArrow.objPreimage Y
  let θ : F.mapLooseArrow.obj X ≅ Y := F.mapLooseArrow.objObjPreimageIso Y
  let α := LooseArrow.isoToCellIso θ
  let u : F.obj X.src ≅ F.obj a := (PseudoDoubleCategory.src E).mapIso θ
  let v : F.obj X.tgt ≅ F.obj b := (PseudoDoubleCategory.tgt E).mapIso θ
  let i : a ≅ X.src := F.toFunctor.preimageIso u.symm
  let j : b ≅ X.tgt := F.toFunctor.preimageIso v.symm
  let R := Restriction.ofCompanionConjoint (hiso i).some X.loose
    ((hiso j.symm).some.toConjointInv j.symm)
  have hu : F.toFunctor.mapIso i ≪≫ u = Iso.refl (F.obj a) := by
    ext
    simp [i]
  have hv : F.toFunctor.mapIso j ≪≫ v = Iso.refl (F.obj b) := by
    ext
    simp [j]
  let γ : GlobularIso (F.mapLoose R.loose) q := (F.mapCellIso R.toCellIso).trans α hu hv
  exact ⟨R.loose, ⟨γ.toIso⟩⟩

/-- If `F.toFunctor` is fully faithful, `F.mapLooseArrow` is an equivalence, and tight isomorphisms
in `D` admit companions, then each globular hom-functor `F.mapHomFunctor a b` is an
equivalence. -/
theorem isEquivalence_mapHomFunctor_of_isEquivalence
    (F : PrelaxDoubleFunctor D E) [F.toFunctor.Full] [F.toFunctor.Faithful]
    [F.mapLooseArrow.IsEquivalence]
    (hiso : ∀ {x y : D} (i : x ≅ y), Nonempty (Companion i.hom)) (a b : D) :
    (F.mapHomFunctor a b).IsEquivalence where
  faithful := F.faithful_mapHomFunctor_of_faithful_mapLooseArrow a b
  full := F.full_mapHomFunctor_of_full_mapLooseArrow a b
  essSurj := F.essSurj_mapHomFunctor_of_essSurj_mapLooseArrow hiso a b

/-- If `R` is a restriction of `n` along `(f, g)` whose cell is sent to a cartesian cell by `F`
and `F.mapHomFunctor a b` is faithful, then `F.mapCell` is injective on cells with target `n`
and frames `(f, g)`. -/
theorem mapCell_injective_of_restriction (F : PrelaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) [IsCartesianCell (F.mapCell R.cell)]
    [(F.mapHomFunctor a b).Faithful] (m : Loose a b) :
    Function.Injective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro α₁ α₂ h
  let β₁ : Globular m R.loose := R.lift α₁ (Category.id_comp f) (Category.id_comp g)
  let β₂ : Globular m R.loose := R.lift α₂ (Category.id_comp f) (Category.id_comp g)
  have hcomp : vcomp (F.mapGlobular β₁) (F.mapCell R.cell)
      (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      vcomp (F.mapGlobular β₂) (F.mapCell R.cell)
        (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) := by
    rw [F.mapGlobular_vcomp, F.mapGlobular_vcomp, R.lift_vcomp, R.lift_vcomp, h]
  have hglob : F.mapGlobular β₁ = F.mapGlobular β₂ :=
    IsCartesianCell.vcomp_ext (F.mapCell R.cell)
      (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) hcomp
  have hβ : β₁ = β₂ := (F.mapHomFunctor a b).map_injective hglob
  calc
    α₁ = vcomp β₁ R.cell (Category.id_comp f) (Category.id_comp g) := (R.lift_vcomp α₁ _ _).symm
    _ = vcomp β₂ R.cell (Category.id_comp f) (Category.id_comp g) := by rw [hβ]
    _ = α₂ := R.lift_vcomp α₂ _ _

/-- If `R` is a restriction of `n` along `(f, g)` whose cell is sent to a cartesian cell by `F`
and `F.mapHomFunctor a b` is full, then `F.mapCell` is surjective on cells with target `n`
and frames `(f, g)`. -/
theorem mapCell_surjective_of_restriction (F : PrelaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) [IsCartesianCell (F.mapCell R.cell)]
    [(F.mapHomFunctor a b).Full] (m : Loose a b) :
    Function.Surjective (F.mapCell (m := m) (n := n) (f := f) (g := g)) := by
  intro θ
  let γ : Globular (F.mapLoose m) (F.mapLoose R.loose) :=
    IsCartesianCell.lift (F.mapCell R.cell) θ
      (Category.id_comp (F.map f)) (Category.id_comp (F.map g))
  obtain ⟨β, hβ⟩ := (F.mapHomFunctor a b).map_surjective γ
  refine ⟨vcomp β R.cell (Category.id_comp f) (Category.id_comp g), ?_⟩
  rw [← F.mapGlobular_vcomp]
  have hβ' : F.mapGlobular β = γ := hβ
  rw [hβ']
  exact IsCartesianCell.lift_vcomp (F.mapCell R.cell) θ _ _

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

/-- For a lax double functor between equipments with each `F.mapHomFunctor a b` faithful,
`F.mapCell` is injective on every cell type. -/
theorem mapCell_injective (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    {a b c d : D} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d)
    [(F.mapHomFunctor a b).Faithful] :
    Function.Injective (F.mapCell (m := m) (n := n) (f := f) (g := g)) :=
  F.toPrelaxDoubleFunctor.mapCell_injective_of_restriction
    (Restriction.ofIsCartesianCell (IsEquipment.restrictCell f n g)) m

/-- For a lax double functor between equipments with each `F.mapHomFunctor a b` full,
`F.mapCell` is surjective on every cell type. -/
theorem mapCell_surjective (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    {a b c d : D} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d)
    [(F.mapHomFunctor a b).Full] :
    Function.Surjective (F.mapCell (m := m) (n := n) (f := f) (g := g)) :=
  F.toPrelaxDoubleFunctor.mapCell_surjective_of_restriction
    (Restriction.ofIsCartesianCell (IsEquipment.restrictCell f n g)) m

/-- For a lax double functor between equipments with each `F.mapHomFunctor a b` full and faithful,
`F.mapCell` is bijective on every cell type. -/
theorem mapCell_bijective (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    {a b c d : D} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d)
    [(F.mapHomFunctor a b).Full] [(F.mapHomFunctor a b).Faithful] :
    Function.Bijective (F.mapCell (m := m) (n := n) (f := f) (g := g)) :=
  ⟨F.mapCell_injective m n f g, F.mapCell_surjective m n f g⟩

/-- For a lax double functor between equipments, if `F.toFunctor` and each `F.mapHomFunctor a b`
are faithful, then `F.mapLooseArrow` is faithful. -/
theorem faithful_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Faithful] [∀ a b : D, (F.mapHomFunctor a b).Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  refine ⟨fun {X Y φ ψ} h => ?_⟩
  have hl : φ.left = ψ.left := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left h)
  have hr : φ.right = ψ.right := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right h)
  have hc : φ.cell.cast hl hr = ψ.cell := by
    apply F.mapCell_injective X.loose Y.loose ψ.left ψ.right
    rw [PrelaxDoubleFunctor.mapCell_cast]
    exact LooseArrow.cell_cast_eq_of_eq h
  exact LooseArrow.hom_ext hl hr hc

/-- For a lax double functor between equipments, if `F.toFunctor` and each `F.mapHomFunctor a b`
are full, then `F.mapLooseArrow` is full. -/
theorem full_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Full] [∀ a b : D, (F.mapHomFunctor a b).Full] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  refine ⟨fun {X Y} ψ => ?_⟩
  let f : X.src ⟶ Y.src := F.toFunctor.preimage ψ.left
  let g : X.tgt ⟶ Y.tgt := F.toFunctor.preimage ψ.right
  have hf : F.map f = ψ.left := F.toFunctor.map_preimage ψ.left
  have hg : F.map g = ψ.right := F.toFunctor.map_preimage ψ.right
  obtain ⟨α, hα⟩ := F.mapCell_surjective X.loose Y.loose f g (ψ.cell.cast hf.symm hg.symm)
  refine ⟨⟨f, g, α⟩, LooseArrow.hom_ext hf hg ?_⟩
  exact (Cell.cast_eq_iff_heq _ _ hf hg).mpr
    ((congr_arg_heq LooseArrow.Hom.cell
      (PrelaxDoubleFunctor.mapLooseArrow_map F.toPrelaxDoubleFunctor ⟨f, g, α⟩)).trans
      ((heq_of_eq hα).trans (Cell.cast_heq _ _ _)))

/-- For a normal lax double functor between equipments, `F.mapLooseArrow` is faithful iff
`F.toFunctor` and every `F.mapHomFunctor a b` are faithful (Shulman [Sh, Proposition 7.7]). -/
theorem faithful_mapLooseArrow_iff (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.IsNormal] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful ↔
      F.toFunctor.Faithful ∧ ∀ a b : D, (F.mapHomFunctor a b).Faithful :=
  ⟨fun _ => ⟨F.faithful_toFunctor_of_faithful_mapLooseArrow,
      fun a b => F.toPrelaxDoubleFunctor.faithful_mapHomFunctor_of_faithful_mapLooseArrow a b⟩,
    fun ⟨_, _⟩ => F.faithful_mapLooseArrow⟩

/-- For a normal lax double functor between equipments, `F.mapLooseArrow` is full and faithful iff
`F.toFunctor` and every `F.mapHomFunctor a b` are full and faithful
(Shulman [Sh, Proposition 7.7]). -/
theorem full_and_faithful_mapLooseArrow_iff (F : LaxDoubleFunctor D E)
    [IsEquipment D] [IsEquipment E] [F.IsNormal] :
    (F.toPrelaxDoubleFunctor.mapLooseArrow.Full ∧
        F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful) ↔
      (F.toFunctor.Full ∧ F.toFunctor.Faithful) ∧
        ∀ a b : D, (F.mapHomFunctor a b).Full ∧ (F.mapHomFunctor a b).Faithful := by
  constructor
  · rintro ⟨_, _⟩
    have : F.toFunctor.Faithful := F.faithful_toFunctor_of_faithful_mapLooseArrow
    exact ⟨⟨F.full_toFunctor_of_full_mapLooseArrow, inferInstance⟩,
      fun a b => ⟨F.toPrelaxDoubleFunctor.full_mapHomFunctor_of_full_mapLooseArrow a b,
        F.toPrelaxDoubleFunctor.faithful_mapHomFunctor_of_faithful_mapLooseArrow a b⟩⟩
  · rintro ⟨⟨_, _⟩, hhom⟩
    have : ∀ a b : D, (F.mapHomFunctor a b).Full := fun a b => (hhom a b).1
    have : ∀ a b : D, (F.mapHomFunctor a b).Faithful := fun a b => (hhom a b).2
    exact ⟨F.full_mapLooseArrow, F.faithful_mapLooseArrow⟩

end LaxDoubleFunctor

namespace PseudoDoubleFunctor

/-- For a pseudo double functor between equipments, if `F.toFunctor` and each `F.mapHomFunctor a b`
are faithful, then `F.mapLooseArrow` is faithful. -/
theorem faithful_mapLooseArrow (F : PseudoDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Faithful] [∀ a b : D, (F.mapHomFunctor a b).Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
  @LaxDoubleFunctor.faithful_mapLooseArrow _ _ _ _ _ _ F.toLax _ _ ‹_› ‹_›

/-- For a pseudo double functor between equipments, if `F.toFunctor` and each `F.mapHomFunctor a b`
are full, then `F.mapLooseArrow` is full. -/
theorem full_mapLooseArrow (F : PseudoDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Full] [∀ a b : D, (F.mapHomFunctor a b).Full] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
  @LaxDoubleFunctor.full_mapLooseArrow _ _ _ _ _ _ F.toLax _ _ ‹_› ‹_›

/-- For a pseudo double functor between equipments, `F.mapLooseArrow` is faithful iff
`F.toFunctor` and every `F.mapHomFunctor a b` are faithful (Shulman [Sh, Proposition 7.7]). -/
theorem faithful_mapLooseArrow_iff (F : PseudoDoubleFunctor D E)
    [IsEquipment D] [IsEquipment E] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful ↔
      F.toFunctor.Faithful ∧ ∀ a b : D, (F.mapHomFunctor a b).Faithful :=
  F.toLax.faithful_mapLooseArrow_iff

/-- For a pseudo double functor between equipments, `F.mapLooseArrow` is full and faithful iff
`F.toFunctor` and every `F.mapHomFunctor a b` are full and faithful
(Shulman [Sh, Proposition 7.7]). -/
theorem full_and_faithful_mapLooseArrow_iff (F : PseudoDoubleFunctor D E)
    [IsEquipment D] [IsEquipment E] :
    (F.toPrelaxDoubleFunctor.mapLooseArrow.Full ∧
        F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful) ↔
      (F.toFunctor.Full ∧ F.toFunctor.Faithful) ∧
        ∀ a b : D, (F.mapHomFunctor a b).Full ∧ (F.mapHomFunctor a b).Faithful :=
  F.toLax.full_and_faithful_mapLooseArrow_iff

end PseudoDoubleFunctor

end LocalEquivalence

/-! ### Equivalences between equipments in `DblCat` -/

namespace DblCat

open CategoryTheory.Bicategory

section Criterion

variable {D E : DblCat.{u, v, w, x}} [IsEquipment D] [IsEquipment E]
  (F : D ⟶ E) [F.toFunctor.IsEquivalence]
  [∀ a b : D, (F.mapHomFunctor a b).IsEquivalence]

private noncomputable def equipInvObj (Y : LooseArrow.{u, v, w, x} E) :
    LooseArrow.{u, v, w, x} D :=
  let e₀ := F.toFunctor.asEquivalence
  let R := Restriction.ofIsCartesianCell
    (IsEquipment.restrictCell (e₀.counitIso.hom.app Y.src) Y.loose (e₀.counitIso.hom.app Y.tgt))
  let m := (F.mapHomFunctor (e₀.inverse.obj Y.src) (e₀.inverse.obj Y.tgt)).objPreimage R.loose
  ⟨e₀.inverse.obj Y.src, e₀.inverse.obj Y.tgt, m⟩

private noncomputable def equipCounitApp (Y : LooseArrow.{u, v, w, x} E) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.obj (equipInvObj F Y) ≅ Y :=
  let e₀ := F.toFunctor.asEquivalence
  let R := Restriction.ofIsCartesianCell
    (IsEquipment.restrictCell (e₀.counitIso.hom.app Y.src) Y.loose (e₀.counitIso.hom.app Y.tgt))
  let σ := ((F.mapHomFunctor (e₀.inverse.obj Y.src)
    (e₀.inverse.obj Y.tgt)).objObjPreimageIso R.loose).toGlobularIso
  let ρ := R.toCellIso (e₁ := e₀.counitIso.app Y.src) (e₂ := e₀.counitIso.app Y.tgt)
  (σ.trans ρ (Iso.refl_trans _) (Iso.refl_trans _)).toLooseArrowIso

omit [IsEquipment D] in
private theorem equipCounitApp_hom_left (Y : LooseArrow.{u, v, w, x} E) :
    (equipCounitApp F Y).hom.left = F.toFunctor.asEquivalence.counitIso.hom.app Y.src := by
  simp [equipCounitApp]
  rfl

omit [IsEquipment D] in
private theorem equipCounitApp_inv_left (Y : LooseArrow.{u, v, w, x} E) :
    (equipCounitApp F Y).inv.left = F.toFunctor.asEquivalence.counitIso.inv.app Y.src := by
  simp [equipCounitApp]
  rfl

omit [IsEquipment D] in
private theorem equipCounitApp_hom_right (Y : LooseArrow.{u, v, w, x} E) :
    (equipCounitApp F Y).hom.right = F.toFunctor.asEquivalence.counitIso.hom.app Y.tgt := by
  simp [equipCounitApp]
  rfl

omit [IsEquipment D] in
private theorem equipCounitApp_inv_right (Y : LooseArrow.{u, v, w, x} E) :
    (equipCounitApp F Y).inv.right = F.toFunctor.asEquivalence.counitIso.inv.app Y.tgt := by
  simp [equipCounitApp]
  rfl

private noncomputable def equipInvFunctor :
    LooseArrow.{u, v, w, x} E ⥤ LooseArrow.{u, v, w, x} D :=
  letI : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.full_mapLooseArrow
  letI : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.faithful_mapLooseArrow
  let ff := Functor.FullyFaithful.ofFullyFaithful F.toPrelaxDoubleFunctor.mapLooseArrow
  { obj := equipInvObj F
    map {Y Z} ψ := ff.preimage ((equipCounitApp F Y).hom ≫ ψ ≫ (equipCounitApp F Z).inv)
    map_id Y := ff.map_injective (by simp [-PrelaxDoubleFunctor.mapLooseArrow_map])
    map_comp ψ χ := ff.map_injective (by simp [-PrelaxDoubleFunctor.mapLooseArrow_map]) }

private theorem equipInvFunctor_map_left {Y Z : LooseArrow.{u, v, w, x} E} (ψ : Y ⟶ Z) :
    ((equipInvFunctor F).map ψ).left = F.toFunctor.asEquivalence.inverse.map ψ.left := by
  let : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.full_mapLooseArrow
  let : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.faithful_mapLooseArrow
  let ff := Functor.FullyFaithful.ofFullyFaithful F.toPrelaxDoubleFunctor.mapLooseArrow
  refine F.toFunctor.map_injective ?_
  have hmap : F.map ((equipInvFunctor F).map ψ).left =
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipInvFunctor F).map ψ)).left := rfl
  have hpre : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipInvFunctor F).map ψ) =
      (equipCounitApp F Y).hom ≫ ψ ≫ (equipCounitApp F Z).inv := by
    dsimp only [equipInvFunctor]
    exact ff.map_preimage _
  rw [hmap, hpre, LooseArrow.comp_left, LooseArrow.comp_left, equipCounitApp_hom_left,
    equipCounitApp_inv_left]
  exact (Functor.fun_inv_map F.toFunctor Y.src Z.src ψ.left).symm

private theorem equipInvFunctor_map_right {Y Z : LooseArrow.{u, v, w, x} E} (ψ : Y ⟶ Z) :
    ((equipInvFunctor F).map ψ).right = F.toFunctor.asEquivalence.inverse.map ψ.right := by
  let : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.full_mapLooseArrow
  let : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.faithful_mapLooseArrow
  let ff := Functor.FullyFaithful.ofFullyFaithful F.toPrelaxDoubleFunctor.mapLooseArrow
  refine F.toFunctor.map_injective ?_
  have hmap : F.map ((equipInvFunctor F).map ψ).right =
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipInvFunctor F).map ψ)).right := rfl
  have hpre : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((equipInvFunctor F).map ψ) =
      (equipCounitApp F Y).hom ≫ ψ ≫ (equipCounitApp F Z).inv := by
    dsimp only [equipInvFunctor]
    exact ff.map_preimage _
  rw [hmap, hpre, LooseArrow.comp_right, LooseArrow.comp_right, equipCounitApp_hom_right,
    equipCounitApp_inv_right]
  exact (Functor.fun_inv_map F.toFunctor Y.tgt Z.tgt ψ.right).symm

private theorem equipInvFunctor_comp_src :
    equipInvFunctor F ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ F.toFunctor.asEquivalence.inverse :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ => heq_of_eq (equipInvFunctor_map_left F ψ)

private theorem equipInvFunctor_comp_tgt :
    equipInvFunctor F ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ F.toFunctor.asEquivalence.inverse :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ => heq_of_eq (equipInvFunctor_map_right F ψ)

private noncomputable def equipLooseArrowEquiv :
    LooseArrow.{u, v, w, x} D ≌ LooseArrow.{u, v, w, x} E :=
  letI : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.full_mapLooseArrow
  letI : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.faithful_mapLooseArrow
  let ff := Functor.FullyFaithful.ofFullyFaithful F.toPrelaxDoubleFunctor.mapLooseArrow
  { functor := F.toPrelaxDoubleFunctor.mapLooseArrow
    inverse := equipInvFunctor F
    unitIso := NatIso.ofComponents
      (fun X => ff.preimageIso
        (equipCounitApp F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X)).symm)
      (fun {X₁ X₂} φ => ff.map_injective
        (by simp [-PrelaxDoubleFunctor.mapLooseArrow_map, equipInvFunctor]))
    counitIso := NatIso.ofComponents (equipCounitApp F)
      (fun {Y Z} ψ => by simp [-PrelaxDoubleFunctor.mapLooseArrow_map, equipInvFunctor])
    functor_unitIso_comp X :=
      (congrArg (· ≫ (equipCounitApp F _).hom)
        (ff.map_preimage
          (equipCounitApp F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X)).inv)).trans
        (Iso.inv_hom_id _) }

private theorem equipLooseArrowEquiv_counitIso_hom_app (Y : LooseArrow.{u, v, w, x} E) :
    (equipLooseArrowEquiv F).counitIso.hom.app Y = (equipCounitApp F Y).hom :=
  rfl

/-- Compatible equivalences on tight categories and loose-arrow categories constructed from a
pseudo double functor `F` between equipments whose tight functor and globular hom-functors are
equivalences. -/
noncomputable def compatibleEquivalencesOfEquipments : CompatibleEquivalences F :=
  CompatibleEquivalences.ofCounit F.toFunctor.asEquivalence (equipLooseArrowEquiv F)
    rfl rfl (equipInvFunctor_comp_src F) (equipInvFunctor_comp_tgt F)
    (fun Y => heq_of_eq ((congrArg LooseArrow.Hom.left
      (equipLooseArrowEquiv_counitIso_hom_app F Y)).trans (equipCounitApp_hom_left F Y)))
    (fun Y => heq_of_eq ((congrArg LooseArrow.Hom.right
      (equipLooseArrowEquiv_counitIso_hom_app F Y)).trans (equipCounitApp_hom_right F Y)))

/-- A pseudo double functor between equipments whose tight functor and globular hom-functors are
equivalences upgrades to an equivalence in `DblCat` (Shulman [Sh, Corollary 7.9]). -/
noncomputable def equivalenceOfEquipments : Bicategory.Equivalence D E :=
  (compatibleEquivalencesOfEquipments F).toEquivalence

@[simp]
theorem equivalenceOfEquipments_hom : (equivalenceOfEquipments F).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

end Criterion

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
iff `F.toFunctor` is an equivalence of categories and each globular hom-functor
`F.mapHomFunctor a b` is an equivalence of categories (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧ ∀ a b : D, (F.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    have : e.hom.toFunctor.IsEquivalence := e.toTight.isEquivalence_functor
    have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
      e.toLooseArrow.isEquivalence_functor
    exact ⟨inferInstance, fun a b =>
      e.hom.toPrelaxDoubleFunctor.isEquivalence_mapHomFunctor_of_isEquivalence
        (fun i => HasCompanions.nonempty_companion i.hom) a b⟩
  · rintro ⟨_, _⟩
    exact ⟨equivalenceOfEquipments F, equivalenceOfEquipments_hom F⟩

end DblCat

/-! ### Equivalences in `EquipCat` -/

namespace EquipCat

open CategoryTheory.Bicategory

/-- Equivalences in `EquipCat` are canonically in bijection with equivalences in `DblCat`. -/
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
  left_inv _ := Bicategory.Equivalence.ext rfl rfl HEq.rfl HEq.rfl
  right_inv _ := Bicategory.Equivalence.ext rfl rfl HEq.rfl HEq.rfl

@[simp]
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv :=
  (rfl)

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is part of an equivalence in `EquipCat` iff
`F.toFunctor` is an equivalence of categories and each globular hom-functor `F.mapHomFunctor a b`
is an equivalence of categories (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧ ∀ a b : D, (F.mapHomFunctor a b).IsEquivalence := by
  rw [← DblCat.exists_equivalence_hom_eq_iff_of_isEquipment (D := D.toDblCat) (E := E.toDblCat) F]
  exact ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
    fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩

end EquipCat

end TauCeti
