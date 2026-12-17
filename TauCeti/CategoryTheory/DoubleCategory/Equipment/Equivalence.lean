/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence

/-!
# Equivalences of equipments and transfer of the equipment property

Being an equipment is not invariant under equivalence in `DblCat` without an additional condition
on tight isomorphisms: an equivalence need not supply loose arrows between distinct isomorphic
objects. Once every tight isomorphism in `D` has a companion, any normal lax double functor
`E ⥤ D` whose tight functor is full and essentially surjective (in particular, the inverse functor
of an equivalence `D ≌ E`) transfers `IsEquipment` from `E` to `D`.

Moreover, a pseudo double functor `F : D ⟶ E` between equipments induces equivalences on globular
hom-categories `LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` iff `F.mapLooseArrow` is an
equivalence (provided `F.toFunctor` is already an equivalence). Combining this with the unpacked
characterization of equivalences in `DblCat` yields Shulman's theorem: between equipments, a
pseudo double functor is part of an equivalence in `DblCat` (equivalently `EquipCat`) iff its
tight functor and every globular hom-category functor are equivalences.

## Main declarations

* `TauCeti.LaxDoubleFunctor.hasCompanions_of_full_essSurj`,
  `TauCeti.LaxDoubleFunctor.hasConjoints_of_full_essSurj`, and
  `TauCeti.LaxDoubleFunctor.isEquipment_of_full_essSurj`: transfer of companions, conjoints, and
  `IsEquipment` along normal lax double functors that are full and essentially surjective on tight
  objects, given companions of tight isomorphisms.
* `CategoryTheory.Bicategory.Equivalence.isEquipment_of_target`: specialization of the transfer of
  `IsEquipment` to equivalences in `DblCat`.
* `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapHomFunctor` and
  `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`: an equivalence on
  `LooseArrow` induces equivalences on globular hom-categories when the domain is an equipment.
* `TauCeti.LaxDoubleFunctor.faithful_mapLooseArrow_iff`,
  `TauCeti.LaxDoubleFunctor.full_mapLooseArrow_iff`,
  `TauCeti.PrelaxDoubleFunctor.essSurj_mapLooseArrow_iff`, and
  `TauCeti.LaxDoubleFunctor.isEquivalence_mapLooseArrow_iff`: `F.mapLooseArrow` is faithful, full,
  essentially surjective, or an equivalence iff the corresponding local property holds on all
  globular hom-categories.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom`: Shulman's
  characterization of equivalences between equipments.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5, 7.7, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

open TauCeti CategoryTheory CategoryTheory.Bicategory PseudoDoubleCategoryStruct

/-! ### Transfer of companions, conjoints, and `IsEquipment` -/

namespace TauCeti.LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A normal lax double functor whose tight functor is full and essentially surjective transfers
companions from `E` to `D`, provided every tight isomorphism in `D` has a companion. -/
theorem hasCompanions_of_full_essSurj (G : LaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [HasCompanions E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) : HasCompanions D where
  nonempty_companion {a b} f := by
    let ia := G.toFunctor.objObjPreimageIso a
    let ib := G.toFunctor.objObjPreimageIso b
    let g : G.toFunctor.objPreimage a ⟶ G.toFunctor.objPreimage b :=
      G.toFunctor.preimage (ia.hom ≫ f ≫ ib.inv)
    have hfac : (ia.inv ≫ G.map g) ≫ ib.hom = f := by
      simp [g]
    obtain ⟨C₁⟩ := hiso ia.inv
    obtain ⟨Cg⟩ := HasCompanions.nonempty_companion g
    obtain ⟨C₂⟩ := hiso ib.hom
    exact ⟨((C₁.comp (G.mapCompanion Cg)).comp C₂).cast hfac⟩

/-- A normal lax double functor whose tight functor is full and essentially surjective transfers
conjoints from `E` to `D`, provided every tight isomorphism in `D` has a conjoint. -/
theorem hasConjoints_of_full_essSurj (G : LaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [HasConjoints E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Conjoint f)) : HasConjoints D where
  nonempty_conjoint {a b} f := by
    let ia := G.toFunctor.objObjPreimageIso a
    let ib := G.toFunctor.objObjPreimageIso b
    let g : G.toFunctor.objPreimage a ⟶ G.toFunctor.objPreimage b :=
      G.toFunctor.preimage (ia.hom ≫ f ≫ ib.inv)
    have hfac : (ia.inv ≫ G.map g) ≫ ib.hom = f := by
      simp [g]
    obtain ⟨K₁⟩ := hiso ia.inv
    obtain ⟨Kg⟩ := HasConjoints.nonempty_conjoint g
    obtain ⟨K₂⟩ := hiso ib.hom
    exact ⟨((K₁.comp (G.mapConjoint Kg)).comp K₂).cast hfac⟩

/-- A normal lax double functor whose tight functor is full and essentially surjective transfers
`IsEquipment` from `E` to `D`, provided every tight isomorphism in `D` has a companion. -/
theorem isEquipment_of_full_essSurj (G : LaxDoubleFunctor E D) [G.IsNormal]
    [G.toFunctor.Full] [G.toFunctor.EssSurj] [IsEquipment E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) : IsEquipment D :=
  have : HasCompanions D := G.hasCompanions_of_full_essSurj hiso
  have : HasConjoints D := G.hasConjoints_of_full_essSurj fun f _ =>
    let ⟨C⟩ := hiso (inv f)
    ⟨C.toConjointInv (asIso f).symm⟩
  IsEquipment.of_hasCompanions_hasConjoints

end TauCeti.LaxDoubleFunctor

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and every tight isomorphism of
`D` admits a companion, then `D` is an equipment (Shulman [Sh, Proposition 6.8 / §7]). -/
theorem isEquipment_of_target {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [IsEquipment E] (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) :
    IsEquipment D := by
  have : e.inv.toLax.toFunctor.IsEquivalence := by
    rw [PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor]
    exact inferInstanceAs e.toTight.inverse.IsEquivalence
  exact e.inv.toLax.isEquipment_of_full_essSurj hiso

end CategoryTheory.Bicategory.Equivalence

/-! ### Local hom-category equivalences from loose-arrow equivalences -/

namespace TauCeti.PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Faithfulness of `F.mapLooseArrow` implies faithfulness on every globular hom-category. -/
theorem faithful_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.mapLooseArrow.Faithful]
    (a b : D) : (F.mapHomFunctor a b).Faithful where
  map_injective {m n α β} h := by
    have hmap : F.mapLooseArrow.map (⟨𝟙 a, 𝟙 b, α⟩ :
        (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, n⟩) =
        F.mapLooseArrow.map ⟨𝟙 a, 𝟙 b, β⟩ := by
      refine LooseArrow.Hom.ext' rfl rfl ?_
      have h' : F.mapGlobular α = F.mapGlobular β := h
      have hcell : F.mapCell α = F.mapCell β := by
        rw [F.mapCell_globular α, F.mapCell_globular β, h']
      exact heq_of_eq hcell
    have heq := F.mapLooseArrow.map_injective hmap
    simpa using LooseArrow.cell_cast_eq_of_eq heq

/-- Fullness of `F.mapLooseArrow` (with faithfulness on tight morphisms) implies fullness on
every globular hom-category. -/
theorem full_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.toFunctor.Faithful]
    [F.mapLooseArrow.Full] (a b : D) : (F.mapHomFunctor a b).Full where
  map_surjective {m n} β := by
    let ψ : F.mapLooseArrow.obj ⟨a, b, m⟩ ⟶ F.mapLooseArrow.obj ⟨a, b, n⟩ :=
      ⟨F.map (𝟙 a), F.map (𝟙 b), β.cast (F.map_id a).symm (F.map_id b).symm⟩
    let φ := F.mapLooseArrow.preimage ψ
    have hφ : F.mapLooseArrow.map φ = ψ := F.mapLooseArrow.map_preimage ψ
    have hl : φ.left = 𝟙 a := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left hφ)
    have hr : φ.right = 𝟙 b := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right hφ)
    refine ⟨φ.cell.cast hl hr, ?_⟩
    rw [mapHomFunctor_map, mapGlobular_def, F.mapCell_cast, Cell.cast_cast]
    exact eq_of_heq ((Cell.cast_heq _ _ _).trans <|
      ((Cell.cast_eq_iff_heq _ _ _ _).mp (LooseArrow.cell_cast_eq_of_eq hφ)).trans
        (Cell.cast_heq _ _ _))

/-- Essential surjectivity of `F.mapLooseArrow` (with an equipment structure on `D` and full
faithfulness on tight morphisms) implies essential surjectivity on every globular hom-category
(Shulman [Sh, Proposition 7.5]). -/
theorem essSurj_mapHomFunctor (F : PrelaxDoubleFunctor D E) [IsEquipment D] [F.toFunctor.Full]
    [F.toFunctor.Faithful] [F.mapLooseArrow.EssSurj] (a b : D) : (F.mapHomFunctor a b).EssSurj where
  mem_essImage n := by
    let X := F.mapLooseArrow.objPreimage ⟨F.obj a, F.obj b, n⟩
    let ψ : F.mapLooseArrow.obj X ≅ ⟨F.obj a, F.obj b, n⟩ :=
      F.mapLooseArrow.objObjPreimageIso ⟨F.obj a, F.obj b, n⟩
    let u : F.obj X.src ≅ F.obj a := (PseudoDoubleCategory.src E).mapIso ψ
    let v : F.obj X.tgt ≅ F.obj b := (PseudoDoubleCategory.tgt E).mapIso ψ
    let f : X.src ≅ a := F.toFunctor.preimageIso u
    let g : X.tgt ≅ b := F.toFunctor.preimageIso v
    let R := Restriction.ofIsCartesianCell (IsEquipment.restrictCell f.symm.hom X.loose g.symm.hom)
    have hf : F.toFunctor.mapIso f.symm ≪≫ u = Iso.refl (F.obj a) := by
      ext
      simp [f]
    have hg : F.toFunctor.mapIso g.symm ≪≫ v = Iso.refl (F.obj b) := by
      ext
      simp [g]
    exact ⟨R.loose, ⟨GlobularIso.toIso ((F.mapCellIso R.toCellIso).trans
      (LooseArrow.isoToCellIso ψ) hf hg)⟩⟩

/-- When `D` is an equipment and `F` is an equivalence on tight categories and loose-arrow
categories, `F.mapHomFunctor a b` is an equivalence on every globular hom-category. -/
theorem isEquivalence_mapHomFunctor (F : PrelaxDoubleFunctor D E) [IsEquipment D]
    [F.toFunctor.Full] [F.toFunctor.Faithful] [F.mapLooseArrow.IsEquivalence] (a b : D) :
    (F.mapHomFunctor a b).IsEquivalence :=
  let _ := F.faithful_mapHomFunctor a b
  let _ := F.full_mapHomFunctor a b
  let _ := F.essSurj_mapHomFunctor a b
  {}

end TauCeti.PrelaxDoubleFunctor

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

/-- An equivalence `e : D ≌ E` in `DblCat` out of an equipment `D` induces an equivalence on
every globular hom-category `LooseHom a b ⥤ LooseHom (e.hom.obj a) (e.hom.obj b)`. -/
theorem isEquivalence_mapHomFunctor {D E : DblCat.{u, v, w, x}} [IsEquipment D]
    (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  have : e.hom.toFunctor.IsEquivalence := inferInstanceAs e.toTight.functor.IsEquivalence
  have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
    inferInstanceAs e.toLooseArrow.functor.IsEquivalence
  e.hom.toPrelaxDoubleFunctor.isEquivalence_mapHomFunctor a b

end CategoryTheory.Bicategory.Equivalence

/-! ### Loose-arrow faithfulness, fullness, and essential surjectivity from local data -/

namespace TauCeti.PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

private noncomputable def liftLooseArrowLoose (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    {a b : D} [(F.mapHomFunctor a b).EssSurj] {x y : E}
    (ea : F.obj a ≅ x) (eb : F.obj b ≅ y) (q : Loose x y) : Loose a b :=
  (F.mapHomFunctor a b).objPreimage (IsEquipment.restrict ea.hom q eb.hom)

private noncomputable def liftLooseArrowIso (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    {a b : D} [(F.mapHomFunctor a b).EssSurj] {x y : E}
    (ea : F.obj a ≅ x) (eb : F.obj b ≅ y) (q : Loose x y) :
    F.mapLooseArrow.obj ⟨a, b, F.liftLooseArrowLoose ea eb q⟩ ≅ ⟨x, y, q⟩ :=
  let R := Restriction.ofIsCartesianCell (IsEquipment.restrictCell ea.hom q eb.hom)
  let θ := (F.mapHomFunctor a b).objObjPreimageIso R.loose
  (θ.toGlobularIso.trans R.toCellIso (Iso.refl_trans ea) (Iso.refl_trans eb)).toLooseArrowIso

private theorem liftLooseArrowIso_hom_left (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    {a b : D} [(F.mapHomFunctor a b).EssSurj] {x y : E}
    (ea : F.obj a ≅ x) (eb : F.obj b ≅ y) (q : Loose x y) :
    (F.liftLooseArrowIso ea eb q).hom.left = ea.hom :=
  CellIso.toLooseArrowIso_hom_left _

private theorem liftLooseArrowIso_hom_right (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    {a b : D} [(F.mapHomFunctor a b).EssSurj] {x y : E}
    (ea : F.obj a ≅ x) (eb : F.obj b ≅ y) (q : Loose x y) :
    (F.liftLooseArrowIso ea eb q).hom.right = eb.hom :=
  CellIso.toLooseArrowIso_hom_right _

private theorem liftLooseArrowIso_inv_left (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    {a b : D} [(F.mapHomFunctor a b).EssSurj] {x y : E}
    (ea : F.obj a ≅ x) (eb : F.obj b ≅ y) (q : Loose x y) :
    (F.liftLooseArrowIso ea eb q).inv.left = ea.inv :=
  CellIso.toLooseArrowIso_inv_left _

private theorem liftLooseArrowIso_inv_right (F : PrelaxDoubleFunctor D E) [IsEquipment E]
    {a b : D} [(F.mapHomFunctor a b).EssSurj] {x y : E}
    (ea : F.obj a ≅ x) (eb : F.obj b ≅ y) (q : Loose x y) :
    (F.liftLooseArrowIso ea eb q).inv.right = eb.inv :=
  CellIso.toLooseArrowIso_inv_right _

/-- If `E` is an equipment, `F.toFunctor` is essentially surjective, and every globular
hom-category functor `F.mapHomFunctor a b` is essentially surjective, then `F.mapLooseArrow` is
essentially surjective (Shulman [Sh, Proposition 7.5]). -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E) [IsEquipment E] [F.toFunctor.EssSurj]
    [∀ a b : D, (F.mapHomFunctor a b).EssSurj] : F.mapLooseArrow.EssSurj where
  mem_essImage Y :=
    ⟨⟨F.toFunctor.objPreimage Y.src, F.toFunctor.objPreimage Y.tgt,
        F.liftLooseArrowLoose (F.toFunctor.objObjPreimageIso Y.src)
          (F.toFunctor.objObjPreimageIso Y.tgt) Y.loose⟩,
      ⟨F.liftLooseArrowIso (F.toFunctor.objObjPreimageIso Y.src)
        (F.toFunctor.objObjPreimageIso Y.tgt) Y.loose⟩⟩

/-- When `D` and `E` are equipments and `F.toFunctor` is an equivalence, `F.mapLooseArrow` is
essentially surjective iff every globular hom-category functor is essentially surjective. -/
theorem essSurj_mapLooseArrow_iff (F : PrelaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.IsEquivalence] :
    F.mapLooseArrow.EssSurj ↔ ∀ a b : D, (F.mapHomFunctor a b).EssSurj :=
  ⟨fun _ a b => F.essSurj_mapHomFunctor a b, fun h => let _ := h; F.essSurj_mapLooseArrow⟩

end TauCeti.PrelaxDoubleFunctor

namespace TauCeti.LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax double functor between equipments whose tight functor and globular hom-category functors
are faithful induces a faithful functor `F.toPrelaxDoubleFunctor.mapLooseArrow`
(Shulman [Sh, Proposition 7.7]). -/
theorem faithful_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Faithful] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful where
  map_injective {X Y φ₁ φ₂} h := by
    have hl : φ₁.left = φ₂.left := F.toFunctor.map_injective (congrArg LooseArrow.Hom.left h)
    have hr : φ₁.right = φ₂.right := F.toFunctor.map_injective (congrArg LooseArrow.Hom.right h)
    let c₂ : Cell X.loose Y.loose φ₁.left φ₁.right := φ₂.cell.cast hl.symm hr.symm
    have hc : F.mapCell φ₁.cell = F.mapCell c₂ := by
      have hcast := (Cell.cast_eq_iff_heq _ _ _ _).mp (LooseArrow.cell_cast_eq_of_eq h)
      have hc₂ : F.mapCell φ₂.cell ≍ F.mapCell c₂ := by
        have hc₂_eq : F.mapCell c₂ = (F.mapCell φ₂.cell).cast (congrArg F.map hl.symm)
            (congrArg F.map hr.symm) :=
          F.toPrelaxDoubleFunctor.mapCell_cast _ _ _
        rw [hc₂_eq]
        exact (Cell.cast_heq _ _ _).symm
      exact eq_of_heq (hcast.trans hc₂)
    let ρ := IsEquipment.restrictCell φ₁.left Y.loose φ₁.right
    let α₁ : Globular X.loose (IsEquipment.restrict φ₁.left Y.loose φ₁.right) :=
      IsCartesianCell.lift ρ φ₁.cell (Category.id_comp _) (Category.id_comp _)
    let α₂ : Globular X.loose (IsEquipment.restrict φ₁.left Y.loose φ₁.right) :=
      IsCartesianCell.lift ρ c₂ (Category.id_comp _) (Category.id_comp _)
    have h₁ : vcomp α₁ ρ (Category.id_comp _) (Category.id_comp _) = φ₁.cell :=
      IsCartesianCell.lift_vcomp ρ φ₁.cell (Category.id_comp _) (Category.id_comp _)
    have h₂ : vcomp α₂ ρ (Category.id_comp _) (Category.id_comp _) = c₂ :=
      IsCartesianCell.lift_vcomp ρ c₂ (Category.id_comp _) (Category.id_comp _)
    have hcomp :
        vcomp (F.toPrelaxDoubleFunctor.mapGlobular α₁) (F.mapCell ρ)
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (F.toPrelaxDoubleFunctor.mapGlobular α₂) (F.mapCell ρ)
            (Category.id_comp _) (Category.id_comp _) := by
      rw [PrelaxDoubleFunctor.mapGlobular_vcomp, PrelaxDoubleFunctor.mapGlobular_vcomp]
      exact (congrArg F.mapCell h₁).trans (hc.trans (congrArg F.mapCell h₂).symm)
    have hglob : F.toPrelaxDoubleFunctor.mapGlobular α₁ = F.toPrelaxDoubleFunctor.mapGlobular α₂ :=
      IsCartesianCell.vcomp_ext (F.mapCell ρ) (Category.id_comp _) (Category.id_comp _) hcomp
    have hα : α₁ = α₂ := (F.toPrelaxDoubleFunctor.mapHomFunctor X.src X.tgt).map_injective hglob
    have hcell : φ₁.cell = c₂ := by
      rw [← h₁, ← h₂, hα]
    exact LooseArrow.Hom.ext hl hr (by rw [hcell]; simp [c₂])

/-- A lax double functor between equipments with faithful tight functor is faithful on
`mapLooseArrow` iff it is faithful on every globular hom-category. -/
theorem faithful_mapLooseArrow_iff (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful ↔
      ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful :=
  ⟨fun _ a b => F.toPrelaxDoubleFunctor.faithful_mapHomFunctor a b,
    fun h => let _ := h; F.faithful_mapLooseArrow⟩

/-- A lax double functor between equipments whose tight functor and globular hom-category functors
are full induces a full functor `F.toPrelaxDoubleFunctor.mapLooseArrow`
(Shulman [Sh, Proposition 7.7]). -/
theorem full_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Full] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full where
  map_surjective {X Y} ψ := by
    let f := F.toFunctor.preimage ψ.left
    let g := F.toFunctor.preimage ψ.right
    have hf : F.map f = ψ.left := F.toFunctor.map_preimage ψ.left
    have hg : F.map g = ψ.right := F.toFunctor.map_preimage ψ.right
    let ρ := IsEquipment.restrictCell f Y.loose g
    let γ : Globular (F.mapLoose X.loose) (F.mapLoose (IsEquipment.restrict f Y.loose g)) :=
      IsCartesianCell.lift (F.mapCell ρ) (ψ.cell.cast hf.symm hg.symm)
        (Category.id_comp _) (Category.id_comp _)
    let α' := (F.toPrelaxDoubleFunctor.mapHomFunctor X.src X.tgt).preimage γ
    have hα' : F.toPrelaxDoubleFunctor.mapGlobular α' = γ :=
      (F.toPrelaxDoubleFunctor.mapHomFunctor X.src X.tgt).map_preimage γ
    refine ⟨⟨f, g, vcomp α' ρ (Category.id_comp f) (Category.id_comp g)⟩,
      LooseArrow.Hom.ext' hf hg ?_⟩
    have hmap : F.toPrelaxDoubleFunctor.mapCell
        (vcomp α' ρ (Category.id_comp f) (Category.id_comp g)) =
        ψ.cell.cast hf.symm hg.symm := by
      rw [← PrelaxDoubleFunctor.mapGlobular_vcomp, hα']
      exact IsCartesianCell.lift_vcomp (F.mapCell ρ) (ψ.cell.cast hf.symm hg.symm)
        (Category.id_comp _) (Category.id_comp _)
    exact (heq_of_eq hmap).trans (Cell.cast_heq ψ.cell hf.symm hg.symm)

/-- A lax double functor between equipments with fully faithful tight functor is full on
`mapLooseArrow` iff it is full on every globular hom-category. -/
theorem full_mapLooseArrow_iff (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.Full] [F.toFunctor.Faithful] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full ↔
      ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full :=
  ⟨fun _ a b => F.toPrelaxDoubleFunctor.full_mapHomFunctor a b,
    fun h => let _ := h; F.full_mapLooseArrow⟩

/-- A lax double functor between equipments whose tight functor and globular hom-category functors
are equivalences induces an equivalence `F.toPrelaxDoubleFunctor.mapLooseArrow`. -/
theorem isEquivalence_mapLooseArrow (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.IsEquivalence]
    [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := F.faithful_mapLooseArrow
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := F.full_mapLooseArrow
  have : F.toPrelaxDoubleFunctor.mapLooseArrow.EssSurj :=
    F.toPrelaxDoubleFunctor.essSurj_mapLooseArrow
  {}

/-- A lax double functor between equipments whose tight functor is an equivalence induces an
equivalence on `LooseArrow` iff it induces an equivalence on every globular hom-category. -/
theorem isEquivalence_mapLooseArrow_iff (F : LaxDoubleFunctor D E) [IsEquipment D] [IsEquipment E]
    [F.toFunctor.IsEquivalence] :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence ↔
      ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨fun _ a b => F.toPrelaxDoubleFunctor.isEquivalence_mapHomFunctor a b,
    fun h => let _ := h; F.isEquivalence_mapLooseArrow⟩

end TauCeti.LaxDoubleFunctor

/-! ### Shulman's characterization of equivalences between equipments -/

namespace TauCeti.DblCat

section OfHomEquivalences

variable {D E : DblCat.{u, v, w, x}} [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
  [F.toFunctor.IsEquivalence] [∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence]

private theorem full_mapLooseArrow_of_hom : F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : F.toLax.toFunctor.IsEquivalence := inferInstanceAs F.toFunctor.IsEquivalence
  have : ∀ a b : D, (F.toLax.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
    fun a b => inferInstanceAs (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence
  exact F.toLax.full_mapLooseArrow

private theorem faithful_mapLooseArrow_of_hom :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : F.toLax.toFunctor.IsEquivalence := inferInstanceAs F.toFunctor.IsEquivalence
  have : ∀ a b : D, (F.toLax.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
    fun a b => inferInstanceAs (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence
  exact F.toLax.faithful_mapLooseArrow

private noncomputable def looseArrowCounitIso (Y : LooseArrow E) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.obj
        ⟨F.toFunctor.asEquivalence.inverse.obj Y.src,
          F.toFunctor.asEquivalence.inverse.obj Y.tgt,
          F.toPrelaxDoubleFunctor.liftLooseArrowLoose
            (F.toFunctor.asEquivalence.counitIso.app Y.src)
            (F.toFunctor.asEquivalence.counitIso.app Y.tgt) Y.loose⟩ ≅ Y :=
  F.toPrelaxDoubleFunctor.liftLooseArrowIso
    (F.toFunctor.asEquivalence.counitIso.app Y.src)
    (F.toFunctor.asEquivalence.counitIso.app Y.tgt) Y.loose

private noncomputable def looseArrowInverse : LooseArrow E ⥤ LooseArrow D :=
  letI := full_mapLooseArrow_of_hom F
  letI := faithful_mapLooseArrow_of_hom F
  { obj := fun Y =>
      ⟨F.toFunctor.asEquivalence.inverse.obj Y.src,
        F.toFunctor.asEquivalence.inverse.obj Y.tgt,
        F.toPrelaxDoubleFunctor.liftLooseArrowLoose
          (F.toFunctor.asEquivalence.counitIso.app Y.src)
          (F.toFunctor.asEquivalence.counitIso.app Y.tgt) Y.loose⟩
    map := fun {Y₁ Y₂} ψ =>
      F.toPrelaxDoubleFunctor.mapLooseArrow.preimage
        ((looseArrowCounitIso F Y₁).hom ≫ ψ ≫ (looseArrowCounitIso F Y₂).inv)
    map_id := fun Y => F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective (by
      rw [Functor.map_preimage, CategoryTheory.Functor.map_id]
      simp)
    map_comp := fun ψ₁ ψ₂ => F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
      simp) }

private theorem mapLooseArrow_map_looseArrowInverse {Y₁ Y₂ : LooseArrow E} (ψ : Y₁ ⟶ Y₂) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.map ((looseArrowInverse F).map ψ) =
      (looseArrowCounitIso F Y₁).hom ≫ ψ ≫ (looseArrowCounitIso F Y₂).inv := by
  have := full_mapLooseArrow_of_hom F
  dsimp only [looseArrowInverse]
  exact F.toPrelaxDoubleFunctor.mapLooseArrow.map_preimage _

private theorem looseArrowInverse_comp_src :
    looseArrowInverse F ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ F.toFunctor.asEquivalence.inverse := by
  refine CategoryTheory.Functor.hext
    (fun _ => by
      dsimp only [Functor.comp_obj, PseudoDoubleCategory.src_obj, looseArrowInverse]
      rfl)
    fun {Y₁ Y₂} ψ => heq_of_eq <| F.toFunctor.map_injective ?_
  have hleft := congrArg LooseArrow.Hom.left (mapLooseArrow_map_looseArrowInverse F ψ)
  have hfun : F.toFunctor.map (F.toFunctor.asEquivalence.inverse.map ψ.left) =
      F.toFunctor.asEquivalence.counitIso.hom.app Y₁.src ≫ ψ.left ≫
        F.toFunctor.asEquivalence.counitIso.inv.app Y₂.src :=
    F.toFunctor.fun_inv_map Y₁.src Y₂.src ψ.left
  simp only [PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_left, looseArrowCounitIso,
    PrelaxDoubleFunctor.liftLooseArrowIso_hom_left,
    PrelaxDoubleFunctor.liftLooseArrowIso_inv_left] at hleft
  exact hleft.trans hfun.symm

private theorem looseArrowInverse_comp_tgt :
    looseArrowInverse F ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ F.toFunctor.asEquivalence.inverse := by
  refine CategoryTheory.Functor.hext
    (fun _ => by
      dsimp only [Functor.comp_obj, PseudoDoubleCategory.tgt_obj, looseArrowInverse]
      rfl)
    fun {Y₁ Y₂} ψ => heq_of_eq <| F.toFunctor.map_injective ?_
  have hright := congrArg LooseArrow.Hom.right (mapLooseArrow_map_looseArrowInverse F ψ)
  have hfun : F.toFunctor.map (F.toFunctor.asEquivalence.inverse.map ψ.right) =
      F.toFunctor.asEquivalence.counitIso.hom.app Y₁.tgt ≫ ψ.right ≫
        F.toFunctor.asEquivalence.counitIso.inv.app Y₂.tgt :=
    F.toFunctor.fun_inv_map Y₁.tgt Y₂.tgt ψ.right
  simp only [PrelaxDoubleFunctor.mapLooseArrow_map, LooseArrow.comp_right, looseArrowCounitIso,
    PrelaxDoubleFunctor.liftLooseArrowIso_hom_right,
    PrelaxDoubleFunctor.liftLooseArrowIso_inv_right] at hright
  exact hright.trans hfun.symm

private noncomputable def looseArrowEquivalenceOfHom : LooseArrow D ≌ LooseArrow E :=
  letI := full_mapLooseArrow_of_hom F
  letI := faithful_mapLooseArrow_of_hom F
  { functor := F.toPrelaxDoubleFunctor.mapLooseArrow
    inverse := looseArrowInverse F
    unitIso := NatIso.ofComponents
      (fun X => (F.toPrelaxDoubleFunctor.mapLooseArrow.preimageIso
        (looseArrowCounitIso F (F.toPrelaxDoubleFunctor.mapLooseArrow.obj X))).symm)
      (fun φ => F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective (by
        rw [Functor.id_map, Functor.comp_map, Functor.map_comp, Functor.map_comp,
          mapLooseArrow_map_looseArrowInverse]
        dsimp only [Functor.comp_obj, Functor.id_obj, looseArrowInverse, Iso.symm_hom]
        rw [Functor.preimageIso_inv, Functor.preimageIso_inv,
          Functor.map_preimage, Functor.map_preimage]
        simp only [Iso.inv_hom_id_assoc]))
    counitIso := NatIso.ofComponents (looseArrowCounitIso F) (fun ψ => by
      rw [Functor.comp_map, Functor.id_map, mapLooseArrow_map_looseArrowInverse]
      dsimp only [Functor.comp_obj, Functor.id_obj, looseArrowInverse]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    functor_unitIso_comp := fun X => by
      dsimp only [Functor.comp_obj, Functor.id_obj, looseArrowInverse, NatIso.ofComponents,
        Iso.symm_hom]
      rw [Functor.preimageIso_inv, Functor.map_preimage, Iso.inv_hom_id] }

/-- Construct compatible tight and loose-arrow equivalences for a pseudo double functor between
equipments whose tight functor and globular hom-category functors are equivalences. -/
noncomputable def CompatibleEquivalences.ofHomEquivalences : CompatibleEquivalences F :=
  CompatibleEquivalences.ofCounit F.toFunctor.asEquivalence (looseArrowEquivalenceOfHom F)
    rfl rfl (looseArrowInverse_comp_src F) (looseArrowInverse_comp_tgt F)
    (fun Y => by
      dsimp only [looseArrowEquivalenceOfHom, NatIso.ofComponents, looseArrowCounitIso]
      rw [PrelaxDoubleFunctor.liftLooseArrowIso_hom_left]
      exact HEq.rfl)
    (fun Y => by
      dsimp only [looseArrowEquivalenceOfHom, NatIso.ofComponents, looseArrowCounitIso]
      rw [PrelaxDoubleFunctor.liftLooseArrowIso_hom_right]
      exact HEq.rfl)

@[simp]
theorem CompatibleEquivalences.ofHomEquivalences_tight :
    (CompatibleEquivalences.ofHomEquivalences F).tight = F.toFunctor.asEquivalence := by
  dsimp only [CompatibleEquivalences.ofHomEquivalences]
  exact CompatibleEquivalences.ofCounit_tight _ _ _ _ _ _ _ _

@[simp]
theorem CompatibleEquivalences.ofHomEquivalences_looseArrow_functor :
    (CompatibleEquivalences.ofHomEquivalences F).looseArrow.functor =
      F.toPrelaxDoubleFunctor.mapLooseArrow := by
  dsimp only [CompatibleEquivalences.ofHomEquivalences]
  exact congrArg CategoryTheory.Equivalence.functor
    (CompatibleEquivalences.ofCounit_looseArrow _ _ _ _ _ _ _ _)

end OfHomEquivalences

/-- Shulman's characterization of equivalences between equipments (Corollary 7.9): a pseudo double
functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat` iff its tight
functor `F.toFunctor` is an equivalence and every globular hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence. -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_hom
    {D E : DblCat.{u, v, w, x}} [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨inferInstanceAs e.toTight.functor.IsEquivalence, e.isEquivalence_mapHomFunctor⟩
  · rintro ⟨_, _⟩
    exact ⟨(CompatibleEquivalences.ofHomEquivalences F).toEquivalence,
      CompatibleEquivalences.toEquivalence_hom _⟩

end TauCeti.DblCat

namespace TauCeti.EquipCat

/-- Equivalences in `EquipCat` are the same as equivalences between the underlying pseudo double
categories in `DblCat`. -/
-- Exposed so `hom` and `inv` reduce definitionally in the types of `unit` and `counit`.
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
theorem equivalenceEquivDblCat_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).unit = e.unit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).counit = e.counit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).unit = e.unit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).counit = e.counit := (rfl)

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is part of an equivalence in `EquipCat`
iff its tight functor `F.toFunctor` is an equivalence and every globular hom-category functor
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

end TauCeti.EquipCat
