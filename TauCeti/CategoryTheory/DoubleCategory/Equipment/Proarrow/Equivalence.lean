/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.FromEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Equivalence between equipments and proarrow equipments

Every proarrow equipment `F : K ⥤ᵖ M` out of a strict bicategory induces an equipment
`TauCeti.ProarrowDouble F` (`TauCeti.ProarrowDouble.instIsEquipment`). Conversely, sliding cells
along chosen companions in a pseudo double category `D` with companions gives a strict isomorphism
of pseudo double categories `TauCeti.ProarrowDouble.ofEquipmentIso D` between `D` and
`ProarrowDouble (TightBicat.toLooseBicat D)`, which is the identity on objects, tight arrows, and
loose arrows up to wrapper constructors.

## Main declarations

* `TauCeti.ProarrowDouble.isEquipment_of_isLeftAdjoint` and
  `TauCeti.ProarrowDouble.instIsEquipment`: `ProarrowDouble F` is an equipment whenever every
  `F.map f` has a right adjoint (in particular whenever `F.IsProarrowEquipment`).
* `TauCeti.ProarrowDouble.ofEquipmentFunctorOf`, `TauCeti.ProarrowDouble.toEquipmentFunctorOf`,
  `TauCeti.ProarrowDouble.ofEquipmentIsoOf`, and `TauCeti.ProarrowDouble.ofEquipmentIso`: the
  strict pseudo double isomorphism `D ≅ ProarrowDouble (TightBicat.toLooseBicat D)`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition C.1 and Proposition C.3.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂ u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct _root_.CategoryTheory.Bicategory

/-! ### Compatibility of `slideCompanionEquiv` with framed cells and the round-trip isomorphism -/

section RoundTrip

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace ProarrowDouble

-- The six strict coherence fields all reduce identity comparisons in the same way.
-- `erw` is needed because the ProarrowDouble and LooseBicat instances identify loose arrows
-- through `toLooseBicatOf.obj`; ordinary rewriting cannot infer these dependent indices.
-- Each reduction uses the named API for casts, identity comparisons, whiskering and composition.
local macro "normalize_strict_coherence" : tactic =>
  `(tactic| (
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    repeat erw [Globular.whiskerLeft_def]
    repeat erw [Globular.whiskerRight_def]
    repeat erw [PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.vcomp_id]
    repeat erw [PseudoDoubleCategory.id_vcomp]))

/-- The forward strict pseudo double functor `D ⥤ ProarrowDouble (TightBicat.toLooseBicatOf C)`. -/
-- Exposed because the types of the dependent `map`, `mapLoose`, and `mapCell` lemmas below
-- must reduce the object map even while their statements are elaborated.
@[expose]
def ofEquipmentFunctorOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    StrictPseudoDoubleFunctor D (ProarrowDouble (TightBicat.toLooseBicatOf C)) where
  obj a := ⟨⟨a⟩⟩
  map f := InducedCategory.homMk ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose m := m
  mapCell α := ⟨slideCompanionEquiv (C _) (C _) α⟩
  mapCell_id {a b} m := by
    apply Pseudofunctor.ProarrowCell.ext
    -- Cross the `toLooseBicatOf.obj` and `Cell.cast` wrappers around `m`.
    erw [Cell.cast_rfl, ProarrowDouble.cellId_def, Pseudofunctor.ProarrowCell.cellId_hom]
    have h := slideCompanionEquiv_globular (C (𝟙 a)) (C (𝟙 b)) (cellId m)
    nth_rw 2 [← LooseBicat.hom_id_def (m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩)] at h
    simp only [Category.id_comp] at h
    exact h
  mapCell_vcomp α β hf hg := by
    subst hf hg
    apply Pseudofunctor.ProarrowCell.ext
    -- Cross the `toLooseBicatOf.obj` and `InducedCategory.homMk` wrappers.
    erw [ProarrowDouble.vcomp_def, Pseudofunctor.ProarrowCell.vcomp_hom,
      Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
    have h := slideCompanionEquiv_vcomp (C _) (C _) (C _) (C _) (C _) (C _) α β
    simp only [Bicategory.leftAdjointSquare.hcomp, Category.assoc] at h
    exact h
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality f := by
    -- Cross the `toLooseBicatOf.obj` and `CellIso.refl` wrappers.
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.unitCell_def, Pseudofunctor.ProarrowCell.unitCell_hom]
    have h := slideCompanionEquiv_unitCell (C f) (C f)
    rw [Companion.uniqueUpToIso_self, CellIso.refl_hom] at h
    rw [← LooseBicat.comp₂_def, ← LooseBicat.comp₂_def, ← LooseBicat.hom_id_def,
      ← LooseBicat.leftUnitor_hom, ← LooseBicat.rightUnitor_inv, Category.id_comp] at h
    exact h.symm
  mapComp_naturality α β := by
    -- Cross the `toLooseBicatOf.obj` and `CellIso.refl` wrappers.
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.hcomp_def, Pseudofunctor.ProarrowCell.hcomp_hom]
    have h := (slideCompanionEquiv_hcomp (C _) (C _) (C _) α β).symm
    simp only [Bicategory.leftAdjointSquare.vcomp] at h
    exact h
  mapComp_assoc m n p := by
    normalize_strict_coherence
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.associator_def, Pseudofunctor.ProarrowCell.associatorCell_eq,
      Pseudofunctor.ProarrowCell.ofHom₂_hom, TightBicat.toLooseBicatOf_mapId,
      TightBicat.toLooseBicatOf_mapId]
    have h := slideCompanionEquiv_globular (C (𝟙 _)) (C (𝟙 _)) (associator m n p)
    nth_rw 2 [← LooseBicat.associator_hom] at h
    exact h
  mapUnit_left m := by
    normalize_strict_coherence
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.leftUnitor_def, Pseudofunctor.ProarrowCell.leftUnitorCell_eq,
      Pseudofunctor.ProarrowCell.ofHom₂_hom, TightBicat.toLooseBicatOf_mapId,
      TightBicat.toLooseBicatOf_mapId]
    have h := slideCompanionEquiv_globular (C (𝟙 _)) (C (𝟙 _)) (leftUnitor m)
    nth_rw 2 [← LooseBicat.leftUnitor_hom] at h
    exact h
  mapUnit_right m := by
    -- Cross the `toLooseBicatOf.obj` wrapper around `m ⊙ looseId b`.
    normalize_strict_coherence
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.rightUnitor_def, Pseudofunctor.ProarrowCell.rightUnitorCell_eq,
      Pseudofunctor.ProarrowCell.ofHom₂_hom, TightBicat.toLooseBicatOf_mapId,
      TightBicat.toLooseBicatOf_mapId]
    have h := slideCompanionEquiv_globular (C (𝟙 _)) (C (𝟙 _)) (rightUnitor m)
    nth_rw 2 [← LooseBicat.rightUnitor_hom] at h
    exact h
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem ofEquipmentFunctorOf_obj (C : ∀ {a b : D} (f : a ⟶ b), Companion f) (a : D) :
    (ofEquipmentFunctorOf C).obj a = ⟨⟨a⟩⟩ := (rfl)

@[simp]
theorem ofEquipmentFunctorOf_map (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b : D} (f : a ⟶ b) :
    (ofEquipmentFunctorOf C).map f =
      (InducedCategory.homMk (⟨f⟩ : (⟨a⟩ : TightBicat D) ⟶ ⟨b⟩) :
        (ofEquipmentFunctorOf C).obj a ⟶ (ofEquipmentFunctorOf C).obj b) := (rfl)

@[simp]
theorem ofEquipmentFunctorOf_mapLoose (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : D} (m : Loose a b) :
    (ofEquipmentFunctorOf C).mapLoose m = m := (rfl)

@[simp]
theorem ofEquipmentFunctorOf_mapCell (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (ofEquipmentFunctorOf C).mapCell α = ⟨slideCompanionEquiv (C f) (C g) α⟩ := (rfl)

private theorem slideCompanionEquiv_symm_ofHom₂
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b : D} {m n : Loose a b}
    (φ : Globular m n) :
    (slideCompanionEquiv (C (𝟙 a)) (C (𝟙 b))).symm
      (Pseudofunctor.ProarrowCell.ofHom₂ (TightBicat.toLooseBicatOf C)
        (a := ⟨a⟩) (b := ⟨b⟩) (m := m) (n := n) φ).hom = φ := by
  apply (slideCompanionEquiv (C (𝟙 a)) (C (𝟙 b))).injective
  erw [Equiv.apply_symm_apply, Pseudofunctor.ProarrowCell.ofHom₂_hom,
    TightBicat.toLooseBicatOf_mapId, TightBicat.toLooseBicatOf_mapId]
  exact (slideCompanionEquiv_globular (C (𝟙 a)) (C (𝟙 b)) φ).symm

private theorem ofEquipmentFunctorOf_mapCell_symm
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c d : ProarrowDouble (TightBicat.toLooseBicatOf C)}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (γ : Cell m n f g) :
    ((ofEquipmentFunctorOf C).mapCell
      ((slideCompanionEquiv (C f.hom.hom) (C g.hom.hom)).symm γ.hom) : Cell m n f g) = γ :=
  Pseudofunctor.ProarrowCell.ext (by erw [ofEquipmentFunctorOf_mapCell, Equiv.apply_symm_apply])

/-- The inverse strict pseudo double functor `ProarrowDouble (TightBicat.toLooseBicatOf C) ⥤ D`. -/
-- Exposed so the dependent projection lemmas can state their source and target types.
@[expose]
def toEquipmentFunctorOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    StrictPseudoDoubleFunctor (ProarrowDouble (TightBicat.toLooseBicatOf C)) D where
  obj a := a.obj.obj
  map f := f.hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose m := m
  mapCell β := (slideCompanionEquiv (C _) (C _)).symm β.hom
  mapCell_id m := by
    apply (slideCompanionEquiv (C _) (C _)).injective
    -- Cross the `toLooseBicatOf.obj` and `Cell.cast` wrappers around `m`.
    erw [Equiv.apply_symm_apply, Cell.cast_rfl]
    have h := congrArg Pseudofunctor.ProarrowCell.hom ((ofEquipmentFunctorOf C).mapCell_id m)
    erw [Cell.cast_rfl] at h
    exact h.symm
  mapCell_vcomp α β hf hg := by
    subst hf hg
    apply (slideCompanionEquiv (C _) (C _)).injective
    erw [Equiv.apply_symm_apply]
    have h := congrArg Pseudofunctor.ProarrowCell.hom
      ((ofEquipmentFunctorOf C).mapCell_vcomp
        ((slideCompanionEquiv (C _) (C _)).symm α.hom)
        ((slideCompanionEquiv (C _) (C _)).symm β.hom) rfl rfl)
    erw [ofEquipmentFunctorOf_mapCell_symm C α, ofEquipmentFunctorOf_mapCell_symm C β] at h
    exact h.symm
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality f := by
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply (slideCompanionEquiv (C _) (C _)).injective
    erw [Equiv.apply_symm_apply]
    have h := (ofEquipmentFunctorOf C).mapUnit_naturality f.hom.hom
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp] at h
    exact (congrArg Pseudofunctor.ProarrowCell.hom h).symm
  mapComp_naturality α β := by
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply (slideCompanionEquiv (C _) (C _)).injective
    erw [Equiv.apply_symm_apply]
    have h := (ofEquipmentFunctorOf C).mapComp_naturality
      ((slideCompanionEquiv (C _) (C _)).symm α.hom)
      ((slideCompanionEquiv (C _) (C _)).symm β.hom)
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp] at h
    erw [ofEquipmentFunctorOf_mapCell_symm C α, ofEquipmentFunctorOf_mapCell_symm C β] at h
    exact (congrArg Pseudofunctor.ProarrowCell.hom h).symm
  mapComp_assoc m n p := by
    normalize_strict_coherence
    erw [ProarrowDouble.associator_def, Pseudofunctor.ProarrowCell.associatorCell_eq,
      LooseBicat.associator_hom]
    exact slideCompanionEquiv_symm_ofHom₂ C (PseudoDoubleCategoryStruct.associator (D := D) m n p)
  mapUnit_left m := by
    normalize_strict_coherence
    erw [ProarrowDouble.leftUnitor_def, Pseudofunctor.ProarrowCell.leftUnitorCell_eq,
      LooseBicat.leftUnitor_hom]
    exact slideCompanionEquiv_symm_ofHom₂ C (PseudoDoubleCategoryStruct.leftUnitor (D := D) m)
  mapUnit_right m := by
    normalize_strict_coherence
    erw [ProarrowDouble.rightUnitor_def, Pseudofunctor.ProarrowCell.rightUnitorCell_eq,
      LooseBicat.rightUnitor_hom]
    exact slideCompanionEquiv_symm_ofHom₂ C (PseudoDoubleCategoryStruct.rightUnitor (D := D) m)
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem toEquipmentFunctorOf_obj (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    (a : ProarrowDouble (TightBicat.toLooseBicatOf C)) :
    (toEquipmentFunctorOf C).obj a = a.obj.obj := (rfl)

@[simp]
theorem toEquipmentFunctorOf_map (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : ProarrowDouble (TightBicat.toLooseBicatOf C)} (f : a ⟶ b) :
    (toEquipmentFunctorOf C).map f = f.hom.hom := (rfl)

@[simp]
theorem toEquipmentFunctorOf_mapLoose (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : ProarrowDouble (TightBicat.toLooseBicatOf C)} (m : Loose a b) :
    (toEquipmentFunctorOf C).mapLoose m = m := (rfl)

@[simp]
theorem toEquipmentFunctorOf_mapCell (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c d : ProarrowDouble (TightBicat.toLooseBicatOf C)}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (β : Cell m n f g) :
    (toEquipmentFunctorOf C).mapCell β =
      (slideCompanionEquiv (C f.hom.hom) (C g.hom.hom)).symm β.hom := (rfl)

/-- The round-trip strict isomorphism of pseudo double categories between `D` and
`ProarrowDouble (TightBicat.toLooseBicatOf C)`, which is the identity on objects, tight arrows,
and loose arrows up to wrapper constructors. -/
def ofEquipmentIsoOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    PseudoDoubleIso D (ProarrowDouble (TightBicat.toLooseBicatOf C)) where
  hom := ofEquipmentFunctorOf C
  inv := toEquipmentFunctorOf C
  hom_inv_id := by
    apply StrictPseudoDoubleFunctor.ext_toPrelax
    rw [StrictPseudoDoubleFunctor.comp_toPrelaxDoubleFunctor,
      StrictPseudoDoubleFunctor.id_toPrelaxDoubleFunctor]
    refine PrelaxDoubleFunctor.hext ?_ (fun _ => ?_) (fun α => ?_)
    · rw [PrelaxDoubleFunctor.comp_toFunctor, PrelaxDoubleFunctor.id_toFunctor]
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    · rw [PrelaxDoubleFunctor.comp_mapLoose, PrelaxDoubleFunctor.id_mapLoose]
      rfl
    · rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell]
      exact heq_of_eq ((slideCompanionEquiv (C _) (C _)).symm_apply_apply α)
  inv_hom_id := by
    apply StrictPseudoDoubleFunctor.ext_toPrelax
    rw [StrictPseudoDoubleFunctor.comp_toPrelaxDoubleFunctor,
      StrictPseudoDoubleFunctor.id_toPrelaxDoubleFunctor]
    refine PrelaxDoubleFunctor.hext ?_ (fun _ => ?_) (fun β => ?_)
    · rw [PrelaxDoubleFunctor.comp_toFunctor, PrelaxDoubleFunctor.id_toFunctor]
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    · rw [PrelaxDoubleFunctor.comp_mapLoose, PrelaxDoubleFunctor.id_mapLoose]
      rfl
    · rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell]
      exact heq_of_eq (Pseudofunctor.ProarrowCell.ext
        ((slideCompanionEquiv (C _) (C _)).apply_symm_apply β.hom))

@[simp]
theorem ofEquipmentIsoOf_hom (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    (ofEquipmentIsoOf C).hom = ofEquipmentFunctorOf C := (rfl)

@[simp]
theorem ofEquipmentIsoOf_inv (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    (ofEquipmentIsoOf C).inv = toEquipmentFunctorOf C := (rfl)

/-- The canonical round-trip strict isomorphism of pseudo double categories between `D` and
`ProarrowDouble (TightBicat.toLooseBicat D)`. -/
noncomputable def ofEquipmentIso (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] [HasCompanions D] :
    PseudoDoubleIso D (ProarrowDouble (TightBicat.toLooseBicat D)) :=
  ofEquipmentIsoOf Companion.choose

@[simp]
theorem ofEquipmentIso_hom [HasCompanions D] :
    (ofEquipmentIso D).hom = ofEquipmentFunctorOf Companion.choose := (rfl)

@[simp]
theorem ofEquipmentIso_inv [HasCompanions D] :
    (ofEquipmentIso D).inv = toEquipmentFunctorOf Companion.choose := (rfl)

end ProarrowDouble

end RoundTrip

end TauCeti
