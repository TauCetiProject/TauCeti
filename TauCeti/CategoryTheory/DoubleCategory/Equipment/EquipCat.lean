/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax

/-!
# The strict 2-categories of equipments

An equipment is a property `IsEquipment D` of a pseudo double category `D`, so equipments form
full sub-2-categories on 1-morphisms and 2-morphisms inside `DblCat`, `DblCatLax`, and
`DblCatOplax`:

* `TauCeti.EquipCat`: equipments, pseudo double functors, and tight transformations.
* `TauCeti.EquipCatLax`: equipments, lax double functors, and lax tight transformations.
* `TauCeti.EquipCatOplax`: equipments, oplax double functors, and oplax tight transformations.

The strict forgetful 2-functors `EquipCat.forget`, `EquipCatLax.forget`, and
`EquipCatOplax.forget` to `DblCat`, `DblCatLax`, and `DblCatOplax` are locally full and faithful
(indeed identities on hom-categories), as are the strict comparison 2-functors
`EquipCat.toLax` and `EquipCat.toOplax`.

The comparison 2-functors are adapted from `DblCat.toLax` and `DblCat.toOplax`,
restricted to the full sub-2-categories of equipments.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Definitions 6.9–6.11 and Proposition 6.8
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Definitions 6.14–6.16 and
  Proposition 6.17).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

/-! ### The strict 2-category `EquipCat` -/

/-- Bundled equipments, with pseudo double functors as 1-morphisms and tight transformations as
2-morphisms. -/
structure EquipCat where
  /-- The underlying bundled pseudo double category. -/
  toDblCat : DblCat.{u, v, w, x}
  /-- Evidence that `toDblCat` is an equipment. -/
  [isEquipment : IsEquipment toDblCat]

namespace EquipCat

instance : CoeSort EquipCat.{u, v, w, x} (Type u) := ⟨fun D => D.toDblCat⟩

instance category (D : EquipCat.{u, v, w, x}) : Category.{v} D := D.toDblCat.category

instance pseudoDoubleCategory (D : EquipCat.{u, v, w, x}) :
    PseudoDoubleCategory.{u, v, w, x} D := D.toDblCat.pseudoDoubleCategory

attribute [instance] isEquipment

/-- Bundle an equipment as an object of the 2-category `EquipCat`. -/
-- Exposed so the object type and its categorical structures can be recovered from `of D`.
@[expose, implicit_reducible]
def of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D] :
    EquipCat.{u, v, w, x} :=
  { toDblCat := DblCat.of D
    isEquipment := inferInstanceAs (IsEquipment D) }

@[simp]
theorem of_coe (D : EquipCat.{u, v, w, x}) : of D = D := (rfl)

@[simp]
theorem toDblCat_of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
    [IsEquipment D] :
    (of D : EquipCat.{u, v, w, x}).toDblCat = DblCat.of D := (rfl)

instance categoryStruct : CategoryStruct EquipCat.{u, v, w, x} where
  Hom D E := PseudoDoubleFunctor D E
  id D := PseudoDoubleFunctor.id D
  comp F G := F.comp G

/-- The hom-category consists of pseudo double functors and tight transformations. -/
instance homCategory (D E : EquipCat.{u, v, w, x}) : Category (D ⟶ E) :=
  PseudoDoubleFunctor.category

/-- The bicategory of equipments, pseudo double functors, and tight transformations. -/
instance bicategory : Bicategory EquipCat.{u, v, w, x} where
  homCategory := homCategory
  whiskerLeft {_ _ _} F {_ _} τ := PseudoDoubleFunctor.whiskerLeft F τ
  whiskerRight {_ _ _} {_ _} τ H := PseudoDoubleFunctor.whiskerRight τ H
  associator F G H := eqToIso (PseudoDoubleFunctor.comp_assoc F G H)
  leftUnitor F := eqToIso (PseudoDoubleFunctor.id_comp F)
  rightUnitor F := eqToIso (PseudoDoubleFunctor.comp_id F)
  whiskerLeft_id := PseudoDoubleFunctor.whiskerLeft_id
  whiskerLeft_comp := PseudoDoubleFunctor.whiskerLeft_comp
  id_whiskerLeft τ := DblCat.bicategory.id_whiskerLeft τ
  comp_whiskerLeft {_ _ _ _} F G {_ _} τ := DblCat.bicategory.comp_whiskerLeft F G τ
  id_whiskerRight := PseudoDoubleFunctor.id_whiskerRight
  comp_whiskerRight := PseudoDoubleFunctor.comp_whiskerRight
  whiskerRight_id τ := DblCat.bicategory.whiskerRight_id τ
  whiskerRight_comp τ G H := DblCat.bicategory.whiskerRight_comp τ G H
  whisker_assoc {_ _ _ _} F {_ _} τ H := DblCat.bicategory.whisker_assoc F τ H
  whisker_exchange τ σ := (PseudoDoubleFunctor.whisker_exchange τ σ).symm
  pentagon F G H K := DblCat.bicategory.pentagon F G H K
  triangle F G := DblCat.bicategory.triangle F G

/-- Pseudo double functor composition between equipments is strictly associative and unital. -/
instance strict : Bicategory.Strict EquipCat.{u, v, w, x} where
  id_comp F := PseudoDoubleFunctor.id_comp F
  comp_id F := PseudoDoubleFunctor.comp_id F
  assoc F G H := PseudoDoubleFunctor.comp_assoc F G H
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
theorem id_def (D : EquipCat.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = PseudoDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : EquipCat.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : EquipCat.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = PseudoDoubleFunctor.whiskerLeft F τ := (rfl)

@[simp]
theorem whiskerRight_def {D E K : EquipCat.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = PseudoDoubleFunctor.whiskerRight τ H := (rfl)

/-- The strict forgetful 2-functor from `EquipCat` to `DblCat`. -/
-- Exposed so the endpoint objects and mapped 1-/2-cells compute definitionally.
@[expose]
def forget : StrictPseudofunctor EquipCat.{u, v, w, x} DblCat.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { obj D := D.toDblCat
      map F := F
      map₂ τ := τ
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_whisker_left {_ _ _} _ {_ _} _ := by simp
      map₂_whisker_right _ _ := by simp }

@[simp]
theorem forget_obj (D : EquipCat.{u, v, w, x}) : forget.obj D = D.toDblCat := (rfl)

@[simp]
theorem forget_map {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) : forget.map F = F := (rfl)

@[simp]
theorem forget_map₂ {D E : EquipCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    forget.map₂ τ = τ := (rfl)

@[simp]
theorem forget_mapFunctor (D E : EquipCat.{u, v, w, x}) : forget.mapFunctor D E = 𝟭 _ :=
  (rfl)

/-- Forgetting the equipment structure in `EquipCat` is locally full. -/
instance (D E : EquipCat.{u, v, w, x}) : (forget.mapFunctor D E).Full := by
  rw [forget_mapFunctor]
  exact Functor.Full.id

/-- Forgetting the equipment structure in `EquipCat` is locally faithful. -/
instance (D E : EquipCat.{u, v, w, x}) : (forget.mapFunctor D E).Faithful := by
  rw [forget_mapFunctor]
  exact Functor.Faithful.id

/-- Equivalences in `EquipCat` between bundled equipments correspond identically to equivalences
between their underlying pseudo double categories in `DblCat`. -/
-- Exposed so the endpoint 1-cells of `unit` and `counit` compute in their projection statements.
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
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}} (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}} (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_unit {D E : EquipCat.{u, v, w, x}} (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).unit = e.unit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).counit = e.counit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).unit = e.unit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).counit = e.counit := (rfl)

end EquipCat

/-! ### The strict 2-category `EquipCatLax` -/

/-- Bundled equipments, with lax double functors as 1-morphisms and lax tight transformations as
2-morphisms. -/
@[ext]
structure EquipCatLax where
  /-- The underlying bundled equipment. -/
  toEquipCat : EquipCat.{u, v, w, x}

namespace EquipCatLax

instance : CoeSort EquipCatLax.{u, v, w, x} (Type u) := ⟨fun D => D.toEquipCat⟩

instance category (D : EquipCatLax.{u, v, w, x}) : Category.{v} D := D.toEquipCat.category

instance pseudoDoubleCategory (D : EquipCatLax.{u, v, w, x}) :
    PseudoDoubleCategory.{u, v, w, x} D := D.toEquipCat.pseudoDoubleCategory

instance isEquipment (D : EquipCatLax.{u, v, w, x}) :
    IsEquipment D := D.toEquipCat.isEquipment

/-- Bundle an equipment as an object of the lax 2-category `EquipCatLax`. -/
-- Exposed so the object type and its categorical structures can be recovered from `of D`.
@[expose, implicit_reducible]
def of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D] :
    EquipCatLax.{u, v, w, x} := ⟨EquipCat.of D⟩

@[simp]
theorem of_coe (D : EquipCatLax.{u, v, w, x}) : of D = D := (rfl)

@[simp]
theorem toEquipCat_of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
    [IsEquipment D] :
    (of D : EquipCatLax.{u, v, w, x}).toEquipCat = EquipCat.of D := (rfl)

instance categoryStruct : CategoryStruct EquipCatLax.{u, v, w, x} where
  Hom D E := LaxDoubleFunctor D E
  id D := LaxDoubleFunctor.id D
  comp F G := F.comp G

/-- The hom-category consists of lax double functors and tight transformations. -/
instance homCategory (D E : EquipCatLax.{u, v, w, x}) : Category (D ⟶ E) :=
  LaxTightTrans.category

/-- Hom-categories of `EquipCatLax`, enriched over `Cat` by horizontal composition of tight
transformations. -/
instance enrichedCategory :
    EnrichedCategory Cat.{max u v w x, max u v w x} EquipCatLax.{u, v, w, x} where
  Hom D E := DblCatLax.enrichedCategory.Hom ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩
  id D := DblCatLax.enrichedCategory.id ⟨D.toEquipCat.toDblCat⟩
  comp D E K := DblCatLax.enrichedCategory.comp
    ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩ ⟨K.toEquipCat.toDblCat⟩
  id_comp D E := DblCatLax.enrichedCategory.id_comp ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩
  comp_id D E := DblCatLax.enrichedCategory.comp_id ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩
  assoc D E K L := DblCatLax.enrichedCategory.assoc
    ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩ ⟨K.toEquipCat.toDblCat⟩ ⟨L.toEquipCat.toDblCat⟩

/-- The bicategory of equipments, lax double functors, and tight transformations. -/
instance bicategory : Bicategory EquipCatLax.{u, v, w, x} :=
  -- Keep functor and hom-category projections computable.
  { (inferInstanceAs (Bicategory (CatEnriched EquipCatLax.{u, v, w, x})) :
      Bicategory EquipCatLax.{u, v, w, x}) with
    toCategoryStruct := categoryStruct
    homCategory := homCategory }

/-- Lax double functor composition between equipments is strictly associative and unital. -/
instance strict : Bicategory.Strict EquipCatLax.{u, v, w, x} :=
  inferInstanceAs (Bicategory.Strict (CatEnriched EquipCatLax.{u, v, w, x}))

@[simp]
theorem id_def (D : EquipCatLax.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = LaxDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : EquipCatLax.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : EquipCatLax.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = LaxTightTrans.whiskerLeft F τ := by
  -- `Bicategory.whiskerLeft` on `CatEnriched EquipCatLax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `LaxTightTrans.hcomp (𝟙 F) τ`.
  change LaxTightTrans.hcomp (𝟙 F) τ = LaxTightTrans.whiskerLeft F τ
  exact LaxTightTrans.id_hcomp F τ

@[simp]
theorem whiskerRight_def {D E K : EquipCatLax.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = LaxTightTrans.whiskerRight τ H := by
  -- `Bicategory.whiskerRight` on `CatEnriched EquipCatLax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `LaxTightTrans.hcomp τ (𝟙 H)`.
  change LaxTightTrans.hcomp τ (𝟙 H) = LaxTightTrans.whiskerRight τ H
  exact LaxTightTrans.hcomp_id H τ

/-- The strict forgetful 2-functor from `EquipCatLax` to `DblCatLax`. -/
-- Exposed so the endpoint objects and mapped 1-/2-cells compute definitionally.
@[expose]
def forget : StrictPseudofunctor EquipCatLax.{u, v, w, x} DblCatLax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { obj D := ⟨D.toEquipCat.toDblCat⟩
      map F := F
      map₂ τ := τ
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [whiskerLeft_def, DblCatLax.whiskerLeft_def]
        simp
      map₂_whisker_right τ H := by
        rw [whiskerRight_def, DblCatLax.whiskerRight_def]
        simp }

@[simp]
theorem forget_obj (D : EquipCatLax.{u, v, w, x}) :
    forget.obj D = ⟨D.toEquipCat.toDblCat⟩ := (rfl)

@[simp]
theorem forget_map {D E : EquipCatLax.{u, v, w, x}} (F : D ⟶ E) : forget.map F = F := (rfl)

@[simp]
theorem forget_map₂ {D E : EquipCatLax.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    forget.map₂ τ = τ := (rfl)

@[simp]
theorem forget_mapFunctor (D E : EquipCatLax.{u, v, w, x}) : forget.mapFunctor D E = 𝟭 _ :=
  (rfl)

/-- Forgetting the equipment structure in `EquipCatLax` is locally full. -/
instance (D E : EquipCatLax.{u, v, w, x}) : (forget.mapFunctor D E).Full := by
  rw [forget_mapFunctor]
  exact Functor.Full.id

/-- Forgetting the equipment structure in `EquipCatLax` is locally faithful. -/
instance (D E : EquipCatLax.{u, v, w, x}) : (forget.mapFunctor D E).Faithful := by
  rw [forget_mapFunctor]
  exact Functor.Faithful.id

end EquipCatLax

/-! ### The strict 2-category `EquipCatOplax` -/

/-- Bundled equipments, with oplax double functors as 1-morphisms and oplax tight transformations
as 2-morphisms. -/
@[ext]
structure EquipCatOplax where
  /-- The underlying bundled equipment. -/
  toEquipCat : EquipCat.{u, v, w, x}

namespace EquipCatOplax

instance : CoeSort EquipCatOplax.{u, v, w, x} (Type u) := ⟨fun D => D.toEquipCat⟩

instance category (D : EquipCatOplax.{u, v, w, x}) : Category.{v} D := D.toEquipCat.category

instance pseudoDoubleCategory (D : EquipCatOplax.{u, v, w, x}) :
    PseudoDoubleCategory.{u, v, w, x} D := D.toEquipCat.pseudoDoubleCategory

instance isEquipment (D : EquipCatOplax.{u, v, w, x}) :
    IsEquipment D := D.toEquipCat.isEquipment

/-- Bundle an equipment as an object of the oplax 2-category `EquipCatOplax`. -/
-- Exposed so the object type and its categorical structures can be recovered from `of D`.
@[expose, implicit_reducible]
def of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D] :
    EquipCatOplax.{u, v, w, x} := ⟨EquipCat.of D⟩

@[simp]
theorem of_coe (D : EquipCatOplax.{u, v, w, x}) : of D = D := (rfl)

@[simp]
theorem toEquipCat_of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
    [IsEquipment D] :
    (of D : EquipCatOplax.{u, v, w, x}).toEquipCat = EquipCat.of D := (rfl)

instance categoryStruct : CategoryStruct EquipCatOplax.{u, v, w, x} where
  Hom D E := OplaxDoubleFunctor D E
  id D := OplaxDoubleFunctor.id D
  comp F G := F.comp G

/-- The hom-category consists of oplax double functors and tight transformations. -/
instance homCategory (D E : EquipCatOplax.{u, v, w, x}) : Category (D ⟶ E) :=
  OplaxTightTrans.category

/-- Hom-categories of `EquipCatOplax`, enriched over `Cat` by horizontal composition of tight
transformations. -/
instance enrichedCategory :
    EnrichedCategory Cat.{max u v w x, max u v w x} EquipCatOplax.{u, v, w, x} where
  Hom D E := DblCatOplax.enrichedCategory.Hom ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩
  id D := DblCatOplax.enrichedCategory.id ⟨D.toEquipCat.toDblCat⟩
  comp D E K := DblCatOplax.enrichedCategory.comp
    ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩ ⟨K.toEquipCat.toDblCat⟩
  id_comp D E :=
    DblCatOplax.enrichedCategory.id_comp ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩
  comp_id D E :=
    DblCatOplax.enrichedCategory.comp_id ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩
  assoc D E K L := DblCatOplax.enrichedCategory.assoc
    ⟨D.toEquipCat.toDblCat⟩ ⟨E.toEquipCat.toDblCat⟩ ⟨K.toEquipCat.toDblCat⟩ ⟨L.toEquipCat.toDblCat⟩

/-- The bicategory of equipments, oplax double functors, and tight transformations. -/
instance bicategory : Bicategory EquipCatOplax.{u, v, w, x} :=
  -- Keep functor and hom-category projections computable.
  { (inferInstanceAs (Bicategory (CatEnriched EquipCatOplax.{u, v, w, x})) :
      Bicategory EquipCatOplax.{u, v, w, x}) with
    toCategoryStruct := categoryStruct
    homCategory := homCategory }

/-- Oplax double functor composition between equipments is strictly associative and unital. -/
instance strict : Bicategory.Strict EquipCatOplax.{u, v, w, x} :=
  inferInstanceAs (Bicategory.Strict (CatEnriched EquipCatOplax.{u, v, w, x}))

@[simp]
theorem id_def (D : EquipCatOplax.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = OplaxDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : EquipCatOplax.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : EquipCatOplax.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = OplaxTightTrans.whiskerLeft F τ := by
  -- `Bicategory.whiskerLeft` on `CatEnriched EquipCatOplax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `OplaxTightTrans.hcomp (𝟙 F) τ`.
  change OplaxTightTrans.hcomp (𝟙 F) τ = OplaxTightTrans.whiskerLeft F τ
  exact OplaxTightTrans.id_hcomp F τ

@[simp]
theorem whiskerRight_def {D E K : EquipCatOplax.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = OplaxTightTrans.whiskerRight τ H := by
  -- `Bicategory.whiskerRight` on `CatEnriched EquipCatOplax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `OplaxTightTrans.hcomp τ (𝟙 H)`.
  change OplaxTightTrans.hcomp τ (𝟙 H) = OplaxTightTrans.whiskerRight τ H
  exact OplaxTightTrans.hcomp_id H τ

/-- The strict forgetful 2-functor from `EquipCatOplax` to `DblCatOplax`. -/
-- Exposed so the endpoint objects and mapped 1-/2-cells compute definitionally.
@[expose]
def forget : StrictPseudofunctor EquipCatOplax.{u, v, w, x} DblCatOplax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { obj D := ⟨D.toEquipCat.toDblCat⟩
      map F := F
      map₂ τ := τ
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [whiskerLeft_def, DblCatOplax.whiskerLeft_def]
        simp
      map₂_whisker_right τ H := by
        rw [whiskerRight_def, DblCatOplax.whiskerRight_def]
        simp }

@[simp]
theorem forget_obj (D : EquipCatOplax.{u, v, w, x}) :
    forget.obj D = ⟨D.toEquipCat.toDblCat⟩ := (rfl)

@[simp]
theorem forget_map {D E : EquipCatOplax.{u, v, w, x}} (F : D ⟶ E) : forget.map F = F := (rfl)

@[simp]
theorem forget_map₂ {D E : EquipCatOplax.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    forget.map₂ τ = τ := (rfl)

@[simp]
theorem forget_mapFunctor (D E : EquipCatOplax.{u, v, w, x}) : forget.mapFunctor D E = 𝟭 _ :=
  (rfl)

/-- Forgetting the equipment structure in `EquipCatOplax` is locally full. -/
instance (D E : EquipCatOplax.{u, v, w, x}) : (forget.mapFunctor D E).Full := by
  rw [forget_mapFunctor]
  exact Functor.Full.id

/-- Forgetting the equipment structure in `EquipCatOplax` is locally faithful. -/
instance (D E : EquipCatOplax.{u, v, w, x}) : (forget.mapFunctor D E).Faithful := by
  rw [forget_mapFunctor]
  exact Functor.Faithful.id

end EquipCatOplax

/-! ### Comparison 2-functors from `EquipCat` -/

namespace EquipCat

/-- The strict 2-functor viewing pseudo double functors between equipments as lax double
functors. -/
-- Exposed so the endpoint objects and double functors of mapped tight transformations compute.
@[expose]
def toLax : StrictPseudofunctor EquipCat.{u, v, w, x} EquipCatLax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun D ↦ ⟨D⟩)
        (fun D E ↦ PseudoDoubleFunctor.toLaxFunctor D E)
      map_id D := PseudoDoubleFunctor.id_toLax
      map_comp F G := PseudoDoubleFunctor.comp_toLax F G
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [EquipCatLax.whiskerLeft_def]
        exact PseudoDoubleFunctor.whiskerLeft_eq_lax F τ
      map₂_whisker_right τ H := by
        rw [EquipCatLax.whiskerRight_def]
        exact PseudoDoubleFunctor.whiskerRight_eq_lax τ H }

@[simp]
theorem toLax_obj (D : EquipCat.{u, v, w, x}) : toLax.obj D = ⟨D⟩ := (rfl)

@[simp]
theorem toLax_map {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) : toLax.map F = F.toLax := (rfl)

@[simp]
theorem toLax_map₂ {D E : EquipCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    toLax.map₂ τ = τ := (rfl)

@[simp]
theorem toLax_mapFunctor (D E : EquipCat.{u, v, w, x}) :
    toLax.mapFunctor D E = PseudoDoubleFunctor.toLaxFunctor D E := (rfl)

/-- Viewing pseudo double functors as lax double functors in `EquipCat` is locally full. -/
instance (D E : EquipCat.{u, v, w, x}) : (toLax.mapFunctor D E).Full := by
  rw [toLax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToLaxFunctor D E).full

/-- Viewing pseudo double functors as lax double functors in `EquipCat` is locally faithful. -/
instance (D E : EquipCat.{u, v, w, x}) : (toLax.mapFunctor D E).Faithful := by
  rw [toLax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToLaxFunctor D E).faithful

/-- The strict 2-functor viewing pseudo double functors between equipments as oplax double
functors. -/
-- Exposed so the endpoint objects and double functors of mapped tight transformations compute.
@[expose]
def toOplax : StrictPseudofunctor EquipCat.{u, v, w, x} EquipCatOplax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun D ↦ ⟨D⟩)
        (fun D E ↦ PseudoDoubleFunctor.toOplaxFunctor D E)
      map_id D := PseudoDoubleFunctor.id_toOplax
      map_comp F G := PseudoDoubleFunctor.comp_toOplax F G
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [EquipCatOplax.whiskerLeft_def]
        exact PseudoDoubleFunctor.tightTransToOplax_whiskerLeft F τ
      map₂_whisker_right τ H := by
        rw [EquipCatOplax.whiskerRight_def]
        exact PseudoDoubleFunctor.tightTransToOplax_whiskerRight τ H }

@[simp]
theorem toOplax_obj (D : EquipCat.{u, v, w, x}) : toOplax.obj D = ⟨D⟩ := (rfl)

@[simp]
theorem toOplax_map {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) : toOplax.map F = F.toOplax := (rfl)

@[simp]
theorem toOplax_map₂ {D E : EquipCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    toOplax.map₂ τ = PseudoDoubleFunctor.tightTransToOplax τ := (rfl)

@[simp]
theorem toOplax_mapFunctor (D E : EquipCat.{u, v, w, x}) :
    toOplax.mapFunctor D E = PseudoDoubleFunctor.toOplaxFunctor D E := (rfl)

/-- Viewing pseudo double functors as oplax double functors in `EquipCat` is locally full. -/
instance (D E : EquipCat.{u, v, w, x}) : (toOplax.mapFunctor D E).Full := by
  rw [toOplax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToOplaxFunctor D E).full

/-- Viewing pseudo double functors as oplax double functors in `EquipCat` is locally faithful. -/
instance (D E : EquipCat.{u, v, w, x}) : (toOplax.mapFunctor D E).Faithful := by
  rw [toOplax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToOplaxFunctor D E).faithful

end EquipCat

end TauCeti
