/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Forget
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.Cat
import TauCeti.CategoryTheory.Category.Cat

/-!
# Adjunctions of pseudo double categories

An adjunction of pseudo double functors induces ordinary adjunctions on tight categories and
on categories of loose arrows. Conversely, two ordinary adjunctions determine an adjunction
of double categories when a single tight unit and a single tight counit each project to the
corresponding transformations of both ordinary adjunctions. The triangle identities
can be checked on loose arrows, because that projection is locally faithful.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §3.2(c–d) for the unpacked
  characterization and §4.1 for its interpretation in the 2-category of pseudo double categories.
-/

public section

universe u v w x

namespace CategoryTheory.Bicategory.Adjunction

open TauCeti CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

/-- The adjunction on tight categories induced by an adjunction of double categories. -/
def toTight (adj : Bicategory.Adjunction F G) : F.toFunctor ⊣ G.toFunctor :=
  CategoryTheory.Adjunction.ofCat (DblCat.tight.mapAdjunction adj)

/-- The adjunction on loose-arrow categories induced by an adjunction of double categories. -/
def toLooseArrow (adj : Bicategory.Adjunction F G) :
    F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow :=
  CategoryTheory.Adjunction.ofCat (DblCat.looseArrow.mapAdjunction adj)

/-- The tight adjunction is `Adjunction.ofCat` of the tight-projected bicategorical adjunction. -/
theorem toTight_def (adj : Bicategory.Adjunction F G) :
    adj.toTight = CategoryTheory.Adjunction.ofCat (DblCat.tight.mapAdjunction adj) := (rfl)

/-- The loose-arrow adjunction is `Adjunction.ofCat` of the loose-arrow-projected bicategorical
adjunction. -/
theorem toLooseArrow_def (adj : Bicategory.Adjunction F G) :
    adj.toLooseArrow = CategoryTheory.Adjunction.ofCat (DblCat.looseArrow.mapAdjunction adj) :=
  (rfl)

/-- The unit of the projected tight adjunction is the underlying tight natural transformation of
the double adjunction's unit. -/
@[simp]
theorem toTight_unit (adj : Bicategory.Adjunction F G) :
    adj.toTight.unit = adj.unit.toPrelaxTightTrans.toNatTrans :=
  eq_of_heq (DblCat.tight.ofCat_mapAdjunction_unit_heq adj)

/-- The counit of the projected tight adjunction is the underlying tight natural transformation of
the double adjunction's counit. -/
@[simp]
theorem toTight_counit (adj : Bicategory.Adjunction F G) :
    adj.toTight.counit = adj.counit.toPrelaxTightTrans.toNatTrans :=
  eq_of_heq (DblCat.tight.ofCat_mapAdjunction_counit_heq adj)

/-- The unit of the projected loose-arrow adjunction is the loose-arrow natural transformation
induced by the double adjunction's unit. -/
@[simp]
theorem toLooseArrow_unit (adj : Bicategory.Adjunction F G) :
    adj.toLooseArrow.unit = adj.unit.toPrelaxTightTrans.toLooseArrowNatTrans :=
  eq_of_heq (DblCat.looseArrow.ofCat_mapAdjunction_unit_heq adj)

/-- The counit of the projected loose-arrow adjunction is the loose-arrow natural transformation
induced by the double adjunction's counit. -/
@[simp]
theorem toLooseArrow_counit (adj : Bicategory.Adjunction F G) :
    adj.toLooseArrow.counit = adj.counit.toPrelaxTightTrans.toLooseArrowNatTrans :=
  eq_of_heq (DblCat.looseArrow.ofCat_mapAdjunction_counit_heq adj)

/-- The tight projection preserves the identity adjunction. -/
@[simp]
theorem toTight_id (D : DblCat.{u, v, w, x}) :
    (Bicategory.Adjunction.id D).toTight = CategoryTheory.Adjunction.id :=
  eq_of_heq (DblCat.tight.ofCat_mapAdjunction_id_heq D)

/-- The loose-arrow projection preserves the identity adjunction. -/
@[simp]
theorem toLooseArrow_id (D : DblCat.{u, v, w, x}) :
    (Bicategory.Adjunction.id D).toLooseArrow = CategoryTheory.Adjunction.id :=
  eq_of_heq (DblCat.looseArrow.ofCat_mapAdjunction_id_heq D)

/-- The tight projection preserves composition of specified adjunctions. -/
@[simp]
theorem toTight_comp {K : DblCat.{u, v, w, x}} {F' : E ⟶ K} {G' : K ⟶ E}
    (adj : Bicategory.Adjunction F G) (adj' : Bicategory.Adjunction F' G') :
    (adj.comp adj').toTight = adj.toTight.comp adj'.toTight :=
  eq_of_heq (DblCat.tight.ofCat_mapAdjunction_comp_heq adj adj')

/-- The loose-arrow projection preserves composition of specified adjunctions. -/
@[simp]
theorem toLooseArrow_comp {K : DblCat.{u, v, w, x}} {F' : E ⟶ K} {G' : K ⟶ E}
    (adj : Bicategory.Adjunction F G) (adj' : Bicategory.Adjunction F' G') :
    (adj.comp adj').toLooseArrow = adj.toLooseArrow.comp adj'.toLooseArrow :=
  eq_of_heq (DblCat.looseArrow.ofCat_mapAdjunction_comp_heq adj adj')

/-- The loose-arrow projection is injective on specified adjunctions of double categories. -/
theorem toLooseArrow_injective :
    Function.Injective (toLooseArrow (F := F) (G := G)) := by
  intro adj₁ adj₂ h
  apply DblCat.looseArrow.toPseudofunctor.mapAdjunction_injective
  have hc := congrArg CategoryTheory.Adjunction.toCat h
  simp only [toLooseArrow_def] at hc
  exact (CategoryTheory.Adjunction.toCat_ofCat _).symm.trans
    (hc.trans (CategoryTheory.Adjunction.toCat_ofCat _))

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

private theorem looseArrow_conj_eq {A B : DblCat.{u, v, w, x}}
    {H₁ H₂ : A ⟶ B} {K₁ K₂ : looseArrow.obj A ⟶ looseArrow.obj B}
    {e₁ : looseArrow.map H₁ ≅ K₁} {e₂ : looseArrow.map H₂ ≅ K₂}
    (h₁ : looseArrow.map H₁ = K₁) (h₂ : looseArrow.map H₂ = K₂)
    (he₁ : e₁ = eqToIso h₁) (he₂ : e₂ = eqToIso h₂)
    (τ : H₁ ⟶ H₂) (α : K₁ ⟶ K₂)
    (h : τ.toPrelaxTightTrans.toLooseArrowNatTrans ≍ α.toNatTrans) :
    looseArrow.map₂ τ = e₁.hom ≫ α ≫ e₂.inv := by
  subst he₁ he₂
  rw [eqToIso.hom, eqToIso.inv, conj_eqToHom_iff_heq']
  exact (Cat.Hom₂.heq_iff_toNatTrans_heq h₁ h₂).mpr (by rwa [looseArrow_map₂_toNatTrans])

/-- Construct an adjunction of double categories from tight unit and counit transformations
whose loose-arrow natural transformations are the unit and counit of an ordinary adjunction. -/
def adjunctionOfLooseArrow (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    Bicategory.Adjunction F G :=
  looseArrow.toPseudofunctor.adjunctionOfMap η ε adj.toCat
    (looseArrow_conj_eq (looseArrow.map_id D) (looseArrow.map_comp F G)
      (looseArrow.mapId_eq_eqToIso D) (looseArrow.mapComp_eq_eqToIso F G) η adj.toCat.unit
      (by
        rw [← CategoryTheory.Adjunction.ofCat_unit, CategoryTheory.Adjunction.ofCat_toCat]
        exact heq_of_eq hη))
    (looseArrow_conj_eq (looseArrow.map_comp G F) (looseArrow.map_id E)
      (looseArrow.mapComp_eq_eqToIso G F) (looseArrow.mapId_eq_eqToIso E) ε adj.toCat.counit
      (by
        rw [← CategoryTheory.Adjunction.ofCat_counit, CategoryTheory.Adjunction.ofCat_toCat]
        exact heq_of_eq hε))

@[simp]
theorem adjunctionOfLooseArrow_unit (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    (adjunctionOfLooseArrow η ε adj hη hε).unit = η := by
  dsimp only [adjunctionOfLooseArrow]
  exact looseArrow.toPseudofunctor.adjunctionOfMap_unit _ _ _ _ _

@[simp]
theorem adjunctionOfLooseArrow_counit (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    (adjunctionOfLooseArrow η ε adj hη hε).counit = ε := by
  dsimp only [adjunctionOfLooseArrow]
  exact looseArrow.toPseudofunctor.adjunctionOfMap_counit _ _ _ _ _

/-- The loose-arrow projection recovers the ordinary adjunction used for reconstruction. -/
@[simp]
theorem toLooseArrow_adjunctionOfLooseArrow (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    (adjunctionOfLooseArrow η ε adj hη hε).toLooseArrow = adj := by
  dsimp only [Bicategory.Adjunction.toLooseArrow, adjunctionOfLooseArrow]
  exact (congrArg CategoryTheory.Adjunction.ofCat
    (looseArrow.toPseudofunctor.mapAdjunction_adjunctionOfMap _ _ adj.toCat _ _)).trans
      (CategoryTheory.Adjunction.ofCat_toCat adj)

/-- Two ordinary adjunctions underlying an adjunction of pseudo double categories, together
with lifts of their units and counits to tight transformations. The four projection equations
require the lifts to recover exactly the specified ordinary adjunctions. -/
structure AdjunctionData (F : D ⟶ E) (G : E ⟶ D) where
  /-- The adjunction on tight categories. -/
  tight : F.toFunctor ⊣ G.toFunctor
  /-- The adjunction on loose-arrow categories. -/
  looseArrow : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow
  /-- The lifted unit, compatible with the double functor comparison cells. -/
  unit : 𝟙 D ⟶ F ≫ G
  /-- The lifted counit, compatible with the double functor comparison cells. -/
  counit : G ≫ F ⟶ 𝟙 E
  /-- The tight projection of the lifted unit. -/
  unit_tight : unit.toPrelaxTightTrans.toNatTrans = tight.unit
  /-- The tight projection of the lifted counit. -/
  counit_tight : counit.toPrelaxTightTrans.toNatTrans = tight.counit
  /-- The loose-arrow projection of the lifted unit. -/
  unit_looseArrow : unit.toPrelaxTightTrans.toLooseArrowNatTrans = looseArrow.unit
  /-- The loose-arrow projection of the lifted counit. -/
  counit_looseArrow : counit.toPrelaxTightTrans.toLooseArrowNatTrans = looseArrow.counit

namespace AdjunctionData

attribute [simp] unit_tight counit_tight unit_looseArrow counit_looseArrow

/-- Reconstruct the double adjunction. Its triangle laws follow from the loose-arrow
adjunction, and its tight projection recovers the given tight adjunction. -/
def toAdjunction (A : AdjunctionData F G) : Bicategory.Adjunction F G :=
  adjunctionOfLooseArrow A.unit A.counit A.looseArrow A.unit_looseArrow A.counit_looseArrow

@[simp]
theorem toAdjunction_unit (A : AdjunctionData F G) : A.toAdjunction.unit = A.unit := by
  simp [toAdjunction]

@[simp]
theorem toAdjunction_counit (A : AdjunctionData F G) : A.toAdjunction.counit = A.counit := by
  simp [toAdjunction]

/-- The tight projection of the reconstructed double adjunction recovers the supplied ordinary
adjunction on tight categories. -/
@[simp]
theorem toTight_toAdjunction (A : AdjunctionData F G) : A.toAdjunction.toTight = A.tight := by
  apply CategoryTheory.Adjunction.ext
  simp

/-- The loose-arrow projection of the reconstructed double adjunction recovers the supplied
ordinary adjunction on loose-arrow categories. -/
@[simp]
theorem toLooseArrow_toAdjunction (A : AdjunctionData F G) :
    A.toAdjunction.toLooseArrow = A.looseArrow :=
  toLooseArrow_adjunctionOfLooseArrow _ _ _ _ _

/-- Postwhiskering the loose-arrow unit by the source projection equals prewhiskering the
tight unit by the source projection. -/
theorem looseArrow_unit_whiskerRight_src (A : AdjunctionData F G) :
    Functor.whiskerRight A.looseArrow.unit (PseudoDoubleCategory.src D) =
      Functor.whiskerLeft (PseudoDoubleCategory.src D) A.tight.unit := by
  rw [← A.unit_looseArrow, ← A.unit_tight]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_src A.unit.toPrelaxTightTrans

/-- Postwhiskering the loose-arrow unit by the target projection equals prewhiskering the
tight unit by the target projection. -/
theorem looseArrow_unit_whiskerRight_tgt (A : AdjunctionData F G) :
    Functor.whiskerRight A.looseArrow.unit (PseudoDoubleCategory.tgt D) =
      Functor.whiskerLeft (PseudoDoubleCategory.tgt D) A.tight.unit := by
  rw [← A.unit_looseArrow, ← A.unit_tight]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_tgt A.unit.toPrelaxTightTrans

/-- Postwhiskering the loose-arrow counit by the source projection equals prewhiskering the
tight counit by the source projection. -/
theorem looseArrow_counit_whiskerRight_src (A : AdjunctionData F G) :
    Functor.whiskerRight A.looseArrow.counit (PseudoDoubleCategory.src E) =
      Functor.whiskerLeft (PseudoDoubleCategory.src E) A.tight.counit := by
  rw [← A.counit_looseArrow, ← A.counit_tight]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_src A.counit.toPrelaxTightTrans

/-- Postwhiskering the loose-arrow counit by the target projection equals prewhiskering the
tight counit by the target projection. -/
theorem looseArrow_counit_whiskerRight_tgt (A : AdjunctionData F G) :
    Functor.whiskerRight A.looseArrow.counit (PseudoDoubleCategory.tgt E) =
      Functor.whiskerLeft (PseudoDoubleCategory.tgt E) A.tight.counit := by
  rw [← A.counit_looseArrow, ← A.counit_tight]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_tgt A.counit.toPrelaxTightTrans

/-- The unit of the loose-arrow adjunction has as its left frame the unit on tight objects. -/
@[simp]
theorem looseArrow_unit_app_left (A : AdjunctionData F G) (X : LooseArrow D) :
    (A.looseArrow.unit.app X).left = A.tight.unit.app X.src := by
  have h := NatTrans.congr_app A.looseArrow_unit_whiskerRight_src X
  dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    PseudoDoubleCategory.src_map, PseudoDoubleCategory.src_obj] at h
  exact h

/-- The unit of the loose-arrow adjunction has as its right frame the unit on tight objects. -/
@[simp]
theorem looseArrow_unit_app_right (A : AdjunctionData F G) (X : LooseArrow D) :
    (A.looseArrow.unit.app X).right = A.tight.unit.app X.tgt := by
  have h := NatTrans.congr_app A.looseArrow_unit_whiskerRight_tgt X
  dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    PseudoDoubleCategory.tgt_map, PseudoDoubleCategory.tgt_obj] at h
  exact h

/-- The counit of the loose-arrow adjunction has as its left frame the counit on tight objects. -/
@[simp]
theorem looseArrow_counit_app_left (A : AdjunctionData F G) (X : LooseArrow E) :
    (A.looseArrow.counit.app X).left = A.tight.counit.app X.src := by
  have h := NatTrans.congr_app A.looseArrow_counit_whiskerRight_src X
  dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    PseudoDoubleCategory.src_map, PseudoDoubleCategory.src_obj] at h
  exact h

/-- The counit of the loose-arrow adjunction has as its right frame the counit on tight objects. -/
@[simp]
theorem looseArrow_counit_app_right (A : AdjunctionData F G) (X : LooseArrow E) :
    (A.looseArrow.counit.app X).right = A.tight.counit.app X.tgt := by
  have h := NatTrans.congr_app A.looseArrow_counit_whiskerRight_tgt X
  dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    PseudoDoubleCategory.tgt_map, PseudoDoubleCategory.tgt_obj] at h
  exact h

end AdjunctionData

end TauCeti.DblCat

namespace CategoryTheory.Bicategory.Adjunction

open TauCeti

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

/-- Unpack a double adjunction into its ordinary adjunctions and tight unit and counit. -/
def toDoubleAdjunctionData (adj : Bicategory.Adjunction F G) : DblCat.AdjunctionData F G where
  tight := adj.toTight
  looseArrow := adj.toLooseArrow
  unit := adj.unit
  counit := adj.counit
  unit_tight := adj.toTight_unit.symm
  counit_tight := adj.toTight_counit.symm
  unit_looseArrow := adj.toLooseArrow_unit.symm
  counit_looseArrow := adj.toLooseArrow_counit.symm

@[simp]
theorem toDoubleAdjunctionData_unit (adj : Bicategory.Adjunction F G) :
    adj.toDoubleAdjunctionData.unit = adj.unit := (rfl)

@[simp]
theorem toDoubleAdjunctionData_counit (adj : Bicategory.Adjunction F G) :
    adj.toDoubleAdjunctionData.counit = adj.counit := (rfl)

@[simp]
theorem toDoubleAdjunctionData_tight (adj : Bicategory.Adjunction F G) :
    adj.toDoubleAdjunctionData.tight = adj.toTight := (rfl)

@[simp]
theorem toDoubleAdjunctionData_looseArrow (adj : Bicategory.Adjunction F G) :
    adj.toDoubleAdjunctionData.looseArrow = adj.toLooseArrow := (rfl)

/-- Reconstructing a double adjunction from its unpacked `AdjunctionData` recovers the original
double adjunction. -/
@[simp]
theorem toAdjunction_toDoubleAdjunctionData (adj : Bicategory.Adjunction F G) :
    adj.toDoubleAdjunctionData.toAdjunction = adj := by
  ext <;> simp

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

/-- Unpacking the reconstructed double adjunction recovers the full supplied `AdjunctionData`
bundle. -/
@[simp]
theorem AdjunctionData.toDoubleAdjunctionData_toAdjunction (A : AdjunctionData F G) :
    A.toAdjunction.toDoubleAdjunctionData = A := by
  apply (AdjunctionData.mk.injEq ..).mpr
  exact ⟨A.toTight_toAdjunction, A.toLooseArrow_toAdjunction,
    A.toAdjunction_unit, A.toAdjunction_counit⟩

/-- All adjunction data are determined by the lifted unit. -/
@[ext]
theorem AdjunctionData.ext {A B : AdjunctionData F G} (hu : A.unit = B.unit) : A = B := by
  apply (Function.LeftInverse.injective
    AdjunctionData.toDoubleAdjunctionData_toAdjunction)
  apply Bicategory.Adjunction.ext_of_unit
  simpa only [AdjunctionData.toAdjunction_unit] using hu

/-- Adjunctions in the bicategory of pseudo double categories are precisely pairs of ordinary
adjunctions with a single tight unit and a single tight counit, each projecting to the
corresponding transformations of both ordinary adjunctions. -/
def adjunctionDataEquiv : Bicategory.Adjunction F G ≃ AdjunctionData F G where
  toFun := Bicategory.Adjunction.toDoubleAdjunctionData
  invFun := AdjunctionData.toAdjunction
  left_inv := Bicategory.Adjunction.toAdjunction_toDoubleAdjunctionData
  right_inv := AdjunctionData.toDoubleAdjunctionData_toAdjunction

@[simp]
theorem adjunctionDataEquiv_apply (adj : Bicategory.Adjunction F G) :
    adjunctionDataEquiv adj = adj.toDoubleAdjunctionData := (rfl)

@[simp]
theorem adjunctionDataEquiv_symm_apply (A : AdjunctionData F G) :
    adjunctionDataEquiv.symm A = A.toAdjunction := (rfl)

end TauCeti.DblCat
