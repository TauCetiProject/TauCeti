/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Forget
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import TauCeti.CategoryTheory.Bicategory.Adjunction.OfMap

/-!
# Adjunctions of pseudo double categories

An adjunction of pseudo double functors induces ordinary adjunctions on tight categories and
on categories of loose arrows. Conversely, ordinary adjunctions with units and counits lifted
to tight transformations determine an adjunction of double categories. The triangle identities
can be checked on loose arrows, because that projection is locally faithful.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §4.1.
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

@[simp]
theorem toTight_unit (adj : Bicategory.Adjunction F G) :
    adj.toTight.unit = adj.unit.toPrelaxTightTrans.toNatTrans := by
  dsimp only [toTight, CategoryTheory.Adjunction.ofCat]
  rw [StrictPseudofunctor.mapAdjunction_unit']
  apply NatTrans.ext
  funext X
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app,
    DblCat.tight_map₂_toNatTrans]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

@[simp]
theorem toTight_counit (adj : Bicategory.Adjunction F G) :
    adj.toTight.counit = adj.counit.toPrelaxTightTrans.toNatTrans := by
  dsimp only [toTight, CategoryTheory.Adjunction.ofCat]
  rw [StrictPseudofunctor.mapAdjunction_counit']
  apply NatTrans.ext
  funext X
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app,
    DblCat.tight_map₂_toNatTrans]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

@[simp]
theorem toLooseArrow_unit (adj : Bicategory.Adjunction F G) :
    adj.toLooseArrow.unit = adj.unit.toPrelaxTightTrans.toLooseArrowNatTrans := by
  dsimp only [toLooseArrow, CategoryTheory.Adjunction.ofCat]
  rw [StrictPseudofunctor.mapAdjunction_unit']
  apply NatTrans.ext
  funext X
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app,
    DblCat.looseArrow_map₂_toNatTrans]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

@[simp]
theorem toLooseArrow_counit (adj : Bicategory.Adjunction F G) :
    adj.toLooseArrow.counit = adj.counit.toPrelaxTightTrans.toLooseArrowNatTrans := by
  dsimp only [toLooseArrow, CategoryTheory.Adjunction.ofCat]
  rw [StrictPseudofunctor.mapAdjunction_counit']
  apply NatTrans.ext
  funext X
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app,
    DblCat.looseArrow_map₂_toNatTrans]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

private theorem looseArrow_map_unit (η : 𝟙 D ⟶ F ≫ G)
    (θ : 𝟭 (LooseArrow D) ⟶ F.toPrelaxDoubleFunctor.mapLooseArrow ⋙
      G.toPrelaxDoubleFunctor.mapLooseArrow)
    (h : η.toPrelaxTightTrans.toLooseArrowNatTrans = θ) :
    looseArrow.map₂ η = (looseArrow.mapId D).hom ≫ θ.toCatHom₂ ≫
      (looseArrow.mapComp F G).inv := by
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  -- The bundled loose-arrow categories compute to the categories underlying `θ`.
  erw [conj_eqToHom_iff_heq' _ _ (looseArrow.map_id D)
    (looseArrow.map_comp F G).symm]
  exact heq_of_eq (congrArg NatTrans.toCatHom₂ h)

private theorem looseArrow_map_counit (ε : G ≫ F ⟶ 𝟙 E)
    (θ : G.toPrelaxDoubleFunctor.mapLooseArrow ⋙ F.toPrelaxDoubleFunctor.mapLooseArrow ⟶
      𝟭 (LooseArrow E))
    (h : ε.toPrelaxTightTrans.toLooseArrowNatTrans = θ) :
    looseArrow.map₂ ε = (looseArrow.mapComp G F).hom ≫ θ.toCatHom₂ ≫
      (looseArrow.mapId E).inv := by
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  -- The bundled loose-arrow categories compute to the categories underlying `θ`.
  erw [conj_eqToHom_iff_heq' _ _ (looseArrow.map_comp G F)
    (looseArrow.map_id E).symm]
  exact heq_of_eq (congrArg NatTrans.toCatHom₂ h)

/-- Construct an adjunction of double categories from tight unit and counit transformations
whose loose-arrow natural transformations are the unit and counit of an ordinary adjunction. -/
def adjunctionOfLooseArrow (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    Bicategory.Adjunction F G :=
  looseArrow.toPseudofunctor.adjunctionOfMap η ε adj.toCat
    (looseArrow_map_unit η adj.unit hη) (looseArrow_map_counit ε adj.counit hε)

@[simp]
theorem adjunctionOfLooseArrow_unit (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    (adjunctionOfLooseArrow η ε adj hη hε).unit = η :=
  looseArrow.toPseudofunctor.adjunctionOfMap_unit η ε adj.toCat
    (looseArrow_map_unit η adj.unit hη) (looseArrow_map_counit ε adj.counit hε)

@[simp]
theorem adjunctionOfLooseArrow_counit (η : 𝟙 D ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 E)
    (adj : F.toPrelaxDoubleFunctor.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hη : η.toPrelaxTightTrans.toLooseArrowNatTrans = adj.unit)
    (hε : ε.toPrelaxTightTrans.toLooseArrowNatTrans = adj.counit) :
    (adjunctionOfLooseArrow η ε adj hη hε).counit = ε :=
  looseArrow.toPseudofunctor.adjunctionOfMap_counit η ε adj.toCat
    (looseArrow_map_unit η adj.unit hη) (looseArrow_map_counit ε adj.counit hε)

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

/-- The ordinary adjunctions in the data are determined by the lifted unit and counit. -/
@[ext]
theorem ext {A B : AdjunctionData F G} (hu : A.unit = B.unit) (hc : A.counit = B.counit) :
    A = B := by
  have ht : A.tight = B.tight := CategoryTheory.Adjunction.ext
    (A.unit_tight.symm.trans ((congrArg (fun η ↦ η.toPrelaxTightTrans.toNatTrans) hu).trans
      B.unit_tight))
  have hl : A.looseArrow = B.looseArrow := CategoryTheory.Adjunction.ext
    (A.unit_looseArrow.symm.trans
      ((congrArg (fun η ↦ η.toPrelaxTightTrans.toLooseArrowNatTrans) hu).trans
        B.unit_looseArrow))
  cases A
  cases B
  cases ht
  cases hl
  cases hu
  cases hc
  rfl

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

@[simp]
theorem toAdjunction_toTight (A : AdjunctionData F G) : A.toAdjunction.toTight = A.tight := by
  apply CategoryTheory.Adjunction.ext
  simp [A.unit_tight]

@[simp]
theorem toAdjunction_toLooseArrow (A : AdjunctionData F G) :
    A.toAdjunction.toLooseArrow = A.looseArrow := by
  apply CategoryTheory.Adjunction.ext
  simp [A.unit_looseArrow]

/-- The unit of the loose-arrow adjunction has as its left frame the unit on tight objects. -/
@[simp]
theorem unit_left (A : AdjunctionData F G) (X : LooseArrow D) :
    (A.looseArrow.unit.app X).left = A.tight.unit.app X.src := by
  rw [← A.unit_looseArrow, ← A.unit_tight, PrelaxTightTrans.toLooseArrowNatTrans_app]

/-- The unit of the loose-arrow adjunction has as its right frame the unit on tight objects. -/
@[simp]
theorem unit_right (A : AdjunctionData F G) (X : LooseArrow D) :
    (A.looseArrow.unit.app X).right = A.tight.unit.app X.tgt := by
  rw [← A.unit_looseArrow, ← A.unit_tight, PrelaxTightTrans.toLooseArrowNatTrans_app]

/-- The counit of the loose-arrow adjunction has as its left frame the counit on tight objects. -/
@[simp]
theorem counit_left (A : AdjunctionData F G) (X : LooseArrow E) :
    (A.looseArrow.counit.app X).left = A.tight.counit.app X.src := by
  rw [← A.counit_looseArrow, ← A.counit_tight, PrelaxTightTrans.toLooseArrowNatTrans_app]

/-- The counit of the loose-arrow adjunction has as its right frame the counit on tight objects. -/
@[simp]
theorem counit_right (A : AdjunctionData F G) (X : LooseArrow E) :
    (A.looseArrow.counit.app X).right = A.tight.counit.app X.tgt := by
  rw [← A.counit_looseArrow, ← A.counit_tight, PrelaxTightTrans.toLooseArrowNatTrans_app]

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

@[simp]
theorem toDoubleAdjunctionData_toAdjunction (adj : Bicategory.Adjunction F G) :
    adj.toDoubleAdjunctionData.toAdjunction = adj := by
  ext <;> simp

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

@[simp]
theorem AdjunctionData.toAdjunction_toDoubleAdjunctionData (A : AdjunctionData F G) :
    A.toAdjunction.toDoubleAdjunctionData = A := by
  ext <;> simp

/-- Adjunctions in the bicategory of pseudo double categories are precisely pairs of ordinary
adjunctions whose units and counits lift to tight transformations. -/
def adjunctionDataEquiv : Bicategory.Adjunction F G ≃ AdjunctionData F G where
  toFun := Bicategory.Adjunction.toDoubleAdjunctionData
  invFun := AdjunctionData.toAdjunction
  left_inv := Bicategory.Adjunction.toDoubleAdjunctionData_toAdjunction
  right_inv := AdjunctionData.toAdjunction_toDoubleAdjunctionData

@[simp]
theorem adjunctionDataEquiv_apply (adj : Bicategory.Adjunction F G) :
    adjunctionDataEquiv adj = adj.toDoubleAdjunctionData := (rfl)

@[simp]
theorem adjunctionDataEquiv_symm_apply (A : AdjunctionData F G) :
    adjunctionDataEquiv.symm A = A.toAdjunction := (rfl)

end TauCeti.DblCat
