/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Adjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Equivalences of pseudo double categories

An equivalence of pseudo double categories induces equivalences on tight categories and on
categories of loose arrows, with the same unit and counit under the source and target
projections. Conversely, a specified double adjunction upgrades to an equivalence as soon as
its functor on loose arrows is an equivalence. Invertibility on tight objects follows by
evaluating at loose identities.

`DblCat.EquivalenceData` packages the existing compatible ordinary adjunctions with this
invertibility condition. Its reconstruction and unpacking are inverse, including the specified
units and counits. It presupposes a pseudo double functor in each direction; it does not
construct a pseudo inverse from ordinary inverse functors alone.

A strict isomorphism `PseudoDoubleIso` induces an adjoint equivalence in `DblCat` via
`PseudoDoubleIso.toDoubleEquivalence`, with equality isomorphisms as unit and counit.
This construction commutes with taking the inverse (`PseudoDoubleIso.toDoubleEquivalence_symm`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 7.8.
-/

public section

universe u v w x

namespace CategoryTheory.Bicategory.Adjunction

open TauCeti CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

/-- Upgrade a specified double adjunction to an equivalence when its loose-arrow functor is
an equivalence. The unit and counit are those of the given adjunction. -/
-- Exposed so the forward and inverse functors compute in the types of the unit and counit.
@[expose]
noncomputable def toDoubleEquivalence (adj : Bicategory.Adjunction F G)
    [F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence] : Bicategory.Equivalence D E := by
  have hu : IsIso adj.toLooseArrow.unit := inferInstance
  have hc : IsIso adj.toLooseArrow.counit := inferInstance
  have : IsIso adj.unit :=
    (PseudoDoubleFunctor.isIso_toLooseArrowNatTrans_iff adj.unit).mp (by
      rw [← adj.toLooseArrow_unit]
      exact hu)
  have : IsIso adj.counit :=
    (PseudoDoubleFunctor.isIso_toLooseArrowNatTrans_iff adj.counit).mp (by
      rw [← adj.toLooseArrow_counit]
      exact hc)
  exact
    { hom := F
      inv := G
      unit := asIso adj.unit
      counit := asIso adj.counit
      left_triangle := Iso.ext adj.left_triangle }

@[simp]
theorem toDoubleEquivalence_hom (adj : Bicategory.Adjunction F G)
    [F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence] :
    adj.toDoubleEquivalence.hom = F := (rfl)

@[simp]
theorem toDoubleEquivalence_inv (adj : Bicategory.Adjunction F G)
    [F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence] :
    adj.toDoubleEquivalence.inv = G := (rfl)

@[simp]
theorem toDoubleEquivalence_unit_hom (adj : Bicategory.Adjunction F G)
    [F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence] :
    adj.toDoubleEquivalence.unit.hom = adj.unit := (rfl)

@[simp]
theorem toDoubleEquivalence_counit_hom (adj : Bicategory.Adjunction F G)
    [F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence] :
    adj.toDoubleEquivalence.counit.hom = adj.counit := (rfl)

/-- Upgrading a double adjunction does not change the specified adjunction. -/
@[simp]
theorem toDoubleEquivalence_adj (adj : Bicategory.Adjunction F G)
    [F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence] :
    adj.toDoubleEquivalence.adj = adj := by
  exact Bicategory.Adjunction.ext adj.toDoubleEquivalence_unit_hom
    adj.toDoubleEquivalence_counit_hom

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

/-- Compatible ordinary adjunctions underlying a double equivalence. The inverse is already a
pseudo double functor, and the shared unit and counit are tight transformations. Only the
loose-arrow functor needs an equivalence assumption: it detects invertibility of both lifts. -/
structure EquivalenceData (F : D ⟶ E) (G : E ⟶ D) extends AdjunctionData F G where
  /-- The forward functor on loose-arrow categories is an equivalence. -/
  isEquivalence_looseArrow : F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence

namespace EquivalenceData

/-- Reconstruct an equivalence from compatible ordinary adjunctions and the equivalence of
their loose-arrow functor. -/
-- Exposed so the types of the unit and counit formulas recover the supplied functors.
@[expose]
noncomputable def toEquivalence (A : EquivalenceData F G) : Bicategory.Equivalence D E :=
  let _ := A.isEquivalence_looseArrow
  A.toAdjunctionData.toAdjunction.toDoubleEquivalence

@[simp]
theorem toEquivalence_hom (A : EquivalenceData F G) : A.toEquivalence.hom = F :=
  (rfl)

@[simp]
theorem toEquivalence_inv (A : EquivalenceData F G) : A.toEquivalence.inv = G :=
  (rfl)

@[simp]
theorem toEquivalence_unit_hom (A : EquivalenceData F G) :
    A.toEquivalence.unit.hom = A.unit := by
  have := A.isEquivalence_looseArrow
  exact (Bicategory.Adjunction.toDoubleEquivalence_unit_hom A.toAdjunctionData.toAdjunction).trans
    (AdjunctionData.toAdjunction_unit _)

@[simp]
theorem toEquivalence_counit_hom (A : EquivalenceData F G) :
    A.toEquivalence.counit.hom = A.counit := by
  have := A.isEquivalence_looseArrow
  exact (Bicategory.Adjunction.toDoubleEquivalence_counit_hom A.toAdjunctionData.toAdjunction).trans
    (AdjunctionData.toAdjunction_counit _)

/-- The reconstructed equivalence has exactly the supplied double adjunction. -/
@[simp]
theorem toEquivalence_adj (A : EquivalenceData F G) :
    A.toEquivalence.adj = A.toAdjunctionData.toAdjunction := by
  have := A.isEquivalence_looseArrow
  dsimp only [toEquivalence]
  exact Bicategory.Adjunction.toDoubleEquivalence_adj _

/-- Equivalence data with fixed forward and inverse functors are determined by the shared
tight unit. In particular, the equivalence condition adds no unconstrained data. -/
@[ext]
theorem ext {A B : EquivalenceData F G} (h : A.unit = B.unit) : A = B := by
  have hA : A.toAdjunctionData = B.toAdjunctionData := AdjunctionData.ext h
  cases A
  cases B
  cases hA
  rfl

end EquivalenceData

end TauCeti.DblCat

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- The unit of the induced ordinary adjunction on tight categories is invertible. -/
instance isIso_toTight_unit (e : Bicategory.Equivalence D E) : IsIso e.adj.toTight.unit := by
  rw [Adjunction.toTight_unit]
  have := (PseudoDoubleFunctor.isIso_toPrelaxTightTrans_iff e.unit.hom).mpr inferInstance
  exact PrelaxTightTrans.isIso_toNatTrans e.unit.hom.toPrelaxTightTrans

/-- The counit of the induced ordinary adjunction on tight categories is invertible. -/
instance isIso_toTight_counit (e : Bicategory.Equivalence D E) :
    IsIso e.adj.toTight.counit := by
  rw [Adjunction.toTight_counit]
  have := (PseudoDoubleFunctor.isIso_toPrelaxTightTrans_iff e.counit.hom).mpr inferInstance
  exact PrelaxTightTrans.isIso_toNatTrans e.counit.hom.toPrelaxTightTrans

/-- The unit of the induced ordinary adjunction on loose-arrow categories is invertible. -/
instance isIso_toLooseArrow_unit (e : Bicategory.Equivalence D E) :
    IsIso e.adj.toLooseArrow.unit := by
  rw [Adjunction.toLooseArrow_unit]
  exact (PseudoDoubleFunctor.isIso_toLooseArrowNatTrans_iff e.unit.hom).mpr inferInstance

/-- The counit of the induced ordinary adjunction on loose-arrow categories is invertible. -/
instance isIso_toLooseArrow_counit (e : Bicategory.Equivalence D E) :
    IsIso e.adj.toLooseArrow.counit := by
  rw [Adjunction.toLooseArrow_counit]
  exact (PseudoDoubleFunctor.isIso_toLooseArrowNatTrans_iff e.counit.hom).mpr inferInstance

/-- The equivalence on tight categories underlying a double equivalence. -/
-- Exposed so the endpoint functors of the unit and counit formulas compute.
@[expose]
noncomputable def toTight (e : Bicategory.Equivalence D E) : CategoryTheory.Equivalence D E :=
  e.adj.toTight.toEquivalence

/-- The equivalence on loose-arrow categories underlying a double equivalence. -/
-- Exposed so the endpoint functors of the unit and counit formulas compute.
@[expose]
noncomputable def toLooseArrow (e : Bicategory.Equivalence D E) : LooseArrow D ≌ LooseArrow E :=
  e.adj.toLooseArrow.toEquivalence

@[simp]
theorem toTight_functor (e : Bicategory.Equivalence D E) :
    e.toTight.functor = e.hom.toFunctor := (rfl)

@[simp]
theorem toTight_inverse (e : Bicategory.Equivalence D E) :
    e.toTight.inverse = e.inv.toFunctor := (rfl)

@[simp]
theorem toLooseArrow_functor (e : Bicategory.Equivalence D E) :
    e.toLooseArrow.functor = e.hom.toPrelaxDoubleFunctor.mapLooseArrow := (rfl)

@[simp]
theorem toLooseArrow_inverse (e : Bicategory.Equivalence D E) :
    e.toLooseArrow.inverse = e.inv.toPrelaxDoubleFunctor.mapLooseArrow := (rfl)

/-- The tight equivalence retains the tight natural transformation of the unit. -/
@[simp]
theorem toTight_unitIso_hom (e : Bicategory.Equivalence D E) :
    e.toTight.unitIso.hom = e.unit.hom.toPrelaxTightTrans.toNatTrans := by
  ext a
  exact (CategoryTheory.Adjunction.toEquivalence_unitIso_hom_app _ a).trans
    (NatTrans.congr_app e.adj.toTight_unit a)

/-- The tight equivalence retains the tight natural transformation of the counit. -/
@[simp]
theorem toTight_counitIso_hom (e : Bicategory.Equivalence D E) :
    e.toTight.counitIso.hom = e.counit.hom.toPrelaxTightTrans.toNatTrans := by
  ext a
  exact (CategoryTheory.Adjunction.toEquivalence_counitIso_hom_app _ a).trans
    (NatTrans.congr_app e.adj.toTight_counit a)

/-- The loose-arrow equivalence retains the natural transformation of the unit. -/
@[simp]
theorem toLooseArrow_unitIso_hom (e : Bicategory.Equivalence D E) :
    e.toLooseArrow.unitIso.hom = e.unit.hom.toPrelaxTightTrans.toLooseArrowNatTrans := by
  apply NatTrans.ext
  funext m
  exact (CategoryTheory.Adjunction.toEquivalence_unitIso_hom_app _ m).trans
    (NatTrans.congr_app e.adj.toLooseArrow_unit m)

/-- The loose-arrow equivalence retains the natural transformation of the counit. -/
@[simp]
theorem toLooseArrow_counitIso_hom (e : Bicategory.Equivalence D E) :
    e.toLooseArrow.counitIso.hom = e.counit.hom.toPrelaxTightTrans.toLooseArrowNatTrans := by
  apply NatTrans.ext
  funext m
  exact (CategoryTheory.Adjunction.toEquivalence_counitIso_hom_app _ m).trans
    (NatTrans.congr_app e.adj.toLooseArrow_counit m)

/-- The source projection carries the loose-arrow unit to the tight unit. -/
theorem toLooseArrow_unitIso_hom_whiskerRight_src (e : Bicategory.Equivalence D E) :
    Functor.whiskerRight e.toLooseArrow.unitIso.hom (PseudoDoubleCategory.src D) =
      Functor.whiskerLeft (PseudoDoubleCategory.src D) e.toTight.unitIso.hom := by
  rw [toLooseArrow_unitIso_hom, toTight_unitIso_hom]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_src _

/-- The target projection carries the loose-arrow unit to the tight unit. -/
theorem toLooseArrow_unitIso_hom_whiskerRight_tgt (e : Bicategory.Equivalence D E) :
    Functor.whiskerRight e.toLooseArrow.unitIso.hom (PseudoDoubleCategory.tgt D) =
      Functor.whiskerLeft (PseudoDoubleCategory.tgt D) e.toTight.unitIso.hom := by
  rw [toLooseArrow_unitIso_hom, toTight_unitIso_hom]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_tgt _

/-- The source projection carries the loose-arrow counit to the tight counit. -/
theorem toLooseArrow_counitIso_hom_whiskerRight_src (e : Bicategory.Equivalence D E) :
    Functor.whiskerRight e.toLooseArrow.counitIso.hom (PseudoDoubleCategory.src E) =
      Functor.whiskerLeft (PseudoDoubleCategory.src E) e.toTight.counitIso.hom := by
  rw [toLooseArrow_counitIso_hom, toTight_counitIso_hom]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_src _

/-- The target projection carries the loose-arrow counit to the tight counit. -/
theorem toLooseArrow_counitIso_hom_whiskerRight_tgt (e : Bicategory.Equivalence D E) :
    Functor.whiskerRight e.toLooseArrow.counitIso.hom (PseudoDoubleCategory.tgt E) =
      Functor.whiskerLeft (PseudoDoubleCategory.tgt E) e.toTight.counitIso.hom := by
  rw [toLooseArrow_counitIso_hom, toTight_counitIso_hom]
  exact PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight_tgt _

/-- Unpack a double equivalence into compatible ordinary adjunctions and an equivalence of
loose-arrow categories. -/
noncomputable def toDoubleEquivalenceData (e : Bicategory.Equivalence D E) :
    DblCat.EquivalenceData e.hom e.inv where
  toAdjunctionData := e.adj.toDoubleAdjunctionData
  isEquivalence_looseArrow := by
    rw [← e.toLooseArrow_functor]
    infer_instance

@[simp]
theorem toDoubleEquivalenceData_toAdjunctionData (e : Bicategory.Equivalence D E) :
    e.toDoubleEquivalenceData.toAdjunctionData = e.adj.toDoubleAdjunctionData := (rfl)

/-- The lifted unit of an unpacked double equivalence is the forward morphism of its unit
isomorphism. -/
theorem toDoubleEquivalenceData_unit (e : Bicategory.Equivalence D E) :
    e.toDoubleEquivalenceData.unit = e.unit.hom := by
  simp

/-- The lifted counit of an unpacked double equivalence is the forward morphism of its counit
isomorphism. -/
theorem toDoubleEquivalenceData_counit (e : Bicategory.Equivalence D E) :
    e.toDoubleEquivalenceData.counit = e.counit.hom := by
  simp

/-- Reconstructing an unpacked double equivalence recovers the original specified equivalence. -/
@[simp]
theorem toEquivalence_toDoubleEquivalenceData (e : Bicategory.Equivalence D E) :
    e.toDoubleEquivalenceData.toEquivalence = e := by
  apply Bicategory.Equivalence.ext (DblCat.EquivalenceData.toEquivalence_hom _)
    (DblCat.EquivalenceData.toEquivalence_inv _)
  · exact heq_of_eq (Iso.ext ((DblCat.EquivalenceData.toEquivalence_unit_hom _).trans
      e.toDoubleEquivalenceData_unit))
  · exact heq_of_eq (Iso.ext ((DblCat.EquivalenceData.toEquivalence_counit_hom _).trans
      e.toDoubleEquivalenceData_counit))

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}} {F : D ⟶ E} {G : E ⟶ D}

/-- Unpacking a reconstructed equivalence recovers all the supplied compatible data. -/
@[simp]
theorem EquivalenceData.toDoubleEquivalenceData_toEquivalence (A : EquivalenceData F G) :
    A.toEquivalence.toDoubleEquivalenceData = A := by
  apply EquivalenceData.ext
  exact (Bicategory.Equivalence.toDoubleEquivalenceData_unit _).trans
    A.toEquivalence_unit_hom

/-- Specified double equivalences are exactly compatible ordinary adjunctions, with an
equivalence on loose arrows, for a pair of pseudo double functors. -/
noncomputable def equivalenceDataEquiv :
    Bicategory.Equivalence D E ≃ Σ F : D ⟶ E, Σ G : E ⟶ D, EquivalenceData F G where
  toFun e := ⟨e.hom, e.inv, e.toDoubleEquivalenceData⟩
  invFun A := A.2.2.toEquivalence
  left_inv := Bicategory.Equivalence.toEquivalence_toDoubleEquivalenceData
  right_inv A := by
    rcases A with ⟨F, G, A⟩
    exact congrArg (fun A : EquivalenceData F G ↦
      (⟨F, G, A⟩ : Σ F : D ⟶ E, Σ G : E ⟶ D, EquivalenceData F G))
      A.toDoubleEquivalenceData_toEquivalence

@[simp]
theorem equivalenceDataEquiv_apply (e : Bicategory.Equivalence D E) :
    equivalenceDataEquiv e = ⟨e.hom, e.inv, e.toDoubleEquivalenceData⟩ := (rfl)

@[simp]
theorem equivalenceDataEquiv_symm_apply
    (A : Σ F : D ⟶ E, Σ G : E ⟶ D, EquivalenceData F G) :
    equivalenceDataEquiv.symm A = A.2.2.toEquivalence := (rfl)

/-- A pseudo double functor is the forward part of an equivalence precisely when it admits
compatible ordinary adjunctions with a pseudo inverse and is an equivalence on loose arrows. -/
theorem exists_equivalence_hom_eq_iff (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      ∃ G : E ⟶ D, Nonempty (EquivalenceData F G) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.inv, ⟨e.toDoubleEquivalenceData⟩⟩
  · rintro ⟨G, ⟨A⟩⟩
    exact ⟨A.toEquivalence, A.toEquivalence_hom⟩

end TauCeti.DblCat

namespace TauCeti.PseudoDoubleIso

open CategoryTheory Bicategory

/-- A strict isomorphism of pseudo double categories induces an adjoint equivalence in
`DblCat`. -/
-- Exposed so `hom` and `inv` reduce definitionally in adjunction types.
@[expose]
def toDoubleEquivalence {D E : DblCat.{u, v, w, x}} (e : PseudoDoubleIso D E) :
    Bicategory.Equivalence D E where
  hom := e.hom.toPseudoDoubleFunctor
  inv := e.inv.toPseudoDoubleFunctor
  unit := eqToIso <| StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor.symm.trans
    ((congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor e.hom_inv_id).symm.trans
      (StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor e.hom e.inv))
  counit := eqToIso <| (StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor e.inv e.hom).symm.trans
    ((congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor e.inv_hom_id).trans
      StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor)
  left_triangle := by
    ext
    simp [Bicategory.leftZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]

@[simp]
theorem toDoubleEquivalence_hom {D E : DblCat.{u, v, w, x}} (e : PseudoDoubleIso D E) :
    e.toDoubleEquivalence.hom = e.hom.toPseudoDoubleFunctor :=
  (rfl)

@[simp]
theorem toDoubleEquivalence_inv {D E : DblCat.{u, v, w, x}} (e : PseudoDoubleIso D E) :
    e.toDoubleEquivalence.inv = e.inv.toPseudoDoubleFunctor :=
  (rfl)

@[simp]
theorem toDoubleEquivalence_unit {D E : DblCat.{u, v, w, x}} (e : PseudoDoubleIso D E) :
    e.toDoubleEquivalence.unit = eqToIso
      (StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor.symm.trans
        ((congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor e.hom_inv_id).symm.trans
          (StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor e.hom e.inv))) :=
  (rfl)

@[simp]
theorem toDoubleEquivalence_counit {D E : DblCat.{u, v, w, x}} (e : PseudoDoubleIso D E) :
    e.toDoubleEquivalence.counit = eqToIso
      ((StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor e.inv e.hom).symm.trans
        ((congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor e.inv_hom_id).trans
          StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor)) :=
  (rfl)

@[simp]
theorem toDoubleEquivalence_symm {D E : DblCat.{u, v, w, x}} (e : PseudoDoubleIso D E) :
    e.symm.toDoubleEquivalence = e.toDoubleEquivalence.symm := by
  apply Bicategory.Equivalence.ext (by simp) (by simp)
  · simp only [Bicategory.Equivalence.symm_unit, toDoubleEquivalence_unit,
      toDoubleEquivalence_counit]
    congr 1 <;> simp [← StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor,
      e.inv_hom_id]
  · simp only [Bicategory.Equivalence.symm_counit, toDoubleEquivalence_unit,
      toDoubleEquivalence_counit]
    congr 1 <;> simp [← StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor,
      e.hom_inv_id]

end TauCeti.PseudoDoubleIso
