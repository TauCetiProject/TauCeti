/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

/-!
# Single complexes and maps into them

The single complex `(HomologicalComplex.single C c j).obj A` is zero away from degree `j`, so
every chain map into it vanishes in the degrees `i ≠ j`
(`HomologicalComplex.Hom.to_single_f_eq_zero`). For instance, an augmentation
`K ⟶ (ChainComplex.single₀ C).obj A` vanishes in positive degrees.
A property invariant under isomorphism and containing zero
holds termwise on the single complex of any object satisfying it
(`CategoryTheory.ObjectProperty.prop_single_obj_X`).

A complex which vanishes outside degree `j` is isomorphic to the single complex on its term of
degree `j` (`HomologicalComplex.isoSingle`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}

/-- Every chain map into the single complex on `A` in degree `j` vanishes in degrees `i ≠ j`,
since its target does. -/
@[simp]
lemma Hom.to_single_f_eq_zero {K : HomologicalComplex C c} {j : ι} {A : C}
    (f : K ⟶ (single C c j).obj A) {i : ι} (hi : i ≠ j) : f.f i = 0 :=
  (isZero_single_obj_X c j A i hi).eq_of_tgt _ _

/-- The identifications of `A` and `B` with the terms of degree `i = j` of the single complexes on
them are natural. -/
@[reassoc]
lemma singleObjXIsoOfEq_inv_comp_single_map_f {A B : C} (f : A ⟶ B) {i j : ι} (hi : i = j) :
    (singleObjXIsoOfEq c j A i hi).inv ≫ ((single C c j).map f).f i =
      f ≫ (singleObjXIsoOfEq c j B i hi).inv := by
  subst hi
  rw [single_map_f_self]
  exact Iso.inv_hom_id_assoc (singleObjXSelf c i A) _

/-- A complex `K` which vanishes outside degree `j` is isomorphic to the single complex on `K.X j`
in degree `j`. The hypothesis on the differential from degree `j` to itself is automatic when the
complex shape does not relate `j` to itself. -/
noncomputable def isoSingle (K : HomologicalComplex C c) (j : ι)
    (hK : ∀ i, i ≠ j → IsZero (K.X i)) (hd : K.d j j = 0) : K ≅ (single C c j).obj (K.X j) where
  hom := mkHomToSingle (𝟙 _) fun i _ ↦ by
    by_cases hi : i = j
    · subst hi; simp [hd]
    · exact (hK i hi).eq_of_src _ _
  inv := mkHomFromSingle (𝟙 _) fun i _ ↦ by
    by_cases hi : i = j
    · subst hi; simp [hd]
    · exact (hK i hi).eq_of_tgt _ _
  hom_inv_id := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · exact (hK i hi).eq_of_src _ _

/-- In degree `j` the isomorphism `K.isoSingle j` is the identification of `K.X j` with the term of
degree `j` of the single complex. -/
@[simp]
lemma isoSingle_hom_f_self (K : HomologicalComplex C c) (j : ι)
    (hK : ∀ i, i ≠ j → IsZero (K.X i)) (hd : K.d j j = 0) :
    (K.isoSingle j hK hd).hom.f j = (singleObjXSelf c j (K.X j)).inv := by
  simp [isoSingle]

/-- In degree `j` the inverse of `K.isoSingle j` is the identification of the term of degree `j` of
the single complex with `K.X j`. -/
@[simp]
lemma isoSingle_inv_f_self (K : HomologicalComplex C c) (j : ι)
    (hK : ∀ i, i ≠ j → IsZero (K.X i)) (hd : K.d j j = 0) :
    (K.isoSingle j hK hd).inv.f j = (singleObjXSelf c j (K.X j)).hom := by
  simp [isoSingle]

end HomologicalComplex

/-- If `P` contains zero and is invariant under isomorphism, placing an object of `P` in a
single degree gives a complex all of whose terms satisfy `P`. -/
lemma CategoryTheory.ObjectProperty.prop_single_obj_X {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] {ι : Type*} [DecidableEq ι]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (c : ComplexShape ι) (n : ι) {B : C} (hB : P B) (k : ι) :
    P (((HomologicalComplex.single C c n).obj B).X k) := by
  by_cases hk : k = n
  · subst k
    exact P.prop_of_iso (HomologicalComplex.singleObjXSelf c n B).symm hB
  · exact P.prop_of_isZero (HomologicalComplex.isZero_single_obj_X c n B k hk)
