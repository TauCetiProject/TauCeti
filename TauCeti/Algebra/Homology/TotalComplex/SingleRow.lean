/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly

/-!
# A cochain complex in row zero

The double complex `CochainComplex.singleRow` has the given complex in row zero and
zero elsewhere. In a preadditive category with a zero object, its total complex
exists and is naturally isomorphic to the original complex via
`CochainComplex.singleRowTotalIso`.
-/

public section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex

variable {C : Type*} [Category* C]

/-- Place a cochain complex in row zero, with stalks as its columns. -/
@[simps! X d]
noncomputable abbrev singleRow [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) :
    HomologicalComplex₂ C (.up ℤ) (.up ℤ) :=
  ((single C (.up ℤ) 0).mapHomologicalComplex (.up ℤ)).obj K

/-- Every row of `K.singleRow` away from degree zero vanishes. -/
lemma isZero_singleRow_flip_X [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ)
    (p : ℤ) (hp : p ≠ 0) : IsZero (K.singleRow.flip.X p) := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  apply IsZero.eq_of_src
  rw [flip_X_X, singleRow_X]
  exact isZero_single_obj_X _ _ _ _ hp

variable [Preadditive C] [HasZeroObject C] (K : CochainComplex C ℤ)

/-- Each antidiagonal of a single row has at most one nonzero summand, so its total exists. -/
instance hasTotal_singleRow : HasTotal K.singleRow (.up ℤ) := by
  intro n
  let i : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} := ⟨(n, 0), by simp⟩
  refine ⟨⟨Cofan.mk _ (Pi.single i (𝟙 _)),
    Cofan.IsColimit.mk _ (fun s ↦ s.inj i) (fun s j ↦ ?_) (fun s m hm ↦ ?_)⟩⟩
  · rcases j with ⟨⟨p, q⟩, hpq⟩
    by_cases hq : q = 0
    · subst q
      obtain rfl : p = n := by simpa using hpq
      simp [i]
    · exact (isZero_single_obj_X (.up ℤ) 0 (K.X p) q hq).eq_of_src _ _
  · simpa using hm i

/-- The total of a complex placed in row zero is canonically isomorphic to that complex. -/
noncomputable def singleRowTotalIso : K.singleRow.total (.up ℤ) ≅ K :=
  (K.singleRow.totalFlipIso (.up ℤ)).symm ≪≫
    (K.singleRow.flip.shiftIsoTotalOfIsZero 0 K.isZero_singleRow_flip_X).symm ≪≫
    (shiftFunctorZero' C (-0) (by simp)).app (K.singleRow.flip.X 0) ≪≫
    -- Row zero is single followed by evaluation in degree zero on each term.
    (Functor.mapHomologicalComplexCompIso (singleCompEvalIsoSelf C (.up ℤ) 0) (.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso C _).app K

/-- The inverse includes the summand in bidegree `(n, 0)` into the total. -/
@[simp]
lemma singleRowTotalIso_inv_f (n : ℤ) :
    K.singleRowTotalIso.inv.f n =
      (singleObjXSelf (.up ℤ) 0 (K.X n)).inv ≫ K.singleRow.ιTotal (.up ℤ) n 0 n (by simp) := by
  -- Transport in row zero is transport in the first index of the double complex.
  have h : ((K.singleRow.flip.X 0).XIsoOfEq (add_zero n)).inv ≫
      K.singleRow.ιTotal (.up ℤ) (n + 0) 0 n (by simp) =
      K.singleRow.ιTotal (.up ℤ) n 0 n (by simp) :=
    K.singleRow.XXIsoOfEq_inv_ιTotal (.up ℤ) (add_zero n) (rfl : (0 : ℤ) = 0) n (by simp)
  simp [singleRowTotalIso, h]

/-- On the summand in bidegree `(n, 0)` the comparison evaluates the stalk at zero. -/
@[reassoc (attr := simp)]
lemma ιTotal_singleRowTotalIso_hom_f (n : ℤ) :
    K.singleRow.ιTotal (.up ℤ) n 0 n (by simp) ≫ K.singleRowTotalIso.hom.f n =
      (singleObjXSelf (.up ℤ) 0 (K.X n)).hom := by
  rw [← cancel_epi (singleObjXSelf (.up ℤ) 0 (K.X n)).inv, ← Category.assoc,
    ← singleRowTotalIso_inv_f, inv_hom_id_f, Iso.inv_hom_id]

variable {K} {L : CochainComplex C ℤ}

/-- The inclusion of row zero into the total is natural in the cochain complex. -/
@[reassoc]
lemma singleRowTotalIso_inv_naturality (f : K ⟶ L) :
    f ≫ L.singleRowTotalIso.inv = K.singleRowTotalIso.inv ≫
      total.map (((single C (.up ℤ) 0).mapHomologicalComplex (.up ℤ)).map f) (.up ℤ) := by
  ext n
  simp only [HomologicalComplex.comp_f, singleRowTotalIso_inv_f, Category.assoc, ιTotal_map,
    Functor.mapHomologicalComplex_map_f, single_map_f_self, Iso.inv_hom_id_assoc]

/-- The identification of the total of row zero with the original complex is natural. -/
@[reassoc]
lemma singleRowTotalIso_hom_naturality (f : K ⟶ L) :
    total.map (((single C (.up ℤ) 0).mapHomologicalComplex (.up ℤ)).map f) (.up ℤ) ≫
      L.singleRowTotalIso.hom = K.singleRowTotalIso.hom ≫ f := by
  rw [← Iso.eq_comp_inv, Category.assoc, singleRowTotalIso_inv_naturality, Iso.hom_inv_id_assoc]

end CochainComplex
