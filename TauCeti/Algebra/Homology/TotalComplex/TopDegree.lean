/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import Mathlib.Algebra.Homology.Embedding.Restriction

/-!
# Removing the first row of a restricted bicomplex

If two embeddings of the natural chain degrees differ by starting one degree later,
the second restriction gives exactly the rows retained by
`HomologicalComplex₂.dropRowZero` on the first. This compares the two ways of reading
a bicomplex with an upper bound on the cochain degrees of its columns.
-/

public section

open CategoryTheory Limits ComplexShape HomologicalComplex

namespace HomologicalComplex₂

variable (C : Type*) [Category* C] [Preadditive C]
  {ι : Type*} {c : ComplexShape ι} {e e' : (down ℕ).Embedding c} [e.IsRelIff] [e'.IsRelIff]
  (h : ∀ q, e'.f q = e.f (q + 1))

/-- Restricting the second grading along `e'` is restricting it along `e` and then deleting
row zero, naturally in the bicomplex. -/
noncomputable def restrictionRowsSuccIso :
    (e'.restrictionFunctor C).mapHomologicalComplex (down ℕ) ≅
      (e.restrictionFunctor C).mapHomologicalComplex (down ℕ) ⋙ rowsSuccFunctor C :=
  let α : e'.restrictionFunctor C ≅
      e.restrictionFunctor C ⋙ (embeddingDown'Add (1 : ℕ) 1).restrictionFunctor C :=
    NatIso.ofComponents (fun K ↦ Hom.isoOfComponents
      (fun q ↦ K.restrictionXIso e' (h q))
      (fun q q' _ ↦ by
        erw [restriction_d_eq K e' (h q) (h q')]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl)) fun {K L} f ↦ by
          ext q
          simp only [comp_f, Hom.isoOfComponents_hom_f,
            Embedding.restrictionFunctor_map, restrictionMap_f' f e' (h q),
            Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rfl
  NatIso.mapHomologicalComplex α (down ℕ)

/-- In bidegree `(p, q)` the comparison identifies the two readings of the same entry
of column `p` using the equality of internal degrees. -/
@[simp]
theorem restrictionRowsSuccIso_hom_app_f_f (K : HomologicalComplex₂ C (down ℕ) c) (p q : ℕ) :
    (((restrictionRowsSuccIso C h).hom.app K).f p).f q =
      ((K.X p).restrictionXIso e' (h q)).hom := (rfl)

/-- The inverse comparison transports the entry back along the degree equality. -/
@[simp]
theorem restrictionRowsSuccIso_inv_app_f_f (K : HomologicalComplex₂ C (down ℕ) c) (p q : ℕ) :
    (((restrictionRowsSuccIso C h).inv.app K).f p).f q =
      ((K.X p).XIsoOfEq (h q).symm).hom := (rfl)

end HomologicalComplex₂
