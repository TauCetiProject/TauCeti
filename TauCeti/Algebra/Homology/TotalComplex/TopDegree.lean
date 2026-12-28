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
  NatIso.ofComponents (fun K ↦ Hom.isoOfComponents
    (fun p ↦ Hom.isoOfComponents
      (fun q ↦ (K.X p).restrictionXIso e' (h q))
      (fun q q' _ ↦ by
        -- The columns of rowsSucc are defined directly in degrees q + 1, so the
        -- restriction comparison must unfold the mapped bicomplex on the other side.
        erw [restriction_d_eq (K.X p) e' (h q) (h q'), Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        rfl))
    (fun p p' _ ↦ by
      ext q
      simp only [comp_f, Functor.mapHomologicalComplex_obj_d,
        Embedding.restrictionFunctor_map, restrictionMap_f' (K.d p p') e' (h q),
        Category.assoc]
      erw [Hom.isoOfComponents_hom_f _ _ _, Hom.isoOfComponents_hom_f _ _ _,
        Iso.inv_hom_id, Category.comp_id]
      rfl)) fun {K L} f ↦ by
    ext p q
    simp only [comp_f, Hom.isoOfComponents_hom_f, Functor.mapHomologicalComplex_map_f,
      Embedding.restrictionFunctor_map, restrictionMap_f' (f.f p) e' (h q),
      Category.assoc]
    erw [Hom.isoOfComponents_hom_f _ _ _, Hom.isoOfComponents_hom_f _ _ _,
        Iso.inv_hom_id, Category.comp_id]
    rfl

/-- In bidegree `(p, q)` the comparison identifies the two readings of the same entry
of column `p` using the equality of internal degrees. -/
@[simp]
theorem restrictionRowsSuccIso_hom_app_f_f (K : HomologicalComplex₂ C (down ℕ) c) (p q : ℕ) :
    (((restrictionRowsSuccIso C h).hom.app K).f p).f q =
      ((K.X p).restrictionXIso e' (h q)).hom := (rfl)

end HomologicalComplex₂
