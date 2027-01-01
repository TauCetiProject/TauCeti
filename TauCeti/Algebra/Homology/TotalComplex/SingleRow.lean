/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.ComplexShape.Signs
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# A complex in row zero

Let `c` be a complex shape with tensor signs, such as that of chain or of cochain complexes indexed
by `ℤ`. The double complex `HomologicalComplex.singleRow` has the given complex of shape `c` in row
zero and zero elsewhere. In a preadditive category with a zero object, its total complex
exists and is naturally isomorphic to the original complex via
`HomologicalComplex.singleRowTotalIso`.
-/

public section

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex

variable {C I : Type*} [Category* C] [AddMonoid I] [DecidableEq I] {c : ComplexShape I}

/-- Place a complex in row zero, with stalks as its columns. -/
@[simps! X d]
noncomputable abbrev singleRow [HasZeroMorphisms C] [HasZeroObject C] (K : HomologicalComplex C c) :
    HomologicalComplex₂ C c c :=
  ((single C c 0).mapHomologicalComplex c).obj K

/-- Every row of `K.singleRow` away from degree zero vanishes. -/
lemma isZero_singleRow_flip_X [HasZeroMorphisms C] [HasZeroObject C] (K : HomologicalComplex C c)
    (p : I) (hp : p ≠ 0) : IsZero (K.singleRow.flip.X p) := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  apply IsZero.eq_of_src
  rw [flip_X_X, singleRow_X]
  exact isZero_single_obj_X _ _ _ _ hp

variable [Preadditive C] [HasZeroObject C] [c.TensorSigns] (K : HomologicalComplex C c)

/-- Each antidiagonal of a single row has at most one nonzero summand, so its total exists. -/
instance hasTotal_singleRow : HasTotal K.singleRow c := by
  intro n
  let i : ComplexShape.π c c c ⁻¹' {n} := ⟨(n, 0), by simp⟩
  refine ⟨⟨Cofan.mk _ (Pi.single i (𝟙 _)),
    Cofan.IsColimit.mk _ (fun s ↦ s.inj i) (fun s j ↦ ?_) (fun s m hm ↦ ?_)⟩⟩
  · rcases j with ⟨⟨p, q⟩, hpq⟩
    by_cases hq : q = 0
    · subst q
      obtain rfl : p = n := by simpa using hpq
      simp [i]
    · exact (isZero_single_obj_X c 0 (K.X p) q hq).eq_of_src _ _
  · simpa using hm i

/-- The inclusion of the summand of bidegree `(n, 0)` into the term of degree `n` of the total
complex of a single row is an isomorphism, as all other summands vanish. -/
instance isIso_ιTotal_singleRow (n : I) : IsIso (K.singleRow.ιTotal c n 0 n (by simp)) :=
  Cofan.IsColimit.isIso_inj_of_isInitial (K.singleRow.toGradedObject.isColimitCofanMapObj _ n)
    ⟨(n, 0), by simp⟩ fun ⟨⟨p, q⟩, hpq⟩ hne ↦ by
      have hq : q ≠ 0 := by
        rintro rfl
        exact hne (Subtype.ext (Prod.ext (by simpa using hpq) rfl))
      exact (isZero_single_obj_X c 0 (K.X p) q hq).isInitial

/-- The total of a complex placed in row zero is canonically isomorphic to that complex. -/
noncomputable def singleRowTotalIso : K.singleRow.total c ≅ K :=
  (Hom.isoOfComponents (fun n ↦
      (singleObjXSelf c 0 (K.X n)).symm ≪≫ asIso (K.singleRow.ιTotal c n 0 n _))
    fun n m hnm ↦ by
      -- The vertical differential of a single row vanishes, and the horizontal one is that of `K`.
      have h : K.singleRow.d₂ c n 0 m = 0 := by simp [d₂]
      simp [total_d, h, d₁_eq K.singleRow c hnm 0 m (by simp), single_map_f_self]).symm

/-- The inverse includes the summand in bidegree `(n, 0)` into the total. -/
@[simp]
lemma singleRowTotalIso_inv_f (n : I) :
    K.singleRowTotalIso.inv.f n =
      (singleObjXSelf c 0 (K.X n)).inv ≫ K.singleRow.ιTotal c n 0 n (by simp) := (rfl)

/-- On the summand in bidegree `(n, 0)` the comparison evaluates the stalk at zero. -/
@[reassoc (attr := simp)]
lemma ιTotal_singleRowTotalIso_hom_f (n : I) :
    K.singleRow.ιTotal c n 0 n (by simp) ≫ K.singleRowTotalIso.hom.f n =
      (singleObjXSelf c 0 (K.X n)).hom := by
  rw [← cancel_epi (singleObjXSelf c 0 (K.X n)).inv, ← Category.assoc,
    ← singleRowTotalIso_inv_f, HomologicalComplex.inv_hom_id_f, Iso.inv_hom_id]

variable {K} {L : HomologicalComplex C c}

/-- The inclusion of row zero into the total is natural in the complex. -/
@[reassoc]
lemma singleRowTotalIso_inv_naturality (f : K ⟶ L) :
    f ≫ L.singleRowTotalIso.inv = K.singleRowTotalIso.inv ≫
      total.map (((single C c 0).mapHomologicalComplex c).map f) c := by
  ext n
  simp only [HomologicalComplex.comp_f, singleRowTotalIso_inv_f, Category.assoc, ιTotal_map,
    Functor.mapHomologicalComplex_map_f, single_map_f_self, Iso.inv_hom_id_assoc]

/-- The identification of the total of row zero with the original complex is natural. -/
@[reassoc]
lemma singleRowTotalIso_hom_naturality (f : K ⟶ L) :
    total.map (((single C c 0).mapHomologicalComplex c).map f) c ≫
      L.singleRowTotalIso.hom = K.singleRowTotalIso.hom ≫ f := by
  rw [← Iso.eq_comp_inv, Category.assoc, singleRowTotalIso_inv_naturality, Iso.hom_inv_id_assoc]

end HomologicalComplex
