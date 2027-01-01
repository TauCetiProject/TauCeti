/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.TriangularDecomposition
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Extending a triangular decomposition by a mapping cocone

Let `F` be a cochain complex in a preadditive category with a triangular decomposition indexed by
`Fin r`. Given a map `z : G r ⟶ F⟦1⟧` with a homotopy cofiber,
`CochainComplex.mappingCocone.triangularDecomposition` extends the decomposition to one of
`mappingCocone z` indexed by `Fin (r + 1)`. The new diagonal block is the differential of `G r`.
The block from `G r` to an old piece is the component of `z` followed by the shift identification
and the projection onto that piece.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CochainComplex.mappingCocone

open HomologicalComplex HomComplex

variable {C : Type*} [Category* C] [Preadditive C]

variable {F : CochainComplex C ℤ} {r : ℕ} {G : Fin (r + 1) → CochainComplex C ℤ}
  (z : G (Fin.last r) ⟶ F⟦(1 : ℤ)⟧) [HasHomotopyCofiber z]

/-- If `F` has a triangular decomposition with pieces `G 0, …, G (r - 1)`, and `z : G r ⟶ F⟦1⟧`
has a homotopy cofiber, the extension of `G r` by `F` has a triangular decomposition with pieces
`G 0, …, G r`. -/
def triangularDecomposition
    (D : TriangularDecomposition F fun p : Fin r ↦ G p.castSucc) :
    TriangularDecomposition (mappingCocone z) G where
  inc p n := Fin.lastCases ((mappingCocone.inl z).v n n (add_zero n))
    (fun p ↦ D.inc p n ≫ mappingCocone.incShift z n) p
  proj p n := Fin.lastCases ((mappingCocone.fst z).f n)
    (fun p ↦ mappingCocone.projShift z n ≫ D.proj p n) p
  inc_proj_self p n := by cases p using Fin.lastCases <;> simp
  inc_proj_of_ne {p q} h n := by
    cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · exact (h rfl).elim
    · simp
    · simp
    · simp [D.inc_proj_of_ne (h ∘ Fin.castSucc_inj.mpr)]
  sum_proj_inc n := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Category.assoc]
    have h := congr(mappingCocone.projShift z n ≫ $(D.sum_proj_inc n) ≫ mappingCocone.incShift z n)
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp] at h
    rw [h, mappingCocone.projShift_incShift_add]
  inc_d_proj_self p i j := by
    cases p using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      rw [← (mappingCocone.fst z).comm, mappingCocone.inl_v_fst_f_assoc]
    | cast p => simp
  inc_d_proj_of_lt {p q} h i j := by
    cases p using Fin.lastCases with
    | last => exact (h.not_ge (Fin.le_last q)).elim
    | cast p =>
      cases q using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Category.assoc]
        rw [← (mappingCocone.fst z).comm, mappingCocone.incShift_fst_f_assoc, zero_comp, comp_zero]
      | cast q => simp [D.inc_d_proj_of_lt (Fin.castSucc_lt_castSucc_iff.1 h)]

section

variable (D : TriangularDecomposition F fun p : Fin r ↦ G p.castSucc)

/-- The new piece is included by the inclusion of `G r` in the extension. -/
@[simp]
lemma triangularDecomposition_inc_last (n : ℤ) :
    (triangularDecomposition z D).inc (Fin.last r) n =
      (mappingCocone.inl z).v n n (add_zero n) :=
  Fin.lastCases_last ..

/-- The old pieces are included through `F`. -/
@[simp]
lemma triangularDecomposition_inc_castSucc (p : Fin r) (n : ℤ) :
    (triangularDecomposition z D).inc p.castSucc n =
      D.inc p n ≫ mappingCocone.incShift z n :=
  Fin.lastCases_castSucc ..

/-- In degree `n`, the projection to the new piece is the component of `mappingCocone.fst z`. -/
@[simp]
lemma triangularDecomposition_proj_last (n : ℤ) :
    (triangularDecomposition z D).proj (Fin.last r) n = (mappingCocone.fst z).f n :=
  Fin.lastCases_last ..

/-- The projections to the old pieces factor through `F`. -/
@[simp]
lemma triangularDecomposition_proj_castSucc (p : Fin r) (n : ℤ) :
    (triangularDecomposition z D).proj p.castSucc n =
      mappingCocone.projShift z n ≫ D.proj p n :=
  Fin.lastCases_castSucc ..

/-- The block from the new piece to an old piece is the component of `z` followed by the shift
identification and the projection onto that piece. -/
lemma triangularDecomposition_inc_last_d_proj_castSucc (p : Fin r) (n : ℤ) :
    (triangularDecomposition z D).inc (Fin.last r) n ≫
        (mappingCocone z).d n (n + 1) ≫
          (triangularDecomposition z D).proj p.castSucc (n + 1) =
      z.f n ≫ (F.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ D.proj p (n + 1) := by
  simp

/-- The blocks of the differential between old pieces are those of `F`. -/
lemma triangularDecomposition_inc_castSucc_d_proj_castSucc (p q : Fin r) (i j : ℤ) :
    (triangularDecomposition z D).inc p.castSucc i ≫ (mappingCocone z).d i j ≫
        (triangularDecomposition z D).proj q.castSucc j =
      D.inc p i ≫ F.d i j ≫ D.proj q j := by
  simp

end

end CochainComplex.mappingCocone
