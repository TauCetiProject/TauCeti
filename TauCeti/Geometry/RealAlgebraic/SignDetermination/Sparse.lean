/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Adapted
public import TauCeti.LinearAlgebra.Matrix.Echelon.PivotColumns
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-! # Sparse reconstruction of sign counts

A finite family `obs : X → (Fin (s + 1) → SignType)` of observed sign words has a tail
family `fun x => Fin.tail (obs x)`, obtained by forgetting the first coordinate. Suppose
the distinct tail words are covered by columns `cols` which, together with rows `rows`, give
an invertible square restriction of `fullMatrix`. The candidate columns
`Fin.cons σ (cols c)` and candidate rows `Fin.cons e (rows c)` give a candidate matrix which
is the Kronecker product of `signMatrix` with the old square matrix
(`fullMatrix_submatrix_cons`, in `Moments.lean`). Hence it has the explicit left inverse
`signInverse ⊗ₖ M⁻¹`, and applied to the candidate moments that left inverse recovers the new
counts on all candidates (`signInverse_kronecker_inv_mulVec_moments`).

The candidate columns are linearly independent. Any distinct subfamily of them, such as the
realized new words, therefore admits a square invertible restriction to candidate rows
(`exists_adapted_rows_succ`). The embedding `adaptedRowPivots` selects these rows by
reducing the transpose, so the adaptive algorithm can retain their known moments.

## References

S. Basu, R. Pollack, M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*, second edition]
(https://doi.org/10.1007/3-540-33099-2), Proposition 10.59 and Algorithm 10.11.
K. Cordwell, Y. K. Tan, A. Platzer,
[*A Verified Decision Procedure for Univariate Real Arithmetic with the BKR Algorithm*]
(https://doi.org/10.4230/LIPIcs.ITP.2021.14), ITP 2021, §§2.3.1–2.3.4, for the combination
and reduction steps.
-/

public section

open scoped Matrix Kronecker
open Function (occCount)

namespace TauCeti.SignDetermination

variable {s : ℕ} {C : Type*}
variable [Fintype C] [DecidableEq C]

/-- If the old square restriction `M` is invertible, then `signInverse ⊗ₖ M⁻¹` is a left
inverse of the candidate matrix. -/
theorem signInverse_kronecker_inv_mul_fullMatrix_submatrix_cons
    (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols)) :
    (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *
        (fullMatrix (Fin (s + 1))).submatrix
          (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2))
          (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) = 1 := by
  rw [fullMatrix_submatrix_cons, ← Matrix.mul_kronecker_mul, signInverse_mul_signMatrix,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE), Matrix.one_kronecker_one]

/-- If the old square restriction is invertible, the candidate matrix has linearly
independent columns. -/
theorem linearIndependent_fullMatrix_submatrix_cons_col
    (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols)) :
    LinearIndependent ℚ ((fullMatrix (Fin (s + 1))).submatrix
      (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2))
      (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2))).col := by
  refine Matrix.mulVec_injective_iff.mp fun v w h => ?_
  have h' :=
    congrArg (fun u => (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *ᵥ u) h
  simpa only [Matrix.mulVec_mulVec, signInverse_kronecker_inv_mul_fullMatrix_submatrix_cons rows
    cols hE, Matrix.one_mulVec] using h'

/-- **Recovery of the new counts.** Let the old square restriction `M` be invertible and let
its columns cover the tails of all observed words. Then `signInverse ⊗ₖ M⁻¹`, applied to the
moments on the candidate rows, gives the count of every candidate column. -/
theorem signInverse_kronecker_inv_mulVec_moments {X : Type*} [Fintype X]
    (obs : X → Fin (s + 1) → SignType) (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
    (cover : ∀ x, ∃ c, cols c = Fin.tail (obs x)) :
    (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *ᵥ
        (fun p : Fin 3 × C => ∑ x, ∏ j, (obs x j : ℚ) ^
          (Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2) j).val) =
      fun p : SignType × C =>
        (occCount obs (Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) : ℚ) := by
  have hcols : Function.Injective cols := Matrix.injective_col_indices_of_det_submatrix_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp hE).ne_zero
  have hinj : Function.Injective
      (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) := by
    intro p p' h
    obtain ⟨h1, h2⟩ := Fin.cons_inj.mp h
    exact Prod.ext h1 (hcols h2)
  have hcover : ∀ x, ∃ p : SignType × C,
      Fin.cons (α := fun _ => SignType) p.1 (cols p.2) = obs x := by
    intro x
    obtain ⟨c, hc⟩ := cover x
    exact ⟨(obs x 0, c), by rw [hc, Fin.cons_self_tail]⟩
  have hm := Function.mulVec_occCount obs _ hinj hcover
    (fun (p : Fin 3 × C) (σ : Fin (s + 1) → SignType) =>
      ∏ j, (σ j : ℚ) ^ (Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2) j).val)
  rw [← hm, of_prod_pow_eq_fullMatrix_submatrix, Matrix.mulVec_mulVec,
    signInverse_kronecker_inv_mul_fullMatrix_submatrix_cons rows cols hE, Matrix.one_mulVec]

/-- Distinct sign words whose tails are old columns give independent columns on the
candidate rows whenever the old square restriction is invertible. -/
theorem linearIndependent_fullMatrix_submatrix_cons_col_of_tail {C' : Type*}
    (cols : C → Fin s → SignType) (rows : C → Fin s → Fin 3)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
    (cols' : C' → Fin (s + 1) → SignType) (hinj : Function.Injective cols')
    (htail : ∀ c', ∃ c, cols c = Fin.tail (cols' c')) :
    LinearIndependent ℚ ((fullMatrix (Fin (s + 1))).submatrix
      (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2)) cols').col := by
  choose f hf using htail
  let g : C' → SignType × C := fun c' => (cols' c' 0, f c')
  let extend : SignType × C → Fin (s + 1) → SignType := fun p => Fin.cons p.1 (cols p.2)
  have hg : extend ∘ g = cols' := by
    funext c'
    simp only [Function.comp_apply, extend, g, hf, Fin.cons_self_tail]
  have hginj : Function.Injective g := Function.Injective.of_comp (f := extend) (hg.symm ▸ hinj)
  rw [← hg]
  exact (linearIndependent_fullMatrix_submatrix_cons_col rows cols hE).comp g hginj

variable {C' : Type*} [Fintype C']
  (cols : C → Fin s → SignType) (rows : C → Fin s → Fin 3)
  (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
  (cols' : C' → Fin (s + 1) → SignType) (hinj : Function.Injective cols')
  (htail : ∀ c', ∃ c, cols c = Fin.tail (cols' c'))

/-- Positions of adapted rows among the candidate rows for distinct new sign words
whose tails are old columns. Each position records the first exponent and the old row. -/
noncomputable def adaptedRowPivots : C' ↪ Fin 3 × C :=
  let M := (fullMatrix (Fin (s + 1))).submatrix
    (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2)) cols'
  Mᵀ.pivotColumnEmbedding (Fintype.equivFin _).symm (Fintype.equivFin _).symm
    (linearIndependent_fullMatrix_submatrix_cons_col_of_tail cols rows hE cols' hinj htail)

/-- The selected positions are the pivot columns of the transpose in the enumerations
given by `Fintype.equivFin`. -/
theorem adaptedRowPivots_def :
    adaptedRowPivots cols rows hE cols' hinj htail =
      let M := (fullMatrix (Fin (s + 1))).submatrix
        (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2)) cols'
      Mᵀ.pivotColumnEmbedding (Fintype.equivFin _).symm (Fintype.equivFin _).symm
        (linearIndependent_fullMatrix_submatrix_cons_col_of_tail cols rows hE cols' hinj htail) :=
  (rfl)

variable [DecidableEq C']

/-- The selected extensions of the old rows give an invertible matrix on the new columns. -/
theorem isUnit_fullMatrix_submatrix_adaptedRowPivots :
    let e := adaptedRowPivots cols rows hE cols' hinj htail
    IsUnit ((fullMatrix (Fin (s + 1))).submatrix
      (fun i => Fin.cons (α := fun _ => Fin 3) (e i).1 (rows (e i).2)) cols') := by
  let M := (fullMatrix (Fin (s + 1))).submatrix
    (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2)) cols'
  rw [← Matrix.isUnit_transpose]
  exact Mᵀ.isUnit_submatrix_pivotColumnEmbedding (Fintype.equivFin _).symm
    (Fintype.equivFin _).symm
    (linearIndependent_fullMatrix_submatrix_cons_col_of_tail cols rows hE cols' hinj htail)

include hE hinj htail in
/-- **Adapted rows within the candidate rows.** Let the old square restriction be
invertible. Distinct new sign words whose tails are old columns admit square invertible
rows, each an extension of an old row by a new first exponent. -/
theorem exists_adapted_rows_succ :
    ∃ rows' : C' → Fin (s + 1) → Fin 3,
      (∀ c', ∃ c, rows c = Fin.tail (rows' c')) ∧
        IsUnit ((fullMatrix (Fin (s + 1))).submatrix rows' cols') := by
  let e := adaptedRowPivots cols rows hE cols' hinj htail
  exact ⟨fun i => Fin.cons (α := fun _ => Fin 3) (e i).1 (rows (e i).2),
    fun i => ⟨(e i).2, by rw [Fin.tail_cons]⟩,
    isUnit_fullMatrix_submatrix_adaptedRowPivots cols rows hE cols' hinj htail⟩

end TauCeti.SignDetermination
