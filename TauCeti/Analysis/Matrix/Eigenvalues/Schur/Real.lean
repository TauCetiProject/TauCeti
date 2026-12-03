/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic

/-!
# Real Schur forms

A real square matrix need not be orthogonally similar to an upper triangular one: its nonreal
eigenvalues come in conjugate pairs, which no real triangular matrix carries on its diagonal. The
real substitute is a block upper triangular matrix with diagonal blocks of order one, carrying the
real eigenvalues, and of order two, each carrying a pair of conjugate nonreal eigenvalues. This
file sets up that normal form and the two facts about real spectra that it rests on.

* A real `2 × 2` matrix has no real eigenvalue exactly when the discriminant of its characteristic
  polynomial is negative; for `[[a, b], [c, d]]` this discriminant is `(a - d) ^ 2 + 4 b c`.
* When all eigenvalues of a real matrix are real, the matrix is orthogonally similar to an upper
  triangular matrix with these eigenvalues on the diagonal, in any prescribed order. The spectrum
  is read in `ℂ`: the hypothesis is that `d` enumerates the complex roots of the characteristic
  polynomial with multiplicity (`Polynomial.IsRootEnumeration`).

The predicate `Matrix.IsRealSchurForm T b` says that `T` is in real Schur form for the block map
`b`, which assigns every index to a block: `b` is monotone, `T` is block upper triangular for `b`,
and every block has order one, or order two and no real eigenvalue. A real Schur form is upper
Hessenberg, and its nonzero entries below the diagonal lie in blocks of order two. Its
characteristic polynomial is the product of those of its diagonal blocks.

## Main definitions

* `Matrix.IsRealSchurForm T b`: `T` is in real Schur form for the block map `b`.

## Main results

* `Matrix.forall_eval_charpoly_ne_zero_iff_discr_neg`: a real `2 × 2` matrix (on any index type
  with two elements) has no real eigenvalue exactly when its discriminant is negative.
* `Matrix.forall_eval_charpoly_ne_zero_iff_fin_two`: the same criterion in terms of the entries,
  `(a - d) ^ 2 + 4 b c < 0`.
* `Matrix.exists_orthogonal_isUpperTriangular_diag_iff`: **real triangularization.** A real
  matrix `A` has an orthogonal `Q` with `Qᵀ A Q` upper triangular with diagonal `d` exactly when
  `d` enumerates the complex eigenvalues of `A` with multiplicity.
* `Matrix.IsRealSchurForm.charpoly_eq_prod`: the characteristic polynomial of a real Schur form is
  the product of those of its diagonal blocks.
* `Matrix.IsRealSchurForm.isUpperHessenberg`: a real Schur form is upper Hessenberg.
* `Matrix.IsRealSchurForm.card_eq_two_of_apply_ne_zero`: a nonzero entry below the diagonal lies
  in a block of order two.
* `Matrix.isRealSchurForm_id_iff`: the real Schur forms with blocks of order one only are the upper
  triangular matrices.
* `Matrix.isRealSchurForm_const_iff_discr_neg`: a real `2 × 2` matrix is a real Schur form with a
  single block exactly when its discriminant is negative.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985:
  Theorem 2.3.1 (p. 79) and Theorem 2.3.4 (p. 82).
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997: Theorem 4.3 (p. 147).
-/

public section

open Polynomial

namespace Matrix

section Discriminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real `2 × 2` matrix has no real eigenvalue exactly when its discriminant
`trace M ^ 2 - 4 det M` is negative. The index type is any type with two elements, as for the
diagonal blocks `toSquareBlock` of a block triangular matrix. -/
theorem forall_eval_charpoly_ne_zero_iff_discr_neg (M : Matrix ι ι ℝ)
    (hι : Fintype.card ι = 2) : (∀ x : ℝ, M.charpoly.eval x ≠ 0) ↔ M.discr < 0 := by
  simp only [M.discr_of_card_eq_two hι, M.charpoly_of_card_eq_two hι, eval_add, eval_sub,
    eval_pow, eval_mul, eval_X, eval_C]
  refine ⟨fun h ↦ not_le.mp fun hd ↦ h ((M.trace + √(M.trace ^ 2 - 4 * M.det)) / 2) ?_,
    fun hd x hx ↦ ?_⟩
  · linear_combination Real.sq_sqrt hd / 4
  · -- `(2 x - trace M) ^ 2 = 4 (x ^ 2 - trace M x + det M) + discr M`.
    nlinarith [sq_nonneg (2 * x - M.trace)]

/-- A real `2 × 2` matrix `[[a, b], [c, d]]` has no real eigenvalue exactly when
`(a - d) ^ 2 + 4 b c < 0`. -/
theorem forall_eval_charpoly_ne_zero_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x : ℝ, M.charpoly.eval x ≠ 0) ↔ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 < 0 := by
  have h : (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
      (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by ring
  rw [forall_eval_charpoly_ne_zero_iff_discr_neg M (Fintype.card_fin 2), discr_fin_two,
    trace_fin_two, det_fin_two, h]

end Discriminant

/-- **Real triangularization.** A real matrix `A` is orthogonally similar to an upper triangular
matrix with diagonal `d` exactly when `d` enumerates the eigenvalues of `A` in `ℂ` with their
algebraic multiplicities. In particular, a real matrix whose eigenvalues are all real is
orthogonally similar to an upper triangular matrix with these eigenvalues on the diagonal, in any
prescribed order. -/
theorem exists_orthogonal_isUpperTriangular_diag_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (∃ Q ∈ orthogonalGroup ι ℝ, (Qᵀ * A * Q).IsUpperTriangular ∧ (Qᵀ * A * Q).diag = d) ↔
      A.charpoly.IsRootEnumeration fun i ↦ (d i : ℂ) := by
  refine Iff.trans ?_ (A.charpoly_monic.isRootEnumeration_algebraMap_comp_iff
    A.charpoly_natDegree_eq_dim (FaithfulSMul.algebraMap_injective ℝ ℂ)).symm
  rw [← exists_unitary_isUpperTriangular_diag_iff]
  simp only [Subtype.exists, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    exists_prop]

section RealSchurForm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- `T` is in **real Schur form** for the block map `b : ι → α`, which assigns every index to a
block: `b` is monotone, `T` is block upper triangular for `b`, and every block has one index, or
two indices and a diagonal block `T.toSquareBlock b a` without real eigenvalues. Every `a : α`
is a block, so `b` is onto. -/
structure IsRealSchurForm [Preorder ι] (T : Matrix ι ι ℝ) (b : ι → α) : Prop where
  /-- The blocks are intervals of indices, in increasing order. -/
  monotone : Monotone b
  /-- The entries below the diagonal blocks vanish. -/
  blockTriangular : T.BlockTriangular b
  /-- Every block has order one, or order two and no real eigenvalue. -/
  card_eq_one_or : ∀ a, Fintype.card {i // b i = a} = 1 ∨
    Fintype.card {i // b i = a} = 2 ∧ ∀ x : ℝ, (T.toSquareBlock b a).charpoly.eval x ≠ 0

namespace IsRealSchurForm

variable [Preorder ι] {T : Matrix ι ι ℝ} {b : ι → α}

/-- Every block of a real Schur form has at most two indices. -/
theorem card_le_two (hT : IsRealSchurForm T b) (a : α) : Fintype.card {i // b i = a} ≤ 2 := by
  rcases hT.card_eq_one_or a with h | h <;> omega

/-- Every block of a real Schur form is nonempty. -/
theorem surjective (hT : IsRealSchurForm T b) : Function.Surjective b := by
  intro a
  have : 0 < Fintype.card {i // b i = a} := by rcases hT.card_eq_one_or a with h | h <;> omega
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨i, hi⟩

/-- The characteristic polynomial of a real Schur form is the product of the characteristic
polynomials of its diagonal blocks. -/
theorem charpoly_eq_prod [Fintype α] (hT : IsRealSchurForm T b) :
    T.charpoly = ∏ a, (T.toSquareBlock b a).charpoly := by
  rw [hT.blockTriangular.charpoly_eq, Finset.image_univ_of_surjective hT.surjective]

/-- A nonzero entry of a real Schur form on or below the diagonal lies in a diagonal block. -/
theorem eq_of_apply_ne_zero (hT : IsRealSchurForm T b) {i j : ι} (hji : j ≤ i)
    (h : T i j ≠ 0) : b i = b j :=
  ((hT.monotone hji).lt_or_eq.resolve_left fun hlt ↦ h (hT.blockTriangular hlt)).symm

/-- A nonzero entry of a real Schur form strictly below the diagonal lies in a block of order
two. -/
theorem card_eq_two_of_apply_ne_zero (hT : IsRealSchurForm T b) {i j : ι} (hji : j < i)
    (h : T i j ≠ 0) : Fintype.card {k // b k = b i} = 2 := by
  have hb := hT.eq_of_apply_ne_zero hji.le h
  refine le_antisymm (hT.card_le_two _) (Fintype.one_lt_card_iff.mpr ⟨⟨i, rfl⟩, ⟨j, hb.symm⟩, ?_⟩)
  simpa [Subtype.ext_iff] using hji.ne'

end IsRealSchurForm

/-- A real Schur form is upper Hessenberg: since its blocks have at most two consecutive indices,
the entries more than one place below the diagonal lie below the diagonal blocks. -/
theorem IsRealSchurForm.isUpperHessenberg [LinearOrder ι] [SuccOrder ι] {T : Matrix ι ι ℝ}
    {b : ι → α} (hT : IsRealSchurForm T b) : T.IsUpperHessenberg := by
  refine isUpperHessenberg_iff.mpr fun i j hji ↦ ?_
  by_contra h
  have hj : j < Order.succ j :=
    Order.lt_succ_of_not_isMax (not_isMax_of_lt ((Order.le_succ j).trans_lt hji))
  have hb := hT.eq_of_apply_ne_zero (hj.trans hji).le h
  have hs : b (Order.succ j) = b j :=
    le_antisymm (hb ▸ hT.monotone hji.le) (hT.monotone hj.le)
  -- `j`, `succ j` and `i` are three distinct indices of the block of `j`.
  refine (hT.card_le_two (b j)).not_gt (Fintype.two_lt_card_iff.mpr
    ⟨⟨j, rfl⟩, ⟨Order.succ j, hs⟩, ⟨i, hb⟩, ?_, ?_, ?_⟩) <;>
    simp only [ne_eq, Subtype.mk.injEq]
  · exact hj.ne
  · exact (hj.trans hji).ne
  · exact hji.ne

/-- The real Schur forms whose blocks are the single indices are the upper triangular matrices. -/
@[simp]
theorem isRealSchurForm_id_iff [LinearOrder ι] {T : Matrix ι ι ℝ} :
    IsRealSchurForm T id ↔ T.IsUpperTriangular :=
  -- `convert` matches the `Fintype` instance on `{i // id i = a}`, built from the decidable
  -- equality of `LinearOrder ι`, with the one `Fintype.card_subtype_eq` uses.
  ⟨IsRealSchurForm.blockTriangular,
    fun h ↦ ⟨monotone_id, h, fun a ↦ .inl (by convert Fintype.card_subtype_eq a; rfl)⟩⟩

/-- A real `2 × 2` matrix is a real Schur form with a single block exactly when its discriminant is
negative, that is, when it has no real eigenvalue. -/
theorem isRealSchurForm_const_iff_discr_neg [Preorder ι] (M : Matrix ι ι ℝ)
    (hι : Fintype.card ι = 2) : IsRealSchurForm M (fun _ ↦ ()) ↔ M.discr < 0 := by
  have hcard : Fintype.card {i // (fun _ : ι ↦ ()) i = ()} = 2 := by simp [hι]
  have hblock : (M.toSquareBlock (fun _ ↦ ()) ()).charpoly = M.charpoly :=
    charpoly_reindex (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm M
  rw [← forall_eval_charpoly_ne_zero_iff_discr_neg M hι, ← hblock]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨monotone_const, fun _ _ h ↦ (lt_irrefl _ h).elim,
    fun _ ↦ .inr ⟨hcard, h⟩⟩⟩
  rcases h.card_eq_one_or () with h1 | h2
  · simp [hι] at h1
  · exact h2.2

end RealSchurForm

end Matrix
