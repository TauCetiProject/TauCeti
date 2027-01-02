/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Perturbation

/-!
# Determinants along rank-one perturbations

The **matrix determinant lemma** in adjugate form,
`det (A + vecMulVec u v) = det A + v ⬝ᵥ adj A *ᵥ u`, holds over every commutative ring without
any invertibility of `A` (`Matrix.det_add_vecMulVec`); Mathlib's
`Matrix.det_add_replicateCol_mul_replicateRow` is the version for an invertible `A`. Applied to
the singular Laplacian of a weighted digraph and the all-ones matrix, it turns the adjugate form of
the matrix-tree theorem into a single determinant. Changing a single entry of a matrix is also a
rank-one perturbation: adding `c` to the entry `(i, j)` adds `c` times the cofactor of this entry to
the determinant (`Matrix.det_add_single`), and a minor containing this entry in its last row and
column changes by a multiple of the minor without them (`Matrix.det_submatrix_add_single`).
Similarly the entry `(i, j)` is determined by the other entries and the determinant if its cofactor,
the entry `(j, i)` of the adjugate, is not a zero divisor (`Matrix.apply_eq_of_det_eq`).

In particular the determinant is affine in the scalar multiplying a rank-one perturbation, even
when the original matrix is singular and the coefficient ring has zero divisors. This is the
linear algebra behind determinant skein identities: positive and negative crossings
change the same matrix by different scalar multiples of one rank-one matrix.

The proof expands the determinant over sets of rows (`Matrix.det_add_eq_sum`). Terms choosing
at least two rows of the perturbation vanish because those rows are proportional, and a term
choosing one row is a cofactor expansion along it.

For a scalar matrix the perturbed determinant is explicit: the **matrix determinant lemma**
`det (a • 1 + vecMulVec u v) = a ^ n + (u ⬝ᵥ v) * a ^ (n - 1)` holds over every commutative
ring, with no invertibility of `a` (`Matrix.det_smul_one_add_vecMulVec`). It evaluates Mathlib's
characteristic polynomial of a rank-one matrix, `Matrix.charpoly_vecMulVec`, at `a`. For the
all-ones matrix `J = vecMulVec 1 1` it gives `det (a • 1 + b • J) = a ^ n + n b a ^ (n - 1)`.
Consequently a square matrix with Gram matrix `N Nᵀ = m • 1 + ℓ • J`, such as the incidence matrix
of a symmetric design, has `(det N)² = m ^ n + n ℓ m ^ (n - 1)`
(`Matrix.det_sq_of_mul_transpose_eq`).
-/

public section

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The **matrix determinant lemma** in adjugate form: a rank-one perturbation changes the
determinant by `v ⬝ᵥ adj A *ᵥ u`. No invertibility of `A` is required, so this also applies to
singular matrices such as Laplacians. -/
theorem det_add_vecMulVec (A : Matrix ι ι R) (u v : ι → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ A.adjugate *ᵥ u := by
  -- Expand by the subsets `s` of rows supplied by the rank-one perturbation. Those rows are
  -- multiples of `v`, so each term is a scalar multiple of `e s`.
  let D : (ι → R) [⋀^ι]→ₗ[R] R := detRowAlternating
  -- `Matrix.det` is `D` evaluated on the rows of the matrix.
  have hD (M : Matrix ι ι R) : D (fun i ↦ M i) = M.det := rfl
  let e (s : Finset ι) := D (s.piecewise (fun _ => v) (fun i => A i))
  have hexpand : (A + vecMulVec u v).det = ∑ s : Finset ι, (∏ i ∈ s, u i) * e s := by
    rw [add_comm, det_add_eq_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    convert D.map_piecewise_smul u (s.piecewise (fun _ => v) fun i => A i) s using 2
    -- Write the determinant as `D` on the rows, and compare the rows one at a time.
    rw [← hD]
    refine congrArg D (funext fun i ↦ ?_)
    by_cases hi : i ∈ s <;> ext <;> simp [hi, vecMulVec_apply]
  -- The singleton `{i}` gives the determinant with row `i` replaced by `v`, a cofactor
  -- expansion along that row; sets with two rows give `0`.
  have hterm (s : Finset ι) : (∏ i ∈ s, u i) * e s =
      (if s = ∅ then A.det else 0) +
        ∑ i, if s = {i} then u i * ((A.adjugate · i) ⬝ᵥ v) else 0 := by
    obtain rfl | hs := s.eq_empty_or_nonempty
    · have hne (i : ι) : (∅ : Finset ι) ≠ {i} := (Finset.singleton_nonempty i).ne_empty.symm
      simp only [Finset.prod_empty, one_mul, e, Finset.piecewise_empty, hD]
      simp [hne]
    obtain ⟨i, rfl⟩ | ⟨i, hi, j, hj, hij⟩ := hs.exists_eq_singleton_or_nontrivial
    · simp only [Finset.prod_singleton, e, Finset.piecewise_singleton,
        ← det_updateRow_eq_dotProduct_adjugate, ← hD]
      have hrows : (fun j ↦ A.updateRow i v j) = Function.update (fun j ↦ A j) i v := by
        ext j : 1
        by_cases hj : j = i <;> simp [hj]
      simp [hrows]
    have hzero : e s = 0 :=
      D.map_eq_zero_of_eq _ (by simp [Finset.mem_coe.mp hi, Finset.mem_coe.mp hj]) hij
    have hnt : s.Nontrivial := ⟨i, hi, j, hj, hij⟩
    simp [hzero, hs.ne_empty, hnt.ne_singleton]
  rw [hexpand, Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg _ <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Adding `c` to the entry `(i, j)` of a square matrix `A` changes its determinant by `c` times the
cofactor of this entry. -/
theorem det_add_single (A : Matrix ι ι R) (i j : ι) (c : R) :
    (A + single i j c).det = A.det + c * A.adjugate j i := by
  have h : single i j c = vecMulVec (c • Pi.single i 1) (Pi.single j 1) := by
    rw [smul_vecMulVec, ← single_eq_single_vecMulVec_single, smul_single, smul_eq_mul, mul_one]
  rw [h, det_add_vecMulVec, mulVec_smul]
  simp

/-- Adding `c` to the entry `(a, b)` of a rectangular matrix `A` changes a minor whose last row is
`a` and whose last column is `b` by `c` times the minor without its last row and column. -/
theorem det_submatrix_add_single {m n : Type*} [DecidableEq m] [DecidableEq n] (A : Matrix m n R)
    {a : m} {b : n} (c : R) {k : ℕ} {rows : Fin (k + 1) → m} {cols : Fin (k + 1) → n}
    (hrows : Function.Injective rows) (hcols : Function.Injective cols)
    (hr : rows (Fin.last k) = a) (hc : cols (Fin.last k) = b) :
    ((A + single a b c).submatrix rows cols).det = (A.submatrix rows cols).det +
      c * (A.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)).det := by
  have h : (A + single a b c).submatrix rows cols = A.submatrix rows cols +
      single (Fin.last k) (Fin.last k) c := by
    ext i j
    have hi : a = rows i ↔ i = Fin.last k := by rw [← hr, hrows.eq_iff, eq_comm]
    have hj : b = cols j ↔ j = Fin.last k := by rw [← hc, hcols.eq_iff, eq_comm]
    simp [single_apply, hi, hj, eq_comm]
  rw [h, det_add_single, adjugate_last_last_eq_det_submatrix_castSucc, submatrix_submatrix]

/-- If two square matrices agree except possibly in the entry `(i, j)`, have the same determinant
and the cofactor of that entry is not a zero divisor, then they agree there too. -/
theorem apply_eq_of_det_eq {M N : Matrix ι ι R} {i j : ι}
    (h : ∀ a b, ¬(a = i ∧ b = j) → M a b = N a b) (hdet : M.det = N.det)
    (h0 : M.adjugate j i ∈ nonZeroDivisors R) : M i j = N i j := by
  have hN : M.updateRow i (N i) = N := by
    ext a b
    by_cases ha : a = i
    · rw [ha, updateRow_self]
    · rw [updateRow_ne ha, h a b fun hab ↦ ha hab.1]
  -- Expand both determinants along row `i`, in which only the entry `j` can differ.
  have hM := det_updateRow_eq_dotProduct_adjugate M i (M i)
  have hd := det_updateRow_eq_dotProduct_adjugate M i (N i)
  rw [updateRow_eq_self, hdet] at hM
  rw [hN, hM, ← sub_eq_zero, ← dotProduct_sub, dotProduct, Finset.sum_eq_single j
    (fun b _ hb ↦ by rw [Pi.sub_apply, h i b fun hab ↦ hb hab.2, sub_self, mul_zero])
    (by simp)] at hd
  exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff h0).1 hd)

/-- A rank-one perturbation changes the determinant by the weighted sum of determinants
obtained by replacing each column of `A` by `u`. No invertibility of `A` is required. -/
theorem det_add_vecMulVec_eq_add_sum_det_updateCol (A : Matrix ι ι R) (u v : ι → R) :
    (A + vecMulVec u v).det = A.det + ∑ k, v k * (A.updateCol k u).det := by
  rw [det_add_vecMulVec, ← cramer_eq_adjugate_mulVec]
  simp only [dotProduct, cramer_apply]

/-- The determinant is affine in the coefficient of a rank-one perturbation.
No invertibility assumption on `A` or on the scalar is required. -/
theorem det_add_smul_vecMulVec (A : Matrix ι ι R) (u v : ι → R) (c : R) :
    (A + c • vecMulVec u v).det =
      A.det + c * ((A + vecMulVec u v).det - A.det) := by
  rw [← smul_vecMulVec, det_add_vecMulVec, det_add_vecMulVec, add_sub_cancel_left, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- The **matrix determinant lemma** for a scalar plus a rank-one matrix: for `n = card ι`,
`det (a • 1 + vecMulVec u v) = a ^ n + (u ⬝ᵥ v) * a ^ (n - 1)`. No invertibility of `a` is
needed, and the formula also holds for `n = 0`. -/
theorem det_smul_one_add_vecMulVec (a : R) (u v : ι → R) :
    (a • (1 : Matrix ι ι R) + vecMulVec u v).det =
      a ^ Fintype.card ι + (u ⬝ᵥ v) * a ^ (Fintype.card ι - 1) := by
  have h := (vecMulVec (-u) v).eval_charpoly a
  rw [charpoly_vecMulVec] at h
  have hM : a • (1 : Matrix ι ι R) + vecMulVec u v = scalar ι a - vecMulVec (-u) v := by
    rw [neg_vecMulVec, sub_neg_eq_add, scalar_apply, smul_one_eq_diagonal]
  rw [hM, ← h]
  simp [neg_dotProduct, smul_eq_mul]

/-- If `N Nᵀ = m • 1 + ℓ • J` for the all-ones matrix `J` on `n = card ι` indices, then
`(det N)² = m ^ n + n ℓ m ^ (n - 1)`, by the matrix determinant lemma. -/
theorem det_sq_of_mul_transpose_eq {N : Matrix ι ι R} {m ℓ : R}
    (hN : N * Nᵀ = m • 1 + ℓ • of fun _ _ ↦ 1) :
    N.det ^ 2 = m ^ Fintype.card ι + Fintype.card ι * ℓ * m ^ (Fintype.card ι - 1) := by
  have hJ : ℓ • (of fun _ _ ↦ 1 : Matrix ι ι R) = vecMulVec (fun _ ↦ ℓ) fun _ ↦ 1 := by
    ext
    simp [vecMulVec_apply]
  rw [sq]
  nth_rewrite 2 [← det_transpose]
  rw [← det_mul, hN, hJ, det_smul_one_add_vecMulVec]
  simp [dotProduct, mul_comm]

end Matrix
