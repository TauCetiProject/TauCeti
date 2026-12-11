/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The shifted QR step on Hessenberg matrices

A shifted QR step factors `H - k • 1 = Q * R` with `R` upper triangular and replaces `H` by
`R * Q + k • 1`. When `Q` is unitary, this is the unitary similarity `Qᴴ * H * Q`
(`TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul`). The QR algorithm is run on upper Hessenberg
matrices because the step keeps that shape, which this file proves together with the finer
behaviour of the step on unreduced Hessenberg matrices.

The key observation concerns a factorization `M = Q * R` of an upper Hessenberg matrix `M` of
order `n + 1` with `R` upper triangular. If the leading diagonal entries `R j j`, `j < n`, are
nonzero, then `Q` is upper Hessenberg, so `R * Q` is upper Hessenberg too. For an unreduced `M`
these entries are always nonzero, whatever the factorization: a zero among them would make the
columns `0, …, n - 1` of `M` linearly dependent. The subdiagonal of the step is then
`R (j + 1) (j + 1) * H (j + 1) j / R j j`. Hence, for an unreduced Hessenberg `H`:

* if `k` is not an eigenvalue, the step is again unreduced Hessenberg;
* if `k` is an eigenvalue and `Q` is nonsingular, the last diagonal entry of `R` vanishes, so the
  last row of the step is `(0, …, 0, k)`: the step *deflates*, exposing the eigenvalue `k`, and
  its leading block of order `n` is unreduced Hessenberg.

None of this needs `Q` to be unitary: the statements hold for every factorization with an upper
triangular `R` over a field (and a nonsingular `Q` for the deflation). When `R` is nonsingular,
`Q = (H - k • 1) * R⁻¹` and the step is the similarity `R * (H - k • 1) * R⁻¹ + k • 1`
(`TauCeti.shiftedQRStep_eq_mul_mul_inv`) by an upper triangular matrix, which multiplies the
subdiagonal entry `H (j + 1) j` by the unit `R (j + 1) (j + 1) * R⁻¹ j j`. This shows that the
step keeps upper Hessenberg and unreduced Hessenberg form over any commutative ring, as soon as
`det R` is a unit. A Hermitian matrix stays
Hermitian under a step with unitary `Q` (`Matrix.IsHermitian.shiftedQRStep`). So when the step of
a Hermitian upper Hessenberg matrix is upper Hessenberg, which holds when `H - k • 1` is
nonsingular or `H` is unreduced, the step is Hermitian tridiagonal
(`Matrix.IsHermitian.isTridiagonal_of_isUpperHessenberg`).

## Main results

* `Matrix.IsUpperTriangular.apply_castSucc_castSucc_ne_zero_of_eq_mul`: in a factorization
  `M = Q * R` of an unreduced Hessenberg matrix of order `n + 1` with `R` upper triangular, the
  diagonal entries `R j j`, `j < n`, are nonzero.
* `Matrix.IsUpperHessenberg.of_mul_isUpperTriangular`: if `Q * R` is upper Hessenberg, `R` upper
  triangular and its leading diagonal entries nonzero, then `Q` is upper Hessenberg.
* `Matrix.IsUpperHessenberg.shiftedQRStep_of_isUnit_det`,
  `Matrix.IsUnreducedHessenberg.shiftedQRStep_of_isUnit_det`: over a commutative ring, a shifted
  QR step with an upper triangular `R` whose determinant is a unit keeps upper Hessenberg and
  unreduced Hessenberg form.
* `Matrix.IsUpperHessenberg.shiftedQRStep`: a shifted QR step of an upper Hessenberg matrix with a
  nonsingular `H - k • 1` is upper Hessenberg.
* `Matrix.IsUnreducedHessenberg.isUpperHessenberg_shiftedQRStep`: for unreduced `H` this holds for
  every shift.
* `Matrix.IsUnreducedHessenberg.shiftedQRStep`: a shifted QR step of an unreduced Hessenberg
  matrix with a nonsingular `H - k • 1` is unreduced Hessenberg.
* `Matrix.IsUnreducedHessenberg.shiftedQRStep_apply_last_of_det_eq_zero`: **deflation.** At an
  eigenvalue shift the last row of the step is `(0, …, 0, k)`.
* `Matrix.IsUnreducedHessenberg.isUnreducedHessenberg_submatrix_castSucc_shiftedQRStep`: the
  leading block of order `n` of the step is unreduced Hessenberg, for every shift.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, p. 425
  and Theorem (6.6.5.5) with its proof, pp. 428–429.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Proposition 4.5 (p. 165).

The argument through the entries of `R * (H - k • 1) * R⁻¹` is adapted from B. Braams,
`lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/EigenvalueMethods/QRIteration.lean`, theorem `IsUnreducedHessenberg.shifted_qr_step`.
-/

public section

namespace Matrix

section CommRing

variable {m K : Type*} [Fintype m] [LinearOrder m] [SuccOrder m] [CommRing K]
  {H Q R : Matrix m m K}

/-- **A shifted QR step keeps upper Hessenberg form.** If `H` is upper Hessenberg and
`H - k • 1 = Q * R` with `R` upper triangular and nonsingular, then `R * Q + k • 1` is upper
Hessenberg. The entries lie in any commutative ring and the factor `Q` need not be unitary. -/
theorem IsUpperHessenberg.shiftedQRStep_of_isUnit_det (hH : H.IsUpperHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R) (hdet : IsUnit R.det) :
    (R * Q + k • 1).IsUpperHessenberg := by
  have hk : (k • (1 : Matrix m m K)).IsUpperTriangular := blockTriangular_one.smul k
  have hRi : R⁻¹.IsUpperTriangular := by
    let _ : Invertible R := invertibleOfIsUnitDet R hdet
    exact blockTriangular_inv_of_blockTriangular hR
  rw [TauCeti.shiftedQRStep_eq_mul_mul_inv k hQR hdet, Matrix.mul_assoc, sub_eq_add_neg]
  exact (hR.mul_isUpperHessenberg
    ((hH.add_isUpperTriangular hk.neg).mul_isUpperTriangular hRi)).add_isUpperTriangular hk

/-- **A shifted QR step keeps unreduced Hessenberg form.** If `H` is unreduced upper Hessenberg
and `H - k • 1 = Q * R` with `R` upper triangular and nonsingular, then `R * Q + k • 1` is
unreduced upper Hessenberg: its subdiagonal entries are those of `H` multiplied by the units
`R i i * R⁻¹ j j`. The entries lie in any commutative ring and the factor `Q` need not be
unitary. -/
theorem IsUnreducedHessenberg.shiftedQRStep_of_isUnit_det (hH : H.IsUnreducedHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R) (hdet : IsUnit R.det) :
    (R * Q + k • 1).IsUnreducedHessenberg := by
  have hk : (k • (1 : Matrix m m K)).IsUpperTriangular := blockTriangular_one.smul k
  obtain ⟨hRi, hd⟩ : R⁻¹.IsUpperTriangular ∧ ∀ i, R⁻¹ i i * R i i = 1 := by
    let _ : Invertible R := invertibleOfIsUnitDet R hdet
    exact ⟨blockTriangular_inv_of_blockTriangular hR, inv_apply_diag_mul_of_isUpperTriangular hR⟩
  have hRd (i : m) : IsUnit (R i i) := .of_mul_eq_one _ ((mul_comm _ _).trans (hd i))
  have hRid (i : m) : IsUnit (R⁻¹ i i) := .of_mul_eq_one _ (hd i)
  rw [TauCeti.shiftedQRStep_eq_mul_mul_inv k hQR hdet, Matrix.mul_assoc, sub_eq_add_neg]
  exact (((hH.add_isUpperTriangular hk.neg).mul_isUpperTriangular hRi
    fun i _ ↦ (hRid i).isRegular.right).isUpperTriangular_mul hR
    fun i _ ↦ (hRd i).isRegular.left).add_isUpperTriangular hk

end CommRing

variable {K : Type*} [Field K] {n : ℕ}

/-- In a factorization `M = Q * R` of an unreduced Hessenberg matrix `M` of order `n + 1` with
`R` upper triangular, the diagonal entries `R j j` with `j < n` are nonzero. The factor `Q` is
arbitrary. -/
theorem IsUpperTriangular.apply_castSucc_castSucc_ne_zero_of_eq_mul
    {M Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hR : R.IsUpperTriangular)
    (hM : M.IsUnreducedHessenberg) (hQR : M = Q * R) (j : Fin n) :
    R j.castSucc j.castSucc ≠ 0 := by
  intro hj
  -- The leading block `T` of `R` of order `n` is singular, so it has a nonzero null vector `v`.
  obtain ⟨v, hv, hTv⟩ := exists_mulVec_eq_zero_iff.2 <| not_not.1 fun h ↦
    (hR.submatrix_of_strictMono Fin.strictMono_castSucc).det_ne_zero_iff.1 h j hj
  -- Extended by `0`, `v` is a null vector of `R`, hence of `M = Q * R`.
  have hRw : R *ᵥ Fin.snoc v 0 = 0 := by
    have hRl (a : Fin n) : R (Fin.last n) a.castSucc = 0 := hR (Fin.castSucc_lt_last a)
    rw [mulVec_snoc_zero]
    ext i
    induction i using Fin.lastCases with
    | last => simp [mulVec, hRl]
    | cast i => rw [← submatrix_mulVec_apply R Fin.castSucc, hTv, Pi.zero_apply, Pi.zero_apply]
  have hMw : M *ᵥ Fin.snoc v 0 = 0 := by rw [hQR, ← mulVec_mulVec, hRw, mulVec_zero]
  -- But the rows `1, …, n` of the columns `0, …, n - 1` of `M` form a nonsingular matrix.
  rw [mulVec_snoc_zero] at hMw
  refine hv (eq_zero_of_mulVec_eq_zero hM.det_submatrix_succ_castSucc_ne_zero ?_)
  ext i
  rw [submatrix_mulVec_apply, hMw, Pi.zero_apply, Pi.zero_apply]

/-- If `Q * R` is upper Hessenberg of order `n + 1`, `R` is upper triangular and the diagonal
entries `R j j` with `j < n` are nonzero, then `Q` is upper Hessenberg. -/
theorem IsUpperHessenberg.of_mul_isUpperTriangular {Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (h : (Q * R).IsUpperHessenberg) (hR : R.IsUpperTriangular)
    (hd : ∀ j : Fin n, R j.castSucc j.castSucc ≠ 0) : Q.IsUpperHessenberg := by
  -- The columns `0, …, n - 1` of `Q` are those of `Q * R` times the inverse of the leading
  -- block `T` of `R`, which is upper triangular.
  set T := R.submatrix Fin.castSucc Fin.castSucc
  have hT : T.IsUpperTriangular := hR.submatrix_of_strictMono Fin.strictMono_castSucc
  have hdet : IsUnit T.det := isUnit_iff_ne_zero.2 (hT.det_ne_zero_iff.2 hd)
  have hQT : Q.submatrix id Fin.castSucc = (Q * R).submatrix id Fin.castSucc * T⁻¹ := by
    have hmul : Q.submatrix id Fin.castSucc * T = (Q * R).submatrix id Fin.castSucc := by
      ext i j
      have hRj : R (Fin.last n) j.castSucc = 0 := hR (Fin.castSucc_lt_last j)
      simp [T, Matrix.mul_apply, Fin.sum_univ_castSucc, hRj]
    rw [← hmul, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hTinv : T⁻¹.IsUpperTriangular :=
    letI := T.invertibleOfIsUnitDet hdet
    blockTriangular_inv_of_blockTriangular hT
  rw [isUpperHessenberg_fin_iff] at h ⊢
  intro i j hji
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := j)
    (Fin.ne_last_of_lt (b := i) (Fin.lt_def.2 (by omega)))
  have hQij := congr_fun (congr_fun hQT i) j
  simp only [submatrix_apply, id] at hQij
  rw [hQij, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rcases le_or_gt b j with hbj | hjb
  · rw [submatrix_apply, id, h _ _ (by simp at hji ⊢; omega), zero_mul]
  · rw [hTinv hjb, mul_zero]

/-- In a factorization `H - k • 1 = Q * R` of an upper Hessenberg `H` of order `n + 1` with `R`
upper triangular and nonzero diagonal entries `R j j`, `j < n`, the factor `Q` is upper
Hessenberg. -/
private theorem IsUpperHessenberg.isUpperHessenberg_of_sub_smul_one_eq_mul
    {H Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUpperHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R)
    (hd : ∀ j : Fin n, R j.castSucc j.castSucc ≠ 0) : Q.IsUpperHessenberg :=
  (hQR ▸ hH.sub_smul_one k).of_mul_isUpperTriangular hR hd

/-- The step `R * Q + k • 1` from `H - k • 1 = Q * R` is upper Hessenberg as soon as `H` is
upper Hessenberg, `R` is upper triangular and the diagonal entries `R j j` with `j < n` are
nonzero. -/
theorem IsUpperHessenberg.shiftedQRStep_of_apply_castSucc_castSucc_ne_zero
    {H Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUpperHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R)
    (hd : ∀ j : Fin n, R j.castSucc j.castSucc ≠ 0) : (R * Q + k • 1).IsUpperHessenberg :=
  (hR.mul_isUpperHessenberg
    (hH.isUpperHessenberg_of_sub_smul_one_eq_mul k hR hQR hd)).add_smul_one k

/-- The subdiagonal of the step `R * Q + k • 1` from `H - k • 1 = Q * R`, for `H` upper
Hessenberg and `R` upper triangular with nonzero diagonal entries `R j j`, `j < n`:
`(R * Q + k • 1) (j + 1) j * R j j = R (j + 1) (j + 1) * H (j + 1) j`. -/
theorem IsUpperHessenberg.shiftedQRStep_apply_succ_castSucc_mul
    {H Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUpperHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R)
    (hd : ∀ j : Fin n, R j.castSucc j.castSucc ≠ 0) (j : Fin n) :
    (R * Q + k • 1) j.succ j.castSucc * R j.castSucc j.castSucc =
      R j.succ j.succ * H j.succ j.castSucc := by
  have hQ := hH.isUpperHessenberg_of_sub_smul_one_eq_mul k hR hQR hd
  have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne'
  have hstep : (R * Q) j.succ j.castSucc = R j.succ j.succ * Q j.succ j.castSucc := by
    simpa using hR.mul_apply_succ hQ j.castSucc
  have hH' : H j.succ j.castSucc = Q j.succ j.castSucc * R j.castSucc j.castSucc := by
    have := congr_fun (congr_fun hQR j.succ) j.castSucc
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hne, smul_zero, sub_zero] at this
    rw [this]
    simpa using hQ.mul_apply_succ hR (not_isMax_of_lt j.castSucc_lt_last)
  rw [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hne, smul_zero, add_zero, hstep, hH',
    mul_assoc]

/-- For an unreduced Hessenberg `H` of order `n + 1` and a factorization `H - k • 1 = Q * R` with
`R` upper triangular, the subdiagonal entry `(R * Q + k • 1) (j + 1) j` of the shifted QR step is
nonzero as soon as `R (j + 1) (j + 1)` is. -/
theorem IsUnreducedHessenberg.shiftedQRStep_apply_succ_castSucc_ne_zero
    {H Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUnreducedHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R) (j : Fin n)
    (hj : R j.succ j.succ ≠ 0) : (R * Q + k • 1) j.succ j.castSucc ≠ 0 := by
  intro h
  have := hH.isUpperHessenberg.shiftedQRStep_apply_succ_castSucc_mul k hR hQR
    (hR.apply_castSucc_castSucc_ne_zero_of_eq_mul (hH.sub_smul_one k) hQR) j
  rw [h, zero_mul] at this
  exact mul_ne_zero hj (hH.apply_succ_castSucc_ne_zero j) this.symm

/-- **Hessenberg form is preserved.** If `H` is upper Hessenberg, `H - k • 1 = Q * R` with `R`
upper triangular and `H - k • 1` is nonsingular, then the shifted QR step `R * Q + k • 1` is
upper Hessenberg. For an unreduced `H` the nonsingularity is not needed
(`Matrix.IsUnreducedHessenberg.isUpperHessenberg_shiftedQRStep`). -/
theorem IsUpperHessenberg.shiftedQRStep {H Q R : Matrix (Fin n) (Fin n) K}
    (hH : H.IsUpperHessenberg) (k : K) (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R)
    (hk : (H - k • 1).det ≠ 0) : (R * Q + k • 1).IsUpperHessenberg := by
  rw [hQR, det_mul] at hk
  exact hH.shiftedQRStep_of_isUnit_det k hR hQR (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hk))

/-- For an unreduced Hessenberg `H`, every shifted QR step `R * Q + k • 1` from
`H - k • 1 = Q * R` with `R` upper triangular is upper Hessenberg, whether or not `k` is an
eigenvalue of `H`. -/
theorem IsUnreducedHessenberg.isUpperHessenberg_shiftedQRStep {H Q R : Matrix (Fin n) (Fin n) K}
    (hH : H.IsUnreducedHessenberg) (k : K) (hR : R.IsUpperTriangular)
    (hQR : H - k • 1 = Q * R) : (R * Q + k • 1).IsUpperHessenberg := by
  cases n with
  | zero => exact isUpperHessenberg_fin_iff.2 fun i ↦ i.elim0
  | succ n =>
    exact hH.isUpperHessenberg.shiftedQRStep_of_apply_castSucc_castSucc_ne_zero k hR hQR
      (hR.apply_castSucc_castSucc_ne_zero_of_eq_mul (hH.sub_smul_one k) hQR)

/-- **Unreduced steps.** If `H` is unreduced Hessenberg, `H - k • 1 = Q * R` with `R` upper
triangular and `k` is not an eigenvalue of `H`, then the shifted QR step `R * Q + k • 1` is
unreduced Hessenberg. -/
theorem IsUnreducedHessenberg.shiftedQRStep {H Q R : Matrix (Fin n) (Fin n) K}
    (hH : H.IsUnreducedHessenberg) (k : K) (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R)
    (hk : (H - k • 1).det ≠ 0) : (R * Q + k • 1).IsUnreducedHessenberg := by
  rw [hQR, det_mul] at hk
  exact hH.shiftedQRStep_of_isUnit_det k hR hQR (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hk))

/-- **Deflation.** If `H` is unreduced Hessenberg of order `n + 1`, `H - k • 1 = Q * R` with `Q`
nonsingular and `R` upper triangular, and `k` is an eigenvalue of `H`, then the last row of the
shifted QR step `R * Q + k • 1` is `(0, …, 0, k)`. -/
theorem IsUnreducedHessenberg.shiftedQRStep_apply_last_of_det_eq_zero
    {H Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUnreducedHessenberg) (k : K)
    (hQ : Q.det ≠ 0) (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R)
    (hk : (H - k • 1).det = 0) :
    (R * Q + k • 1) (Fin.last n) = Pi.single (Fin.last n) k := by
  -- The leading diagonal entries of `R` are nonzero while `det R = 0`, so `R` has zero last row.
  have hd := hR.apply_castSucc_castSucc_ne_zero_of_eq_mul (hH.sub_smul_one k) hQR
  rw [hQR, det_mul, det_of_isUpperTriangular hR, Fin.prod_univ_castSucc] at hk
  have hlast : R (Fin.last n) (Fin.last n) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left hQ)).resolve_left
      (Finset.prod_ne_zero_iff.2 fun j _ ↦ hd j)
  have hrow : ∀ a, R (Fin.last n) a = 0 := fun a ↦ by
    induction a using Fin.lastCases with
    | last => exact hlast
    | cast a => exact hR (Fin.castSucc_lt_last a)
  ext j
  simp [Matrix.mul_apply, hrow, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- For an unreduced Hessenberg `H` of order `n + 1` and every factorization
`H - k • 1 = Q * R` with `R` upper triangular, the leading block of order `n` of the shifted QR
step `R * Q + k • 1` is unreduced Hessenberg, whether or not `k` is an eigenvalue of `H`. At an
eigenvalue shift, together with
`Matrix.IsUnreducedHessenberg.shiftedQRStep_apply_last_of_det_eq_zero`, the QR algorithm
continues on this block. -/
theorem IsUnreducedHessenberg.isUnreducedHessenberg_submatrix_castSucc_shiftedQRStep
    {H Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUnreducedHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R) :
    ((R * Q + k • 1).submatrix Fin.castSucc Fin.castSucc).IsUnreducedHessenberg := by
  have hd := hR.apply_castSucc_castSucc_ne_zero_of_eq_mul (hH.sub_smul_one k) hQR
  have hHess := hH.isUpperHessenberg_shiftedQRStep k hR hQR
  cases n with
  | zero => exact isUnreducedHessenberg_fin_iff.2 ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n =>
    refine isUnreducedHessenberg_fin_succ_iff.2 ⟨isUpperHessenberg_fin_iff.2 fun i j hji ↦
      isUpperHessenberg_fin_iff.1 hHess _ _ (by simpa using hji), fun j ↦ ?_⟩
    have := hH.shiftedQRStep_apply_succ_castSucc_ne_zero k hR hQR j.castSucc
    rw [Fin.succ_castSucc] at this
    exact this (hd j.succ)

end Matrix
