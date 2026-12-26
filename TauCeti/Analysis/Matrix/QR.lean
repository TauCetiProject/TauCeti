/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The QR factorization

Every `m × n` matrix `A` over `𝕜 = ℝ` or `ℂ` is `Q R` with `Q` unitary and `R` upper trapezoidal
(`R i j = 0` for `j < i`). For `n ≤ m`, keeping the first `n` columns of `Q` and the first `n`
rows of `R` gives a *reduced* QR factorization `A = Q R` with `Qᴴ Q = 1` and `R` upper
triangular of order `n`.

In every reduced QR factorization `Rᴴ R = Aᴴ A`. At full column rank `R` is nonsingular and
the columns of `Q` span the range of `A`. With positive real diagonal, `R` is a Cholesky factor
of the positive definite matrix `Aᴴ A`, and the reduced QR factorization is unique. For real
`A` of full column rank, `R` with positive diagonal is the transpose of the Cholesky factor
`TauCeti.cholesky` of `Aᵀ A`.

## Main definitions

* `Matrix.IsReducedQR A Q R`: `Qᴴ Q = 1`, `R` is upper triangular and `A = Q R`.

## Main results

* `Matrix.exists_unitary_mul_upperTrapezoidal`: the full QR factorization, for any shape and
  rank, by Gram–Schmidt orthonormalization of the columns.
* `Matrix.exists_isReducedQR`: the reduced QR factorization, for `n ≤ m`.
* `Matrix.IsReducedQR.gram_and_range`: `Rᴴ R = Aᴴ A`; at rank `n`, `det R ≠ 0` and `Q` and `A`
  have the same range.
* `Matrix.existsUnique_isReducedQR`: at rank `n` the reduced QR factorization with positive real
  diagonal of `R` exists and is unique.
* `TauCeti.exists_phase_of_mul_eq_mul`: two QR factorizations `Q₁ R₁ = Q₂ R₂` of a nonsingular
  square matrix, with `Q₁`, `Q₂` unitary, differ by a phase matrix: `Q₂ = Q₁ S` and `R₂ = Sᴴ R₁`
  with `S = diagonal s`, `‖s i‖ = 1`.
* `TauCeti.eq_and_eq_of_mul_eq_mul_of_pos`: such factorizations with positive real diagonals of
  `R₁`, `R₂` coincide.
* `TauCeti.exists_phase_tendsto_of_tendsto_mul`: the QR factorization is continuous up to phases:
  if `P k * V k` tends to a nonsingular `U * T`, with `P k`, `U` unitary and `V k`, `T` upper
  triangular, then `P k * S k → U` and `(S k)ᴴ * V k → T` for some phase matrices `S k`.
* `TauCeti.norm_sub_le_card_mul_of_mul_eq_mul`: if `Q₀ * M = W * V` with `Q₀`, `W` real
  orthogonal and `V` upper triangular, then `‖W - Q₀‖ ≤ card n * (‖M - 1‖ + ‖W - Q₀‖ ^ 2)` in the
  spectral norm.
* `TauCeti.exists_forall_exists_norm_mul_diagonal_sub_le`: the orthogonal QR factor is Lipschitz
  at the identity up to signs: there is `C` such that `Q₀ * M = P * V` as above implies
  `‖P * S - Q₀‖ ≤ C * ‖M - 1‖` for a sign matrix `S`.
* `Matrix.IsReducedQR.transpose_eq_cholesky`: for real `A` of rank `n`, the factor `R` with
  positive diagonal is the transpose of the Cholesky factor of `Aᵀ A`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorems 7.1 and 7.2.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, Theorems 5.2.1 and 5.2.2.
* Å. Björck, *Numerical Methods for Least Squares Problems*, 2nd ed., SIAM, 2024,
  Theorem 2.2.2.
* The full QR factorization and the uniqueness argument are adapted from
  `exists_unitary_mul_upperTrapezoidal` and `existsUnique_thinQR` in `NASC/DirectMethods/QR.lean`
  of https://github.com/bjbraams/lean-NASC.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Full QR factorization.** Every `m × n` matrix, of any shape and rank, is a unitary matrix
times an upper trapezoidal one. -/
theorem exists_unitary_mul_upperTrapezoidal {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ Q ∈ unitary (Matrix (Fin m) (Fin m) 𝕜), ∃ R : Matrix (Fin m) (Fin n) 𝕜,
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → R i j = 0) ∧ A = Q * R := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  let g := EuclideanSpace.basisFun (Fin n) 𝕜
  -- Orthonormalize the columns of `A`, padded with zeros to `m` vectors.
  let f (j : Fin m) := if h : j.val < n then A.toEuclideanLin (g ⟨j.val, h⟩) else 0
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let q := InnerProductSpace.gramSchmidtOrthonormalBasis hd f
  let R := A.toEuclideanLin.toMatrix g.toBasis q.toBasis
  refine ⟨e.toBasis.toMatrix q.toBasis, e.toMatrix_orthonormalBasis_mem_unitary q, R,
    fun i j hij ↦ ?_, ?_⟩
  · have hf : f ⟨j.val, hij.trans i.isLt⟩ = A.toEuclideanLin (g j) := dite_eq_left j.isLt
    have hR : R i j = q.repr (A.toEuclideanLin (g j)) i := by
      simp only [R, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]
    rw [hR, ← hf]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f
      (Fin.mk_lt_mk.mpr hij)
  · dsimp only [R]
    rw [basis_toMatrix_mul_linearMap_toMatrix,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- A *reduced QR factorization* `A = Q R` of an `m × n` matrix: `Q` (of size `m × n`) has
orthonormal columns and `R` (of order `n`) is upper triangular. -/
def IsReducedQR {m : Type*} [Fintype m] {n : ℕ} (A Q : Matrix m (Fin n) 𝕜)
    (R : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ A = Q * R

section ReducedAPI

variable {m : Type*} [Fintype m] {n : ℕ}
variable {A Q : Matrix m (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}

/-- A reduced QR factorization consists of orthonormal columns, an upper triangular factor,
and the factorization identity. -/
theorem isReducedQR_iff :
    IsReducedQR A Q R ↔ Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ A = Q * R := (Iff.rfl)

/-- Construct a reduced QR factorization from its three defining properties. -/
theorem IsReducedQR.mk' (hQ : Qᴴ * Q = 1) (hR : R.IsUpperTriangular) (hA : A = Q * R) :
    IsReducedQR A Q R :=
  isReducedQR_iff.mpr ⟨hQ, hR, hA⟩

/-- The columns of the orthogonal factor in a reduced QR factorization are orthonormal. -/
theorem IsReducedQR.conjTranspose_mul_self_eq_one (h : IsReducedQR A Q R) : Qᴴ * Q = 1 :=
  (isReducedQR_iff.mp h).1

/-- The square factor in a reduced QR factorization is upper triangular. -/
theorem IsReducedQR.isUpperTriangular (h : IsReducedQR A Q R) : R.IsUpperTriangular :=
  (isReducedQR_iff.mp h).2.1

/-- A reduced QR factorization reconstructs the original matrix. -/
theorem IsReducedQR.eq_mul (h : IsReducedQR A Q R) : A = Q * R :=
  (isReducedQR_iff.mp h).2.2

end ReducedAPI

/-- **Reduced QR factorization.** For `n ≤ m` every `m × n` matrix has a reduced QR
factorization: the first `n` columns of `Q` and rows of `R` in a full QR factorization. -/
theorem exists_isReducedQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (hnm : n ≤ m) :
    ∃ Q R, IsReducedQR A Q R := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := exists_unitary_mul_upperTrapezoidal A
  let c : Fin n → Fin m := Fin.castLE hnm
  refine ⟨Q.submatrix id c, R.submatrix c id,
    IsReducedQR.mk' ?_ (fun i j hij ↦ hR (c i) j hij) ?_⟩
  · have hQQ : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hQQ,
      submatrix_one _ (Fin.castLE_injective hnm)]
  · simpa only [submatrix_id_id] using
      submatrix_mul_of_injective_right Q R id c id (Fin.castLE_injective hnm) (fun k j hkj ↦ by
        have hk : k.val < n := by
          by_contra hk
          exact hkj (hR k j (j.isLt.trans_le (Nat.le_of_not_gt hk)))
        exact ⟨⟨k.val, hk⟩, rfl⟩)

section Reduced

variable {m : Type*} [Fintype m] {n : ℕ}

/-- The triangular factor in a reduced QR factorization has the same Gram matrix as `A`. -/
theorem IsReducedQR.conjTranspose_mul_self {A Q : Matrix m (Fin n) 𝕜}
    {R : Matrix (Fin n) (Fin n) 𝕜} (h : IsReducedQR A Q R) : Rᴴ * R = Aᴴ * A := by
  rw [h.eq_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ,
    h.conjTranspose_mul_self_eq_one, Matrix.one_mul]

/-- At full column rank, the triangular factor in a reduced QR factorization is nonsingular. -/
theorem IsReducedQR.det_ne_zero {A Q : Matrix m (Fin n) 𝕜}
    {R : Matrix (Fin n) (Fin n) 𝕜} (h : IsReducedQR A Q R) (hA : A.rank = n) : R.det ≠ 0 := by
  have hinj := (rank_eq_card_iff_mulVec_injective A).mp (hA.trans (Fintype.card_fin n).symm)
  have hd := (isUnit_iff_isUnit_det _).mp (PosDef.conjTranspose_mul_self A hinj).isUnit
  rw [← h.conjTranspose_mul_self, det_mul] at hd
  exact right_ne_zero_of_mul hd.ne_zero

/-- At full column rank, the orthogonal factor and the original matrix have the same range. -/
theorem IsReducedQR.range_toEuclideanLin_eq {A Q : Matrix m (Fin n) 𝕜}
    {R : Matrix (Fin n) (Fin n) 𝕜} (h : IsReducedQR A Q R) (hA : A.rank = n) :
    LinearMap.range (toEuclideanLin Q) = LinearMap.range (toEuclideanLin A) := by
  have hd := isUnit_iff_ne_zero.mpr (h.det_ne_zero hA)
  apply le_antisymm
  · have hQ : Q = A * R⁻¹ := by
      rw [h.eq_mul, Matrix.mul_assoc, mul_nonsing_inv R hd, Matrix.mul_one]
    rw [hQ, toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · rw [h.eq_mul, toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _

/-- **Gram matrix and range.** In every reduced QR factorization `Rᴴ R = Aᴴ A`. At full column
rank, `R` is nonsingular and the columns of `Q` span the range of `A`. -/
theorem IsReducedQR.gram_and_range {A Q : Matrix m (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsReducedQR A Q R) :
    Rᴴ * R = Aᴴ * A ∧
      (A.rank = n → R.det ≠ 0 ∧
        LinearMap.range (toEuclideanLin Q) = LinearMap.range (toEuclideanLin A)) :=
  ⟨h.conjTranspose_mul_self, fun hA ↦ ⟨h.det_ne_zero hA, h.range_toEuclideanLin_eq hA⟩⟩

/-- Two reduced QR factorizations of the same matrix whose triangular factors have positive
diagonals coincide. -/
theorem IsReducedQR.eq_of_pos {A Q Q' : Matrix m (Fin n) 𝕜} {R R' : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsReducedQR A Q R) (h' : IsReducedQR A Q' R') (hp : ∀ i, 0 < R i i)
    (hp' : ∀ i, 0 < R' i i) : Q' = Q ∧ R' = R := by
  have hd : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr (h.isUpperTriangular.det_ne_zero_iff.mpr fun i ↦ (hp i).ne')
  -- Both triangular factors are Cholesky factors of `Aᴴ * A`.
  have hR : R' = R := h'.isUpperTriangular.eq_of_conjTranspose_mul_self_eq h.isUpperTriangular hp'
    hp (h'.conjTranspose_mul_self.trans h.conjTranspose_mul_self.symm)
  refine ⟨?_, hR⟩
  have hQ : Q' * R = Q * R := by rw [← h.eq_mul, ← hR, ← h'.eq_mul]
  let _ : Invertible R := invertibleOfIsUnitDet R hd
  exact (mul_left_inj_of_invertible R).1 hQ

/-- **Uniqueness of the reduced QR factorization.** At full column rank the reduced QR
factorization with positive real diagonal of `R` exists and is unique. -/
theorem existsUnique_isReducedQR (A : Matrix m (Fin n) 𝕜) (hA : A.rank = n) :
    ∃! QR : Matrix m (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      IsReducedQR A QR.1 QR.2 ∧ ∀ i, 0 < RCLike.re (QR.2 i i) ∧ RCLike.im (QR.2 i i) = 0 := by
  simp only [← RCLike.pos_iff]
  -- `R` is the Cholesky factor of `Aᴴ A`, and `Q = A R⁻¹`.
  have hinj := (rank_eq_card_iff_mulVec_injective A).mp (hA.trans (Fintype.card_fin n).symm)
  obtain ⟨R, hRt, hRp, hR⟩ :=
    (PosDef.conjTranspose_mul_self A hinj).exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hd : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr (hRt.det_ne_zero_iff.mpr fun i ↦ (hRp i).ne')
  have hQ : (A * R⁻¹)ᴴ * (A * R⁻¹) = 1 := by
    calc
      (A * R⁻¹)ᴴ * (A * R⁻¹) = R⁻¹ᴴ * (Aᴴ * A) * R⁻¹ := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = (R * R⁻¹)ᴴ * (R * R⁻¹) := by
        rw [← hR]
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [mul_nonsing_inv _ hd]
  have hQR : A = A * R⁻¹ * R := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
  have hex : IsReducedQR A (A * R⁻¹) R := .mk' hQ hRt hQR
  refine ⟨(A * R⁻¹, R), ⟨hex, hRp⟩, fun ⟨Q', R'⟩ ⟨h', hp'⟩ ↦ ?_⟩
  obtain ⟨hq, hr⟩ := hex.eq_of_pos h' hRp hp'
  exact Prod.ext hq hr

end Reduced

/-- **The real case and the Cholesky factor.** For a real `m × n` matrix `A` of rank `n`
(equivalently, with `Aᵀ A` positive definite), the factor `R` with positive diagonal of a reduced
QR factorization is the transpose of the Cholesky factor of `Aᵀ A`. -/
theorem IsReducedQR.transpose_eq_cholesky {m : Type*} [Fintype m] {n : ℕ}
    {A Q : Matrix m (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (h : IsReducedQR A Q R)
    (hp : ∀ i, 0 < R i i) (hA : (Aᵀ * A).PosDef) :
    Rᵀ = (TauCeti.cholesky ⟨⟨Aᵀ * A, hA.isHermitian.isSelfAdjoint⟩, hA⟩).val := by
  have hL := TauCeti.eq_cholesky_of_mul_transpose_self_eq
    ⟨⟨Aᵀ * A, hA.isHermitian.isSelfAdjoint⟩, hA⟩ ⟨Rᵀ, h.isUpperTriangular.transpose, hp⟩ (by
      simpa only [transpose_transpose, conjTranspose_eq_transpose_of_trivial] using
        h.conjTranspose_mul_self)
  exact congrArg Subtype.val hL

end Matrix

/-! ### Phases of square QR factorizations -/

open Matrix

namespace TauCeti

section Phase

variable {𝕜 : Type*} [NormedField 𝕜] [StarRing 𝕜] [CStarRing 𝕜] {n : Type*} [Fintype n]
  [LinearOrder n]

/-- **QR factorizations are unique up to phases.** Two QR factorizations `M = Q₁ R₁ = Q₂ R₂` of a
nonsingular square matrix over a normed field with a `C⋆` star structure (such as `ℝ` or `ℂ`),
with `Q₁`, `Q₂` unitary and `R₁`, `R₂` upper triangular, differ by a phase matrix
`S = diagonal s` with `‖s i‖ = 1` for every `i`: `Q₂ = Q₁ S` and `R₂ = Sᴴ R₁`. -/
theorem exists_phase_of_mul_eq_mul {M Q₁ Q₂ R₁ R₂ : Matrix n n 𝕜} (hM : M.det ≠ 0)
    (hQ₁ : Q₁ ∈ unitary (Matrix n n 𝕜)) (hQ₂ : Q₂ ∈ unitary (Matrix n n 𝕜))
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular) (h₁ : M = Q₁ * R₁)
    (h₂ : M = Q₂ * R₂) :
    ∃ s : n → 𝕜, (∀ i, ‖s i‖ = 1) ∧ Q₂ = Q₁ * diagonal s ∧ R₂ = (diagonal s)ᴴ * R₁ := by
  -- cancellation of a unitary factor on the left, in both orders
  have cancel {Q : Matrix n n 𝕜} (hQ : Q ∈ unitary (Matrix n n 𝕜)) (X : Matrix n n 𝕜) :
      Qᴴ * (Q * X) = X ∧ Q * (Qᴴ * X) = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hQ, Unitary.mul_star_self_of_mem hQ, Matrix.one_mul]
    exact ⟨rfl, rfl⟩
  have h₁' : Q₁ᴴ * M = R₁ := by rw [h₁, (cancel hQ₁ _).1]
  have h₂' : Q₂ᴴ * M = R₂ := by rw [h₂, (cancel hQ₂ _).1]
  have hd : IsUnit R₂.det := by
    rw [h₂, det_mul] at hM
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hM)
  let _ := invertibleOfIsUnitDet R₂ hd
  -- `W = Q₁ᴴ Q₂ = R₁ R₂⁻¹` is unitary and upper triangular, hence a diagonal matrix
  set W := Q₁ᴴ * Q₂ with hW
  have hWu : W ∈ unitary (Matrix n n 𝕜) := mul_mem (Unitary.star_mem hQ₁) hQ₂
  have hWt : W.IsUpperTriangular := by
    have hQ : Q₂ = M * R₂⁻¹ := by rw [h₂, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
    rw [hW, hQ, ← Matrix.mul_assoc, h₁']
    exact hR₁.mul (blockTriangular_inv_of_blockTriangular hR₂)
  obtain ⟨hWd, hWn⟩ := diagonal_diag_eq_and_norm_eq_one_of_mem_unitary_of_isUpperTriangular hWu hWt
  refine ⟨W.diag, hWn, ?_, ?_⟩
  · rw [hWd, hW, (cancel hQ₁ _).2]
  · rw [hWd, hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← h₁',
      (cancel hQ₁ _).2, h₂']

end Phase

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

/-- **Uniqueness of square QR factorizations with positive diagonal.** Two QR factorizations
`Q₁ R₁ = Q₂ R₂` of the same square matrix, with unitary `Q₁`, `Q₂` and upper triangular `R₁`,
`R₂` with positive real diagonals, coincide. -/
theorem eq_and_eq_of_mul_eq_mul_of_pos {Q₁ Q₂ R₁ R₂ : Matrix n n 𝕜}
    (hQ₁ : Q₁ ∈ unitary (Matrix n n 𝕜)) (hQ₂ : Q₂ ∈ unitary (Matrix n n 𝕜))
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hp₁ : ∀ i, 0 < RCLike.re (R₁ i i) ∧ RCLike.im (R₁ i i) = 0)
    (hp₂ : ∀ i, 0 < RCLike.re (R₂ i i) ∧ RCLike.im (R₂ i i) = 0) (h : Q₁ * R₁ = Q₂ * R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hpos₁ (i : n) : 0 < R₁ i i := RCLike.pos_iff.mpr (hp₁ i)
  have hpos₂ (i : n) : 0 < R₂ i i := RCLike.pos_iff.mpr (hp₂ i)
  have hdet : (Q₁ * R₁).det ≠ 0 := by
    have hQ : IsUnit Q₁ := (Unitary.toUnits ⟨Q₁, hQ₁⟩).isUnit
    rw [det_mul, det_of_isUpperTriangular hR₁]
    exact mul_ne_zero ((isUnit_iff_isUnit_det Q₁).mp hQ).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos₁ i).ne')
  obtain ⟨s, hs, hQ, hR⟩ := exists_phase_of_mul_eq_mul hdet hQ₁ hQ₂ hR₁ hR₂ rfl h
  -- each phase `star (s i) = R₂ i i / R₁ i i` is positive of norm `1`, hence `1`
  have hs1 : s = fun _ ↦ 1 := by
    funext i
    have hi : R₂ i i = star (s i) * R₁ i i := by
      rw [hR, diagonal_conjTranspose, diagonal_mul, Pi.star_apply]
    have hpos : 0 < star (s i) := by
      simpa [hi, (hpos₁ i).ne'] using div_pos (hpos₂ i) (hpos₁ i)
    have h1 : star (s i) = 1 := by
      rw [← RCLike.norm_of_nonneg' hpos.le, norm_star, hs, RCLike.ofReal_one]
    simpa using congrArg star h1
  rw [hs1, diagonal_one, Matrix.mul_one] at hQ
  rw [hs1, diagonal_one, conjTranspose_one, Matrix.one_mul] at hR
  exact ⟨hQ.symm, hR.symm⟩

section Continuity

open Filter Topology

variable {ι : Type*} {l : Filter ι}

/-- The phase `star z / ‖z‖` that rotates `z` onto the positive half-line, and `1` at `z = 0`. -/
private noncomputable def conjPhase (z : 𝕜) : 𝕜 := if z = 0 then 1 else star z / (‖z‖ : 𝕜)

private theorem norm_conjPhase (z : 𝕜) : ‖conjPhase z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [conjPhase, hz]

private theorem tendsto_conjPhase {z : 𝕜} (hz : ‖z‖ = 1) :
    Tendsto (conjPhase (𝕜 := 𝕜)) (𝓝 z) (𝓝 (star z)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have h0 : ((‖z‖ : ℝ) : 𝕜) ≠ 0 := by simpa using hz0
  have h : Tendsto (fun y : 𝕜 ↦ star y / (‖y‖ : 𝕜)) (𝓝 z) (𝓝 (star z / (‖z‖ : 𝕜))) :=
    (continuous_star.tendsto z).div
      ((RCLike.continuous_ofReal.comp continuous_norm).tendsto z) h0
  rw [hz, RCLike.ofReal_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
  exact (ite_eq_right hy).symm

/-- If unitary matrices `W k` times upper triangular matrices `N k` tend to the identity, then the
`W k` tend to the identity after multiplication by the phases of their diagonal entries. -/
private theorem tendsto_mul_diagonal_conjPhase {W N : ι → Matrix n n 𝕜}
    (hW : ∀ k, W k ∈ unitary (Matrix n n 𝕜)) (hN : ∀ k, (N k).IsUpperTriangular)
    (h : Tendsto (fun k ↦ W k * N k) l (𝓝 1)) :
    Tendsto (fun k ↦ W k * diagonal fun i ↦ conjPhase (W k i i)) l (𝓝 1) := by
  -- By compactness of the unitary group it is enough to argue along an ultrafilter on which `W k`
  -- converges, to a unitary matrix `W₀`.
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun g hg ↦ ?_
  obtain ⟨W₀, hW₀, hle⟩ :=
    Matrix.isCompact_unitary.ultrafilter_le_nhds' (g.map W)
      (Ultrafilter.mem_map.mpr (Eventually.of_forall hW : ∀ᶠ k in (g : Filter ι), _))
  have hlim : Tendsto W g (𝓝 W₀) := by
    rwa [Ultrafilter.coe_map] at hle
  -- The upper triangular matrices `N k = (W k)ᴴ * (W k * N k)` tend to `W₀ᴴ`.
  have hNlim : Tendsto N g (𝓝 W₀ᴴ) := by
    have hstar := hlim.star
    simp only [star_eq_conjTranspose] at hstar
    rw [← Matrix.mul_one W₀ᴴ]
    refine (hstar.mul (h.mono_left hg)).congr fun k ↦ ?_
    rw [← star_eq_conjTranspose, Matrix.mul_mul_of_mul_eq (Unitary.star_mul_self_of_mem (hW k)),
      Matrix.one_mul]
  have hW₀t : W₀ᴴ.IsUpperTriangular :=
    (isClosed_setOfPred_blockTriangular (b := id)).mem_of_tendsto hNlim (.of_forall hN)
  -- So `W₀` is a phase matrix, and in the limit its phases are undone.
  obtain ⟨hd, hn⟩ := diagonal_diag_eq_and_norm_eq_one_of_mem_unitary_of_isUpperTriangular
    (Unitary.star_mem hW₀) hW₀t
  have hn' (i : n) : ‖W₀ i i‖ = 1 := by simpa using hn i
  have hphase : Tendsto (fun k ↦ diagonal fun i ↦ conjPhase (W k i i)) g
      (𝓝 (diagonal fun i ↦ star (W₀ i i))) := by
    have hcont : Continuous fun v : n → 𝕜 ↦ diagonal v := by fun_prop
    exact (hcont.tendsto _).comp <| tendsto_pi_nhds.2 fun i ↦
      (tendsto_conjPhase (hn' i)).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) i)
  have hone : W₀ * diagonal (fun i ↦ star (W₀ i i)) = 1 := by
    have hdiag : (fun i ↦ star (W₀ i i)) = (star W₀).diag :=
      funext fun i ↦ by rw [diag_apply, star_apply]
    rw [hdiag, hd, Unitary.mul_star_self_of_mem hW₀]
  exact hone ▸ hlim.mul hphase

/-- **The QR factorization is continuous up to phases.** Let `P k` be unitary and `V k` upper
triangular, and suppose that `P k * V k` tends to a nonsingular matrix `U * T` with `U` unitary
and `T` upper triangular. Then there are phase matrices `S k = diagonal (s k)`, `‖s k i‖ = 1`, with
`P k * S k → U` and `(S k)ᴴ * V k → T`. -/
theorem exists_phase_tendsto_of_tendsto_mul {P V : ι → Matrix n n 𝕜} {U T : Matrix n n 𝕜}
    (hP : ∀ k, P k ∈ unitary (Matrix n n 𝕜)) (hV : ∀ k, (V k).IsUpperTriangular)
    (hU : U ∈ unitary (Matrix n n 𝕜)) (hT : T.IsUpperTriangular) (hdet : T.det ≠ 0)
    (h : Tendsto (fun k ↦ P k * V k) l (𝓝 (U * T))) :
    ∃ s : ι → n → 𝕜, (∀ k i, ‖s k i‖ = 1) ∧
      Tendsto (fun k ↦ P k * diagonal (s k)) l (𝓝 U) ∧
      Tendsto (fun k ↦ (diagonal (s k))ᴴ * V k) l (𝓝 T) := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  -- Apply the previous lemma to `W k = Uᴴ * P k` and `N k = V k * T⁻¹`.
  have hW := tendsto_mul_diagonal_conjPhase (l := l)
    (fun k ↦ mul_mem (Unitary.star_mem hU) (hP k))
    (fun k ↦ (hV k).mul (BlockTriangular.inv hT)) (by
      have hlim := (h.const_mul Uᴴ).mul_const T⁻¹
      rw [Matrix.mul_mul_of_mul_eq hUU, Matrix.one_mul,
        mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hdet)] at hlim
      simpa only [star_eq_conjTranspose, Matrix.mul_assoc] using hlim)
  have hPs := hW.const_mul U
  simp only [star_eq_conjTranspose, ← Matrix.mul_assoc, hUU', Matrix.one_mul,
    Matrix.mul_one] at hPs
  refine ⟨_, fun k i ↦ norm_conjPhase _, hPs, ?_⟩
  have hlim := hPs.star.mul h
  simp only [star_eq_conjTranspose] at hlim
  rw [Matrix.mul_mul_of_mul_eq hUU, Matrix.one_mul] at hlim
  refine hlim.congr fun k ↦ ?_
  have hPP : (P k)ᴴ * P k = 1 := Unitary.star_mul_self_of_mem (hP k)
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_mul_of_mul_eq hPP, Matrix.one_mul]

end Continuity

/-! ### Orthogonal QR factors near a given one -/

section Rate

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- **An orthogonal QR factor near a given one.** Let `Q₀` and `W` be real orthogonal matrices
and `V` an upper triangular matrix with `Q₀ * M = W * V`. Then, in the spectral norm,
`‖W - Q₀‖ ≤ card n * (‖M - 1‖ + ‖W - Q₀‖ ^ 2)`. So `‖W - Q₀‖ ≤ 2 * card n * ‖M - 1‖` as soon as
`2 * card n * ‖W - Q₀‖ ≤ 1`. -/
theorem norm_sub_le_card_mul_of_mul_eq_mul {Q₀ W M V : Matrix n n ℝ}
    (hQ₀ : Q₀ ∈ orthogonalGroup n ℝ) (hW : W ∈ orthogonalGroup n ℝ) (hV : V.IsUpperTriangular)
    (h : Q₀ * M = W * V) :
    ‖W - Q₀‖ ≤ Fintype.card n * (‖M - 1‖ + ‖W - Q₀‖ ^ 2) := by
  -- `O = Wᴴ * Q₀ = 1 + G` is orthogonal with `O * M = V` upper triangular, and `‖G‖ = ‖W - Q₀‖`
  have hWW : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hW
  have hO : Wᴴ * Q₀ ∈ orthogonalGroup n ℝ := mul_mem (Unitary.star_mem hW) hQ₀
  have hOO : (Wᴴ * Q₀)ᴴ * (Wᴴ * Q₀) = 1 := Unitary.star_mul_self_of_mem hO
  obtain ⟨G, hG⟩ : ∃ G, G = Wᴴ * Q₀ - 1 := ⟨_, rfl⟩
  have hGn : ‖G‖ = ‖W - Q₀‖ := by
    rw [← CStarRing.norm_mem_unitary_mul G hW, hG, Matrix.mul_sub, ← star_eq_conjTranspose,
      Matrix.mul_mul_of_mul_eq (Unitary.mul_star_self_of_mem hW), Matrix.one_mul,
      Matrix.mul_one, norm_sub_rev]
  have hGG (i j : n) : G i j + G j i = -(Gᴴ * G) i j := by
    have hsum : Gᴴ * G = -(Gᴴ + G) := by
      simp only [hG, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hOO,
        Matrix.mul_one, Matrix.one_mul]
      abel
    rw [hsum, Matrix.neg_apply, neg_neg, Matrix.add_apply, conjTranspose_apply, star_trivial,
      add_comm]
  have hsq (i j : n) : |(Gᴴ * G) i j| ≤ ‖G‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq, ← l2_opNorm_conjTranspose_mul_self]
    exact norm_apply_le_l2_opNorm _ i j
  -- below the diagonal `G = -(Wᴴ * Q₀) * (M - 1)`, since `(Wᴴ * Q₀) * M = V` vanishes there
  have hlow {i j : n} (hji : j < i) : |G i j| ≤ ‖M - 1‖ := by
    have h0 : ((Wᴴ * Q₀) * M) i j = 0 := by
      rw [Matrix.mul_assoc, h, Matrix.mul_mul_of_mul_eq hWW, Matrix.one_mul]
      exact hV hji
    have hGij : G i j = -((Wᴴ * Q₀) * (M - 1)) i j := by
      rw [hG, Matrix.sub_apply, Matrix.one_apply_ne hji.ne', sub_zero, Matrix.mul_sub,
        Matrix.mul_one, Matrix.sub_apply, h0, zero_sub, neg_neg]
    rw [hGij, abs_neg, ← Real.norm_eq_abs, ← CStarRing.norm_mem_unitary_mul (M - 1) hO]
    exact norm_apply_le_l2_opNorm _ i j
  have hentry (i j : n) : ‖G i j‖ ≤ ‖M - 1‖ + ‖G‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [show G i j = -(Gᴴ * G) i j - G j i by linarith [hGG i j]]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith [hsq i j, hlow hij]
    · rw [show G i i = -(Gᴴ * G) i i / 2 by linarith [hGG i i], abs_div, abs_neg, abs_two]
      linarith [hsq i i, norm_nonneg (M - 1), sq_nonneg ‖G‖]
    · linarith [hlow hij, sq_nonneg ‖G‖]
  rw [← hGn]
  calc ‖G‖ ≤ √(Fintype.card n * Fintype.card n) * (‖M - 1‖ + ‖G‖ ^ 2) :=
        (l2_opNorm_le_sqrt_card_mul_norm G).trans
          (by gcongr; exact (norm_le_iff (by positivity)).2 hentry)
    _ = Fintype.card n * (‖M - 1‖ + ‖G‖ ^ 2) := by rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]

/-- **Orthogonal QR factors are Lipschitz at the identity up to signs.** There is a constant
`C ≥ 0`, depending only on `n`, such that whenever `Q₀ * M = P * V` with `Q₀` and `P` real
orthogonal and `V` upper triangular, some signs `σ`, `‖σ i‖ = 1`, give
`‖P * diagonal σ - Q₀‖ ≤ C * ‖M - 1‖` in the spectral norm. In particular `P * diagonal σ = Q₀`
when `M = 1`. -/
theorem exists_forall_exists_norm_mul_diagonal_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃Q₀ M P V : Matrix n n ℝ⦄, Q₀ ∈ orthogonalGroup n ℝ →
      P ∈ orthogonalGroup n ℝ → V.IsUpperTriangular → Q₀ * M = P * V →
      ∃ σ : n → ℝ, (∀ i, ‖σ i‖ = 1) ∧ ‖P * diagonal σ - Q₀‖ ≤ C * ‖M - 1‖ := by
  -- Otherwise there are counterexamples `Q₀ k * M k = P k * V k` for the constants `C = k + 1`.
  by_contra! hcon
  choose Q₀ M P V hQ₀ hP hV hMPV hlt using fun k : ℕ ↦ hcon (k + 1) (by positivity)
  -- `W k = (Q₀ k)ᴴ * P k` is an orthogonal QR factor of `M k`, as far from `1` as `P k` from `Q₀ k`
  have hW (k : ℕ) : (Q₀ k)ᴴ * P k ∈ orthogonalGroup n ℝ :=
    mul_mem (Unitary.star_mem (hQ₀ k)) (hP k)
  have hWV (k : ℕ) : (Q₀ k)ᴴ * P k * V k = M k := by
    rw [Matrix.mul_assoc, ← hMPV, ← star_eq_conjTranspose,
      Matrix.mul_mul_of_mul_eq (Unitary.star_mul_self_of_mem (hQ₀ k)), Matrix.one_mul]
  have hnorm (k : ℕ) (σ : n → ℝ) :
      ‖(Q₀ k)ᴴ * P k * diagonal σ - 1‖ = ‖P k * diagonal σ - Q₀ k‖ := by
    rw [← CStarRing.norm_mem_unitary_mul _ (hQ₀ k), Matrix.mul_sub, Matrix.mul_one,
      ← star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_mul_of_mul_eq
        (Unitary.mul_star_self_of_mem (hQ₀ k)), Matrix.one_mul]
  -- `(k + 1) * ‖M k - 1‖ < ‖P k - Q₀ k‖ ≤ 2`, so `M k → 1`
  have hM : Tendsto M atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) (fun k ↦ ?_) (by
        simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2))
    have h1 := hlt k (fun _ ↦ 1) fun _ ↦ norm_one
    rw [diagonal_one, Matrix.mul_one] at h1
    have h2 : ‖P k - Q₀ k‖ ≤ 2 := (norm_sub_le _ _).trans (by
      linarith [CStarRing.norm_le_one_of_mem_unitary (hP k),
        CStarRing.norm_le_one_of_mem_unitary (hQ₀ k)])
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨s, hs, hWs, -⟩ := exists_phase_tendsto_of_tendsto_mul hW hV (one_mem _)
    (blockTriangular_one (b := id)) (by rw [det_one]; exact one_ne_zero)
    (by simpa only [hWV, Matrix.mul_one] using hM)
  -- for large `k` the estimate near the identity contradicts the choice of `M k`
  set N : ℝ := (Fintype.card n : ℝ)
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_iff_norm_sub_tendsto_zero.mp hWs).const_mul
    (2 * N)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * N)) |>.exists
  have hSu : diagonal (s k) ∈ orthogonalGroup n ℝ :=
    diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦
      TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hs k i))
  have hcore := norm_sub_le_card_mul_of_mul_eq_mul (one_mem _) (mul_mem (hW k) hSu)
    (V := (diagonal (s k))ᴴ * V k) (by
      rw [diagonal_conjTranspose]
      exact (blockTriangular_diagonal _).mul (hV k)) (by
      rw [Matrix.one_mul, Matrix.mul_assoc ((Q₀ k)ᴴ * P k), ← Matrix.mul_assoc (diagonal (s k)),
        ← star_eq_conjTranspose (diagonal (s k)), Unitary.mul_star_self_of_mem hSu,
        Matrix.one_mul, hWV])
  have h3 := hlt k (s k) (hs k)
  rw [← hnorm] at h3
  nlinarith [norm_nonneg (M k - 1), norm_nonneg ((Q₀ k)ᴴ * P k * diagonal (s k) - 1),
    mul_le_mul_of_nonneg_left hk1.le (norm_nonneg ((Q₀ k)ᴴ * P k * diagonal (s k) - 1)),
    mul_le_mul_of_nonneg_right hk2.le (norm_nonneg (M k - 1))]

end Rate

end TauCeti
