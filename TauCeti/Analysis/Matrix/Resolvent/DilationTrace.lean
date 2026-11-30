/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Trace.Normalized
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.Algebra.Lie.Orthogonal.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
import TauCeti.Data.Matrix.Block

/-!
# Traces of off-diagonal block resolvents

The two diagonal blocks of the resolvent of an off-diagonal matrix have the same trace when
the two index sets agree. We use the totalized matrix inverse, which is zero at a singular
shift, including at height zero for a singular dilation. On the imaginary axis the trace
of a Hermitian off-diagonal resolvent is purely imaginary. Conjugation by the diagonal sign
matrix relates opposite shifts. The square and operator norm of the dilation of a scalar
matrix give the coefficients and bounds for the scalar-shift resolvent equation.
-/

public section

open scoped ComplexConjugate

namespace Matrix

open scoped Matrix.Norms.L2Operator in
/-- Hermitian dilation embeds a rectangular matrix into the off-diagonal blocks of a square
matrix. It is continuous and real-linear for the Euclidean operator norms. -/
noncomputable def hermitianDilationCLM {n m K : Type*} [Fintype n] [Fintype m] [RCLike K] :
    Matrix n m K →L[ℝ] Matrix (n ⊕ m) (n ⊕ m) K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ fromBlocks 0 A Aᴴ 0
      map_add' := fun A B ↦ by
        simp [fromBlocks_add, conjTranspose_add]
      map_smul' := fun c A ↦ by
        simp [fromBlocks_smul, conjTranspose_smul] }

open scoped Matrix.Norms.L2Operator in
/-- Applying the Hermitian dilation map inserts a matrix and its adjoint into opposite blocks. -/
@[simp]
theorem hermitianDilationCLM_apply {n m K : Type*} [Fintype n] [Fintype m] [RCLike K]
    (A : Matrix n m K) : hermitianDilationCLM A = fromBlocks 0 A Aᴴ 0 := (rfl)

open scoped Matrix.Norms.L2Operator in
/-- The rectangular Hermitian dilation map takes values in Hermitian matrices. -/
@[simp↓]
theorem isHermitian_hermitianDilationCLM {n m K : Type*} [Fintype n] [Fintype m] [RCLike K]
    (A : Matrix n m K) : (hermitianDilationCLM A).IsHermitian := by
  simpa only [hermitianDilationCLM_apply, conjTranspose_conjTranspose] using
    isHermitian_fromBlocks_zero_conjTranspose Aᴴ

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing 𝕜]

open LieAlgebra.Orthogonal in
/-- The resolvents at opposite shifts of an off-diagonal block matrix differ by a sign and
conjugation by the diagonal sign matrix, using the totalized inverse at singular shifts. -/
theorem inv_fromBlocks_zero_add_smul_one (A : Matrix n m 𝕜) (B : Matrix m n 𝕜) (w : 𝕜) :
    (fromBlocks 0 A B 0 + w • 1)⁻¹ =
      -(fromBlocks 1 0 0 (-1) * (fromBlocks 0 A B 0 - w • 1)⁻¹ * fromBlocks 1 0 0 (-1)) := by
  let J := indefiniteDiagonal n m 𝕜
  let H := fromBlocks 0 A B 0
  have hJ : J * J = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  have hJinv : J⁻¹ = J := inv_indefiniteDiagonal
  have hH : J * H * J = -H := by
    simp [J, H, indefiniteDiagonal_eq_fromBlocks, fromBlocks_multiply, fromBlocks_neg]
  have hS : J * (H - w • 1) * J = -(H + w • 1) := by
    calc
      _ = J * H * J - w • (J * J) := by
        simp only [Matrix.mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc]
      _ = _ := by rw [hH, hJ, neg_add_rev, sub_eq_add_neg, add_comm]
  have h := congrArg (fun M : Matrix (n ⊕ m) (n ⊕ m) 𝕜 ↦ M⁻¹) hS
  rw [mul_inv_rev, mul_inv_rev, hJinv, ← Matrix.mul_assoc] at h
  have hneg : (-1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜)⁻¹ = -1 := inv_eq_left_inv (by simp)
  rw [← neg_one_mul (H + w • 1), mul_inv_rev, hneg, Matrix.mul_neg, Matrix.mul_one] at h
  simpa [J, indefiniteDiagonal_eq_fromBlocks] using congrArg Neg.neg h.symm

/-- The diagonal blocks of the resolvent of an off-diagonal matrix with square blocks
have equal traces. This includes singular shifts, where the nonsingular inverse is zero. -/
theorem trace_toBlocks₁₁_inv_fromBlocks_zero_sub_smul_one_eq
    (A B : Matrix n n 𝕜) (w : 𝕜) :
    let R := (fromBlocks 0 A B 0 - w • 1)⁻¹
    R.toBlocks₁₁.trace = R.toBlocks₂₂.trace := by
  let H : Matrix (n ⊕ n) (n ⊕ n) (Polynomial 𝕜) :=
    fromBlocks 0 (A.map Polynomial.C) (B.map Polynomial.C) 0
  let S := H - (Polynomial.X : Polynomial 𝕜) • 1
  let C := S.adjugate
  -- The adjugate identities give equality after multiplying the traces by the indeterminate.
  have hl :
      ((A.map Polynomial.C) * C.toBlocks₂₁).trace - Polynomial.X * C.toBlocks₁₁.trace =
        S.det * (Fintype.card n : Polynomial 𝕜) := by
    simpa [S, H, sub_mul, toBlocks₁₁_mul, trace_sub, smul_eq_mul] using
      congrArg (fun M ↦ M.toBlocks₁₁.trace) (mul_adjugate S)
  have hr :
      (C.toBlocks₂₁ * (A.map Polynomial.C)).trace - Polynomial.X * C.toBlocks₂₂.trace =
        S.det * (Fintype.card n : Polynomial 𝕜) := by
    simpa [S, H, Matrix.mul_sub, toBlocks₂₂_mul, trace_sub, smul_eq_mul] using
      congrArg (fun M ↦ M.toBlocks₂₂.trace) (adjugate_mul S)
  rw [trace_mul_comm C.toBlocks₂₁ (A.map Polynomial.C)] at hr
  have hC : C.toBlocks₁₁.trace = C.toBlocks₂₂.trace :=
    Polynomial.isRegular_X.left (sub_right_inj.mp (hl.trans hr.symm))
  let e := Polynomial.evalRingHom w
  have hS : e.mapMatrix S = fromBlocks 0 A B 0 - w • 1 := by
    simp only [RingHom.mapMatrix_apply, S]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp [H, fromBlocks_map, e, Function.comp_def]
  have h := congrArg e hC
  simp only [AddMonoidHom.map_trace, ← toBlocks₁₁_map, ← toBlocks₂₂_map] at h
  simp only [C, ← RingHom.mapMatrix_apply, e.map_adjugate, hS] at h
  dsimp only
  rw [inv_def, toBlocks₁₁_smul, toBlocks₂₂_smul, trace_smul, trace_smul, h]

/-- The trace of an off-diagonal block resolvent with square blocks is twice the trace of its
upper-left block, including singular shifts under the totalized inverse. -/
theorem trace_inv_fromBlocks_zero_sub_smul_one_eq_two_mul (A B : Matrix n n 𝕜) (w : 𝕜) :
    let R := (fromBlocks 0 A B 0 - w • 1)⁻¹
    R.trace = 2 * R.toBlocks₁₁.trace := by
  intro R
  calc
    R.trace = R.toBlocks₁₁.trace + R.toBlocks₂₂.trace := by
      conv_lhs => rw [← fromBlocks_toBlocks R, trace_fromBlocks]
    _ = _ := by rw [← trace_toBlocks₁₁_inv_fromBlocks_zero_sub_smul_one_eq A B w, two_mul]

open Complex LieAlgebra.Orthogonal in
/-- At a purely imaginary shift the trace of the Hermitian dilation resolvent is purely
imaginary, with the totalized inverse at singular shifts. -/
@[simp]
theorem re_trace_inv_fromBlocks_zero_conjTranspose_sub_smul_one
    (A : Matrix n m ℂ) (η : ℝ) :
    ((fromBlocks 0 A Aᴴ 0 - ((η : ℂ) * I) • 1)⁻¹.trace).re = 0 := by
  let H := fromBlocks 0 A Aᴴ 0
  let w := (η : ℂ) * I
  let R := (H - w • 1)⁻¹
  let J := indefiniteDiagonal n m ℂ
  have hH : Hᴴ = H := by
    simpa only [H, hermitianDilationCLM_apply] using (isHermitian_hermitianDilationCLM A).eq
  have hw : conj w = -w := by simp [w]
  have hJ : J * J = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  have hR : Rᴴ = -(J * R * J) := by
    simp only [R, conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_smul, hH,
      conjTranspose_one, ← starRingEnd_apply, hw, neg_smul, sub_neg_eq_add]
    simpa only [J, indefiniteDiagonal_eq_fromBlocks] using inv_fromBlocks_zero_add_smul_one A Aᴴ w
  have h := congrArg (fun M : Matrix (n ⊕ m) (n ⊕ m) ℂ ↦ M.trace.re) hR
  rw [trace_conjTranspose, trace_neg, trace_mul_cycle, hJ, Matrix.one_mul] at h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
  exact eq_zero_of_neg_eq h.symm

open Complex in
/-- The normalized trace of a Hermitian dilation resolvent is purely imaginary at an
imaginary shift, including singular shifts where the totalized inverse is zero. -/
@[simp↓]
theorem re_normalizedTraceCLM_inv_fromBlocks_zero_conjTranspose_sub_smul_one
    (A : Matrix n m ℂ) (η : ℝ) :
    (normalizedTraceCLM (fromBlocks 0 A Aᴴ 0 - ((η : ℂ) * I) • 1)⁻¹).re = 0 := by
  simp [normalizedTraceCLM_apply, Complex.mul_re]

section Scalar

variable {K : Type*} [RCLike K]

/-- The square of the Hermitian dilation of a scalar matrix is the scalar matrix with scalar
`‖z‖ ^ 2`. -/
theorem fromBlocks_zero_smul_one_conjTranspose_mul_self (n : Type*) [Fintype n] [DecidableEq n]
    (z : K) :
    let D : Matrix n n K := z • 1
    let H := fromBlocks 0 D Dᴴ 0
    H * H = ((‖z‖ ^ 2 : ℝ) : K) • 1 := by
  intro D H
  have hD : Dᴴ = star z • 1 := by simp [D, conjTranspose_smul]
  dsimp only [H]
  rw [fromBlocks_multiply, hD]
  simp only [D, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, smul_mul_smul_comm,
    Matrix.mul_one, RCLike.star_def, RCLike.mul_conj, RCLike.conj_mul, ← RCLike.ofReal_pow]
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero]

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of the Hermitian dilation of `z • 1` is at most `‖z‖`,
including when the index type is empty. -/
theorem l2_opNorm_fromBlocks_zero_smul_one_conjTranspose_le
    (n : Type*) [Fintype n] [DecidableEq n] (z : K) :
    let D : Matrix n n K := z • 1
    ‖fromBlocks 0 D Dᴴ 0‖ ≤ ‖z‖ := by
  intro D
  let H := fromBlocks 0 D Dᴴ 0
  have hH : H.IsHermitian := by
    simpa only [H, hermitianDilationCLM_apply] using isHermitian_hermitianDilationCLM D
  have h := hH.isSelfAdjoint.norm_mul_self
  rw [fromBlocks_zero_smul_one_conjTranspose_mul_self n z, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _)] at h
  have hsq : ‖H‖ ^ 2 ≤ ‖z‖ ^ 2 := h.symm.le.trans <|
    mul_le_of_le_one_right (sq_nonneg _) l2_opNorm_one_le
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a resolvent of an off-diagonal matrix with square blocks, the normalized trace
of the full matrix equals the normalized trace of its upper-left block. -/
theorem normalizedTraceCLM_inv_fromBlocks_zero_sub_smul_one_eq (A B : Matrix n n K) (w : K) :
    let R := (fromBlocks 0 A B 0 - w • 1)⁻¹
    normalizedTraceCLM R = normalizedTraceCLM R.toBlocks₁₁ := by
  intro R
  have htrace : R.trace = 2 * R.toBlocks₁₁.trace :=
    trace_inv_fromBlocks_zero_sub_smul_one_eq_two_mul A B w
  rw [normalizedTraceCLM_apply, normalizedTraceCLM_apply, htrace, Fintype.card_sum,
    Nat.cast_add, ← two_mul]
  by_cases hn : (Fintype.card n : K) = 0
  · simp [hn]
  · field_simp

/-- In positive dimension, the matrix equation `(H - c • 1) * M = 1 + E` for the dilation
`H` of a scalar matrix yields a scalar equation for the normalized trace of `M` with
error `normalizedTraceCLM ((H + c • 1) * E)`. -/
theorem normalizedTraceCLM_fromBlocks_zero_smul_one_polynomial [Nonempty n] (z c : K)
    (M E : Matrix (n ⊕ n) (n ⊕ n) K)
    (h : let D : Matrix n n K := z • 1
         (fromBlocks 0 D Dᴴ 0 - c • 1) * M = 1 + E) :
    let D : Matrix n n K := z • 1
    let H := fromBlocks 0 D Dᴴ 0
    (((‖z‖ ^ 2 : ℝ) : K) - c ^ 2) * normalizedTraceCLM M - c =
      normalizedTraceCLM ((H + c • 1) * E) := by
  intro D H
  have hsq : H * H = ((‖z‖ ^ 2 : ℝ) : K) • 1 :=
    fromBlocks_zero_smul_one_conjTranspose_mul_self n z
  have hprod : (H + c • 1) * (H - c • 1) = (((‖z‖ ^ 2 : ℝ) : K) - c ^ 2) • 1 := by
    have hcomm : (c • 1) * H = H * (c • 1) := by
      simp only [smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    calc
      _ = H * H - (c • 1) * (c • 1) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, hcomm]
        abel
      _ = _ := by rw [hsq, smul_mul_assoc, Matrix.one_mul, smul_smul, ← sq, sub_smul]
  have hmat : (H + c • 1) * ((H - c • 1) * M) = (H + c • 1) * (1 + E) :=
    congrArg (fun X ↦ (H + c • 1) * X) h
  rw [← Matrix.mul_assoc, hprod, smul_mul_assoc, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    at hmat
  have htrace : normalizedTraceCLM H = 0 := by
    simp [normalizedTraceCLM_apply, H, trace_fromBlocks]
  have htr := congrArg normalizedTraceCLM hmat
  simp only [map_add, map_smul, htrace, normalizedTraceCLM_one, zero_add, smul_eq_mul,
    mul_one] at htr
  rw [htr]
  abel

end Scalar

end Matrix
