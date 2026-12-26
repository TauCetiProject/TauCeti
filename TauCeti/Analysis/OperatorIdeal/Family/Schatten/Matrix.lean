/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.RankOneSum

/-!
# Schatten gauges of matrices

A square matrix `A` acts on `ℓ²_n` as the operator `Matrix.toEuclideanCLM A`. By the ideal
property of the extended Schatten gauge, `‖B A C‖_p ≤ ‖A‖_p` when `B` and `C` are contractions
for the `ℓ²` operator norm (`TauCeti.schattenGauge_toEuclideanCLM_mul_mul_le`). Consequently the
Schatten gauge of a matrix is invariant under multiplication by unimodular diagonal matrices on
both sides (`TauCeti.schattenGauge_toEuclideanCLM_diagonal_mul_mul_diagonal`) and under
permutations of the rows and of the columns
(`TauCeti.schattenGauge_toEuclideanCLM_submatrix_equiv`).

Three families of matrices have explicit gauges, for every `p` including the compact endpoint
`p = ∞`, where `1 / p` is read as zero:

* the matrix `uᵢ vⱼ` has gauge `‖u‖₂ ‖v‖₂` (`TauCeti.schattenGauge_toEuclideanCLM_vecMulVec`);
* a unitary matrix of order `N` has gauge `N ^ (1 / p)`
  (`TauCeti.schattenGauge_toEuclideanCLM_of_mem_unitary`);
* a Hadamard matrix of order `N` has gauge `N ^ (1 / 2 + 1 / p)`
  (`Matrix.IsHadamard.schattenGauge_toEuclideanCLM`), being `√N` times a unitary matrix.

`Matrix.toSchattenClass p` is the linear map sending a matrix to its operator on `ℓ²_n`, as an
element of the Schatten class `S_p`.
-/

public section

open Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Multiplication by `ℓ²` contractions on both sides does not increase the Schatten gauge of a
matrix acting on `ℓ²_n`. -/
theorem schattenGauge_toEuclideanCLM_mul_mul_le {B C : Matrix n n 𝕜} (hB : ‖B‖ ≤ 1)
    (hC : ‖C‖ ≤ 1) (A : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (B * A * C)) ≤
      schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) := by
  rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]
  exact schattenGauge_comp_comp_le_of_norm_le_one p
    (by rwa [l2_opNorm_toEuclideanCLM]) (by rwa [l2_opNorm_toEuclideanCLM]) _

/-- The Schatten gauge of a matrix acting on `ℓ²_n` is invariant under multiplication by
unimodular diagonal matrices on both sides. -/
theorem schattenGauge_toEuclideanCLM_diagonal_mul_mul_diagonal {u v : n → 𝕜}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (A : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (diagonal u * A * diagonal v)) =
      schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) :=
  apply_diagonal_mul_mul_diagonal_eq_of_mul_mul_le
    (f := fun A ↦ schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A))
    (fun _ _ _ hB hC ↦ schattenGauge_toEuclideanCLM_mul_mul_le p hB hC _) hu hv A

/-- The Schatten gauge of a matrix acting on `ℓ²_n` is invariant under permutations of the rows
and of the columns. -/
@[simp]
theorem schattenGauge_toEuclideanCLM_submatrix_equiv (e₁ e₂ : n ≃ n) (A : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (A.submatrix e₁ e₂)) =
      schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) :=
  apply_submatrix_equiv_eq_of_mul_mul_le
    (f := fun A ↦ schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A))
    (fun _ _ _ hB hC ↦ schattenGauge_toEuclideanCLM_mul_mul_le p hB hC _) e₁ e₂ A

/-- The matrix `uᵢ vⱼ` acts on `ℓ²_n` with every Schatten gauge equal to `‖u‖₂ ‖v‖₂`. -/
theorem schattenGauge_toEuclideanCLM_vecMulVec (u v : n → 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (vecMulVec u v)) =
      ‖WithLp.toLp 2 u‖ₑ * ‖WithLp.toLp 2 v‖ₑ := by
  have h : toEuclideanCLM (𝕜 := 𝕜) (vecMulVec u v) =
      InnerProductSpace.rankOne 𝕜 (WithLp.toLp 2 u) (WithLp.toLp 2 (star v)) := by
    ext x i
    simp [Matrix.vecMulVec_mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  rw [h, schattenGauge_rankOne]
  congr 1
  rw [← ofReal_norm, ← ofReal_norm]
  simp [EuclideanSpace.norm_eq]

/-- A unitary matrix of order `N` acts on `ℓ²_n` with Schatten gauge `N ^ (1 / p)`, which is one
for `p = ∞`. -/
theorem schattenGauge_toEuclideanCLM_of_mem_unitary [Nonempty n] {U : Matrix n n 𝕜}
    (hU : U ∈ unitary (Matrix n n 𝕜)) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) U) = (Fintype.card n : ℝ≥0∞) ^ (1 / p.toReal) := by
  have h1 : schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (1 : Matrix n n 𝕜)) =
      (Fintype.card n : ℝ≥0∞) ^ (1 / p.toReal) := by
    rw [map_one, ContinuousLinearMap.one_def, schattenGauge_id_of_finiteDimensional]
    split_ifs with hp h
    · simp [hp]
    · simp [Fintype.card_pos] at h
    · simp
  rw [← h1]
  refine le_antisymm ?_ ?_
  · simpa using schattenGauge_toEuclideanCLM_mul_mul_le p
      (CStarRing.norm_le_one_of_mem_unitary hU)
      (CStarRing.norm_le_one_of_mem_unitary (one_mem _)) (1 : Matrix n n 𝕜)
  · simpa [Unitary.star_mul_self_of_mem hU] using schattenGauge_toEuclideanCLM_mul_mul_le p
      (CStarRing.norm_le_one_of_mem_unitary (Unitary.star_mem hU))
      (CStarRing.norm_le_one_of_mem_unitary (one_mem _)) U

/-- A Hadamard matrix of order `N` acts on `ℓ²_n` with Schatten gauge `N ^ (1 / 2 + 1 / p)`, which
is `√N` for `p = ∞`: it is `√N` times a unitary matrix. -/
theorem _root_.Matrix.IsHadamard.schattenGauge_toEuclideanCLM {A : Matrix n n 𝕜}
    (hA : A.IsHadamard) : schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) =
      (Fintype.card n : ℝ≥0∞) ^ (1 / 2 + 1 / p.toReal) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h0 : 0 < 1 / 2 + 1 / p.toReal := by positivity
    simp [Subsingleton.elim A 0, schattenGauge_eq_zero_iff, h0, -one_div]
  let c : ℝ := √(Fintype.card n)
  have hc : (c : 𝕜) ≠ 0 := by simp [c]
  have hcc : (c : 𝕜) * c = Fintype.card n := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card n))
  have hinv : star (c : 𝕜)⁻¹ * (c : 𝕜)⁻¹ * Fintype.card n = 1 := by
    rw [← hcc, star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
    field_simp
  have hU : (c : 𝕜)⁻¹ • A ∈ unitary (Matrix n n 𝕜) := by
    rw [Unitary.mem_iff, star_smul, smul_mul_smul_comm, smul_mul_smul_comm, star_eq_conjTranspose,
      hA.conjTranspose_mul, hA.mul_conjTranspose, smul_smul, smul_smul, mul_comm (c : 𝕜)⁻¹, hinv,
      one_smul]
    exact ⟨rfl, rfl⟩
  have h : A = (c : 𝕜) • ((c : 𝕜)⁻¹ • A) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hce : ‖(c : 𝕜)‖ₑ = (Fintype.card n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
      ENNReal.ofReal_natCast]
  rw [h, map_smul, schattenGauge_smul, schattenGauge_toEuclideanCLM_of_mem_unitary p hU, hce,
    ← ENNReal.rpow_add _ _ (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _)]

/-- The operator `Matrix.toEuclideanCLM A` on `ℓ²_n` as an element of the Schatten class `S_p`,
linearly in the matrix `A`. -/
noncomputable def _root_.Matrix.toSchattenClass :
    Matrix n n 𝕜 →ₗ[𝕜] SchattenClass 𝕜 p (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n) :=
  (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv.toLinearMap.liftOperatorGaugeCarrier
    fun _ ↦ mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional p _

/-- The operator underlying `A.toSchattenClass p` is the action of `A` on `ℓ²_n`. -/
@[simp]
theorem _root_.Matrix.toContinuousLinearMap_toSchattenClass (A : Matrix n n 𝕜) :
    (A.toSchattenClass p).toContinuousLinearMap = toEuclideanCLM (𝕜 := 𝕜) A :=
  LinearMap.toContinuousLinearMap_liftOperatorGaugeCarrier _ _ A

/-- The norm of `A.toSchattenClass p` is the Schatten gauge of the action of `A` on `ℓ²_n`. -/
theorem _root_.Matrix.enorm_toSchattenClass (A : Matrix n n 𝕜) :
    ‖A.toSchattenClass p‖ₑ = schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) := by
  rw [SchattenClass.enorm_eq_schattenGauge, toContinuousLinearMap_toSchattenClass]

/-- The norm of a matrix in the Schatten class `S_p` is invariant under multiplication by
unimodular diagonal matrices on both sides. -/
theorem _root_.Matrix.norm_toSchattenClass_diagonal_mul_mul_diagonal {u v : n → 𝕜}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (A : Matrix n n 𝕜) :
    ‖(diagonal u * A * diagonal v).toSchattenClass p‖ = ‖A.toSchattenClass p‖ :=
  eNorm_eq_iff_norm_eq.mp <| by
    simp only [enorm_toSchattenClass,
      schattenGauge_toEuclideanCLM_diagonal_mul_mul_diagonal p hu hv]

end TauCeti
