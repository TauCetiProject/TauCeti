/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.NegativeSlope
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.Data.Int.Bounds
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.LinearMap.Coprod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.LinearAlgebra.Matrix.RaisesDegree
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Birkhoff–Guenther normal form for integral-slope q-difference systems

Let `𝕜` be a nontrivially normed field, `q : 𝕜ˣ`, and `μ : ι → ℤ` an integral slope labelling
on a finite index type `ι`. A block upper triangular system `A` over `meromorphicGerms 𝕜 0` with
diagonal blocks `scaleRowsBySlope μ C` (`z^(-μ i) C i j`) is in *Birkhoff–Guenther normal form*
(`IsBirkhoffGuenther μ C A`) when each strictly upper block `(i, j)` (`μ i < μ j`) has Laurent
coefficients supported in the interval `-μ j ≤ ℓ < -μ i`.

When `𝕜` is complete and `‖(q : 𝕜)‖ < 1`, every block upper triangular system with diagonal blocks
`scaleRowsBySlope μ C.val` (`C ∈ leviSubgroup μ 𝕜`) admits a unique block upper unitriangular
meromorphic gauge to a unique Birkhoff–Guenther normal form (`existsUnique_birkhoffGuenther`).
The Birkhoff–Guenther matrices with fixed graded part `C` are in canonical bijection (via
`birkhoffGuentherEquiv`) with `BirkhoffGuentherParam μ 𝕜`, a `𝕜`-vector space of dimension
`∑_{m < n} r_m r_n (n - m)`, where `r_m` is the number of indices `i : ι` with `μ i = m`.

`scaleRowsBySlopeEval` gives the pointwise graded model. The normal form
`birkhoffGuentherEval` is holomorphic off zero and meromorphic at zero, where its germ
is `meromorphicGerms.birkhoffGuentherMatrix`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §3.1, §3.3 (Propositions 3.3.1, 3.3.4, Theorem 3.3.5), and
  Appendix A.7.
-/

public noncomputable section

open Function Matrix TauCeti.BlockTriangularGroup
open scoped Kronecker

namespace TauCeti.meromorphicGerms

section Model

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The matrix `z^(-μ i) C i j` over `meromorphicGerms 𝕜 0` obtained by scaling the `i`-th row of
`C` by `z^(-μ i)`. When `C ∈ leviSubgroup μ 𝕜`, this is the block-diagonal analytic graded model. -/
def scaleRowsBySlope (μ : ι → ℤ) (C : Matrix ι ι 𝕜) : Matrix ι ι K :=
  Matrix.of fun i j ↦ C i j • coordinate (0 : 𝕜) ^ (-μ i)

/-- Entrywise formula for scaling rows by powers of the coordinate. -/
@[simp]
theorem scaleRowsBySlope_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (i j : ι) :
    scaleRowsBySlope μ C i j = C i j • coordinate (0 : 𝕜) ^ (-μ i) := (rfl)

/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlope μ C`. -/
theorem blockTriangular_scaleRowsBySlope (μ : ι → ℤ) {C : Matrix ι ι 𝕜}
    (hC : C.BlockTriangular μ) : (scaleRowsBySlope μ C).BlockTriangular μ := fun i j hij ↦ by
  simp [hC hij]

/-- Laurent expansion of each entry of a matrix scaled by slope. -/
@[simp↓]
theorem laurentSeries_scaleRowsBySlope_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (i j : ι) :
    laurentSeries 0 (scaleRowsBySlope μ C i j) = HahnSeries.single (-μ i) (C i j) := by
  simp [Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single]

/-- A matrix `A` over `meromorphicGerms 𝕜 0` is in *Birkhoff–Guenther normal form* with graded
part `(μ, C)` if it is block upper triangular for `μ`, agrees with `scaleRowsBySlope μ C` on the
diagonal blocks, and has each strictly upper block `(i, j)` supported in Laurent degrees
`-μ j ≤ ℓ < -μ i`. -/
def IsBirkhoffGuenther (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (A : Matrix ι ι K) : Prop :=
  A.BlockTriangular μ ∧ (∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) ∧
    ∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
      (laurentSeries 0 (A i j)).coeff ℓ = 0

/-- Characterization of Birkhoff–Guenther normal form. -/
theorem isBirkhoffGuenther_iff (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (A : Matrix ι ι K) :
    IsBirkhoffGuenther μ C A ↔
      A.BlockTriangular μ ∧ (∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) ∧
        ∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
          (laurentSeries 0 (A i j)).coeff ℓ = 0 := Iff.rfl

theorem IsBirkhoffGuenther.blockTriangular {μ : ι → ℤ} {C : Matrix ι ι 𝕜} {A : Matrix ι ι K}
    (h : IsBirkhoffGuenther μ C A) : A.BlockTriangular μ := h.1

theorem IsBirkhoffGuenther.apply_of_eq {μ : ι → ℤ} {C : Matrix ι ι 𝕜} {A : Matrix ι ι K}
    (h : IsBirkhoffGuenther μ C A) {i j : ι} (hij : μ i = μ j) :
    A i j = scaleRowsBySlope μ C i j := h.2.1 i j hij

theorem IsBirkhoffGuenther.coeff_laurentSeries_eq_zero {μ : ι → ℤ} {C : Matrix ι ι 𝕜}
    {A : Matrix ι ι K} (h : IsBirkhoffGuenther μ C A) {i j : ι} (hij : μ i < μ j)
    {ℓ : ℤ} (hℓ : ¬(-μ j ≤ ℓ ∧ ℓ < -μ i)) : (laurentSeries 0 (A i j)).coeff ℓ = 0 :=
  h.2.2 i j hij ℓ hℓ

/-- The graded model itself is in Birkhoff–Guenther normal form whenever `C` is block upper
triangular and vanishes strictly above the diagonal blocks. -/
theorem isBirkhoffGuenther_scaleRowsBySlope (μ : ι → ℤ) {C : Matrix ι ι 𝕜}
    (hC_tri : C.BlockTriangular μ) (hC_upper : ∀ i j, μ i < μ j → C i j = 0) :
    IsBirkhoffGuenther μ C (scaleRowsBySlope μ C) :=
  ⟨blockTriangular_scaleRowsBySlope μ hC_tri, fun _ _ _ ↦ rfl, fun i j hij ℓ _ ↦ by
    simp [hC_upper i j hij]⟩

/-- Row scaling by coordinate powers preserves invertibility of a constant invertible matrix. -/
theorem isUnit_scaleRowsBySlope [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) (C : GL ι 𝕜) :
    IsUnit (scaleRowsBySlope μ C.val) := by
  have heq : scaleRowsBySlope μ C.val =
      diagonal (fun i ↦ coordinate (0 : 𝕜) ^ (-μ i)) * C.val.map (algebraMap 𝕜 K) := by
    ext i j
    rw [scaleRowsBySlope_apply, Matrix.diagonal_mul, Matrix.map_apply, Algebra.smul_def, mul_comm]
  let z : ι → Kˣ := fun i ↦ Units.mk0 _ (zpow_ne_zero (-μ i) (coordinate_ne_zero (0 : 𝕜)))
  have hz : (Matrix.GeneralLinearGroup.diagonal z).val =
      diagonal (fun i ↦ coordinate (0 : 𝕜) ^ (-μ i)) :=
    Matrix.GeneralLinearGroup.coe_diagonal_apply z
  rw [heq, ← hz, ← Matrix.GeneralLinearGroup.val_map_apply]
  exact (Matrix.GeneralLinearGroup.diagonal z).isUnit.mul (C.map (algebraMap 𝕜 K)).isUnit

/-- A block triangular matrix with the scaled diagonal blocks has the determinant of the
row-scaled model. -/
theorem det_eq_det_scaleRowsBySlope [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
    {C : Matrix ι ι 𝕜} {A : Matrix ι ι K} (hC : C.BlockTriangular μ)
    (hA : A.BlockTriangular μ) (hdiag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    A.det = (scaleRowsBySlope μ C).det := by
  rw [hA.det, (blockTriangular_scaleRowsBySlope μ hC).det]
  refine Finset.prod_congr rfl fun m _ ↦ congrArg Matrix.det ?_
  exact Matrix.ext fun i j ↦ hdiag i j (i.property.trans j.property.symm)

/-- A normal form with invertible block upper triangular constant data is invertible. -/
theorem IsBirkhoffGuenther.isUnit [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
    {C : GL ι 𝕜} {A : Matrix ι ι K} (hA : IsBirkhoffGuenther μ C.val A)
    (hC : C.val.BlockTriangular μ) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eq_det_scaleRowsBySlope hC hA.blockTriangular
    (fun _ _ h ↦ hA.apply_of_eq h), ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_scaleRowsBySlope μ C

private theorem toSquareBlock_eq_smul_of_apply_eq {μ : ι → ℤ} {C : Matrix ι ι 𝕜}
    {A : Matrix ι ι K} (m : ℤ)
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    A.toSquareBlock μ m =
      coordinate (0 : 𝕜) ^ (-m) • (C.toSquareBlock μ m).map (algebraMap 𝕜 K) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.toSquareBlock_def, Matrix.toBlock_apply,
    hA _ _ (i.property.trans j.property.symm), scaleRowsBySlope_apply, i.property,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Algebra.smul_def (R := 𝕜), mul_comm]

/-- Conjugation by a Levi element `D ∈ leviSubgroup μ 𝕜` preserves Birkhoff–Guenther normal
forms. -/
theorem IsBirkhoffGuenther.conj_levi [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
    {C : Matrix ι ι 𝕜} {A : Matrix ι ι K} (hA : IsBirkhoffGuenther μ C A)
    {D : GL ι 𝕜} (hD : D ∈ leviSubgroup μ 𝕜) :
    IsBirkhoffGuenther μ (D.val * C * D⁻¹.val)
      (D.val.map (algebraMap 𝕜 K) * A * D⁻¹.val.map (algebraMap 𝕜 K)) := by
  have hD_bt : (D.val.map (algebraMap 𝕜 K)).BlockTriangular μ :=
    (mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hD)).map _
  have hDi_bt : (D⁻¹.val.map (algebraMap 𝕜 K)).BlockTriangular μ :=
    (mem_blockTriangularGroup_iff.mp
      (leviSubgroup_le_blockTriangularGroup ((leviSubgroup μ 𝕜).inv_mem hD))).map _
  have hD_off : ∀ i j, μ i ≠ μ j → D.val i j = 0 := (mem_leviSubgroup μ).mp hD
  have hDi_off : ∀ i j, μ i ≠ μ j → D⁻¹.val i j = 0 :=
    (mem_leviSubgroup μ).mp ((leviSubgroup μ 𝕜).inv_mem hD)
  refine ⟨(hD_bt.mul hA.1).mul hDi_bt, fun i j hij ↦ ?_, fun i j hij ℓ hℓ ↦ ?_⟩
  · have hscaled := toSquareBlock_eq_smul_of_apply_eq (μ i) (fun _ _ h ↦ hA.apply_of_eq h)
    have hconst := toSquareBlock_mul_mul_of_blockDiagonal (μ i) D.val C D⁻¹.val hD_off hDi_off
    have hblock :
        (D.val.map (algebraMap 𝕜 K) * A * D⁻¹.val.map (algebraMap 𝕜 K)).toSquareBlock μ (μ i) =
          coordinate (0 : 𝕜) ^ (-μ i) •
            ((D.val * C * D⁻¹.val).toSquareBlock μ (μ i)).map (algebraMap 𝕜 K) := by
      simp only [(hD_bt.mul hA.1).toSquareBlock_mul hDi_bt, hD_bt.toSquareBlock_mul hA.1,
        hscaled, hconst, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_toSquareBlock,
        Matrix.map_mul]
    simpa only [Matrix.toSquareBlock_def, Matrix.toBlock_apply, Matrix.smul_apply, Matrix.map_apply,
      scaleRowsBySlope_apply, smul_eq_mul, Algebra.smul_def (R := 𝕜), mul_comm] using
      congrFun (congrFun hblock ⟨i, rfl⟩) ⟨j, hij.symm⟩
  · simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hlj : μ l = μ j
    · by_cases hik : μ i = μ k
      · have hkl : μ k < μ l := by omega
        have hcoeff := hA.coeff_laurentSeries_eq_zero hkl (ℓ := ℓ)
          (by rw [← hik, hlj]; exact hℓ)
        have hscalar : algebraMap 𝕜 K (D.val i k) * A k l *
            algebraMap 𝕜 K (D⁻¹.val l j) = D.val i k • (D⁻¹.val l j • A k l) := by
          simp only [Algebra.smul_def]
          ring
        rw [hscalar, coeff_laurentSeries_smul, coeff_laurentSeries_smul, hcoeff, mul_zero, mul_zero]
      · simp [hD_off i k hik]
    · simp [hDi_off l j hlj]

end Model

section BlockSplitting

variable {𝕜 α β : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The linear block difference operator `X ↦ X(qz) (z^(-n) B) - (z^(-m) A) X(z)` on
`α × β` matrices over `meromorphicGerms 𝕜 0`. -/
def blockDiffOp [Fintype α] [Fintype β] (q : 𝕜ˣ) (m n : ℤ)
    (A : Matrix α α 𝕜) (B : Matrix β β 𝕜) : Matrix α β K →ₗ[𝕜] Matrix α β K :=
  (mulRightLinearMap α 𝕜 (coordinate (0 : 𝕜) ^ (-n) • B.map (algebraMap 𝕜 K))).comp
    (rescale q).toLinearMap.mapMatrix -
    mulLeftLinearMap β 𝕜 (coordinate (0 : 𝕜) ^ (-m) • A.map (algebraMap 𝕜 K))

/-- Evaluation of the block difference operator. -/
@[simp]
theorem blockDiffOp_apply [Fintype α] [Fintype β] (q : 𝕜ˣ) (m n : ℤ)
    (A : Matrix α α 𝕜) (B : Matrix β β 𝕜) (X : Matrix α β K) :
    blockDiffOp q m n A B X =
      X.map (rescale q) * (coordinate (0 : 𝕜) ^ (-n) • B.map (algebraMap 𝕜 K)) -
        (coordinate (0 : 𝕜) ^ (-m) • A.map (algebraMap 𝕜 K)) * X := (rfl)

/-- Multiplying the block difference equation by `z^n` removes its negative shift on
the rescaled term and leaves the slope gap as the exponent on the second term. -/
theorem zpow_smul_blockDiffOp [Fintype α] [Fintype β] (q : 𝕜ˣ) (m n : ℤ)
    (A : Matrix α α 𝕜) (B : Matrix β β 𝕜) (X : Matrix α β K) :
    coordinate (0 : 𝕜) ^ n • blockDiffOp q m n A B X =
      X.map (rescale q) * B.map (algebraMap 𝕜 K) -
        coordinate (0 : 𝕜) ^ (n - m) • (A.map (algebraMap 𝕜 K) * X) := by
  simp only [blockDiffOp_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
    ← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), add_neg_cancel, zpow_zero, one_smul,
    sub_eq_add_neg n m]

variable [Fintype β] [DecidableEq β]

private def bgNormalizeTarget (n : ℤ) (B : GL β 𝕜) : Matrix α β K ≃ₗ[𝕜] (β × α → K) :=
  ((LinearEquiv.smulOfNeZero K (Matrix α β K) (coordinate (0 : 𝕜) ^ n)
    (zpow_ne_zero _ (coordinate_ne_zero (0 : 𝕜)))).restrictScalars 𝕜).trans <|
    ((B⁻¹.map (algebraMap 𝕜 K)).mulRightMatrixLinearEquiv α 𝕜).trans (Matrix.vecLinearEquiv 𝕜)

private theorem bgNormalizeTarget_apply (n : ℤ) (B : GL β 𝕜) (Y : Matrix α β K) :
    bgNormalizeTarget n B Y =
      (coordinate (0 : 𝕜) ^ n • Y * B⁻¹.val.map (algebraMap 𝕜 K)).vec := by
  simp only [bgNormalizeTarget, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, Matrix.GeneralLinearGroup.mulRightMatrixLinearEquiv_apply,
    Matrix.GeneralLinearGroup.val_map_apply, Matrix.vecLinearEquiv_apply]

private def bgNormalizeDomain (d : ℕ) (B : GL β 𝕜) :
    (Fin d → Matrix α β 𝕜) ≃ₗ[𝕜] (Fin d → β × α → 𝕜) :=
  LinearEquiv.piCongrRight fun _ ↦
    (B⁻¹.mulRightMatrixLinearEquiv α 𝕜).trans
      ((LinearEquiv.neg 𝕜).trans (Matrix.vecLinearEquiv 𝕜))

private theorem bgNormalizeDomain_apply (d : ℕ) (B : GL β 𝕜)
    (u : Fin d → Matrix α β 𝕜) (r : Fin d) :
    bgNormalizeDomain d B u r = (-(u r * B⁻¹.val)).vec := by
  simp [bgNormalizeDomain]

variable [Fintype α] [DecidableEq α]

private theorem bgNormalizeTarget_blockDiffOp (q : 𝕜ˣ) {m n : ℤ} (hmn : m < n)
    (A : GL α 𝕜) (B : GL β 𝕜) (X : Matrix α β K) :
    bgNormalizeTarget n B (blockDiffOp q m n A.val B.val X) =
      rescaleSubMonomial q (n - m).toNat
        (Matrix.GeneralLinearGroup.kroneckerHom
          ((Matrix.GeneralLinearGroup.transposeMulEquiv β B⁻¹).unop, A)).val X.vec := by
  have hgap : ((n - m).toNat : ℤ) = n - m := by omega
  have hshift : coordinate (0 : 𝕜) ^ (n - m) = coordinate (0 : 𝕜) ^ (n - m).toNat := by
    rw [← zpow_natCast, hgap]
  have hcancel :
      (X.map (rescale q) * B.val.map (algebraMap 𝕜 K)) * B⁻¹.val.map (algebraMap 𝕜 K) =
        X.map (rescale q) := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, B.mul_inv]
    simp [Matrix.map_one _ (map_zero _) (map_one _)]
  have hvec :
      ((Matrix.GeneralLinearGroup.kroneckerHom
        ((Matrix.GeneralLinearGroup.transposeMulEquiv β B⁻¹).unop, A)).val.map
        (algebraMap 𝕜 K)) *ᵥ X.vec =
        (A.val.map (algebraMap 𝕜 K) * X * B⁻¹.val.map (algebraMap 𝕜 K)).vec := by
    simp only [Matrix.GeneralLinearGroup.coe_kroneckerHom,
      Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.map_kronecker,
      Matrix.transpose_map, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  rw [bgNormalizeTarget_apply, zpow_smul_blockDiffOp]
  simp only [Matrix.sub_mul, hcancel, Matrix.smul_mul, Matrix.vec_sub, Matrix.vec_smul,
    ← hvec, hshift, Matrix.vec_map]
  funext i
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def]

omit [Fintype α] [DecidableEq α] in
private theorem bgNormalizeTarget_neg_blockLaurentPolyToGerm (m n : ℤ) (B : GL β 𝕜)
    (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    bgNormalizeTarget n B (-blockLaurentPolyToGerm m n u) =
      polynomialDegreeLTToGerm (n - m).toNat (bgNormalizeDomain (n - m).toNat B u) := by
  have hterm (r : Fin (n - m).toNat) :
      (coordinate (0 : 𝕜) ^ n •
        -(coordinate (0 : 𝕜) ^ ((r : ℤ) - n) • (u r).map (algebraMap 𝕜 K)) *
          B⁻¹.val.map (algebraMap 𝕜 K)).vec =
        coordinate (0 : 𝕜) ^ (r : ℕ) • ((-(u r * B⁻¹.val)).map (algebraMap 𝕜 K)).vec := by
    have hpow : coordinate (0 : 𝕜) ^ n * coordinate (0 : 𝕜) ^ ((r : ℤ) - n) =
        coordinate (0 : 𝕜) ^ (r : ℕ) := by
      rw [← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), add_comm n, sub_add_cancel, zpow_natCast]
    have hmap : (-(u r * B⁻¹.val)).map (algebraMap 𝕜 K) =
        -((u r).map (algebraMap 𝕜 K) * B⁻¹.val.map (algebraMap 𝕜 K)) := by
      rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul]
    simp only [← smul_neg, smul_smul, hpow, Matrix.smul_mul, Matrix.neg_mul,
      hmap, Matrix.vec_smul]
  funext i
  simp only [bgNormalizeTarget_apply, blockLaurentPolyToGerm_apply, ← Finset.sum_neg_distrib,
    Finset.smul_sum, Matrix.sum_mul, Matrix.vec_sum, Finset.sum_apply, hterm,
    polynomialDegreeLTToGerm_apply, bgNormalizeDomain_apply, Pi.smul_apply, Matrix.vec_map,
    Function.comp_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.smul_def, mul_comm]

/-- The block difference operator for a positive slope gap and invertible constant
blocks is injective. -/
theorem blockDiffOp_injective (q : 𝕜ˣ) {m n : ℤ} (hmn : m < n)
    (A : GL α 𝕜) (B : GL β 𝕜) :
    Injective (blockDiffOp q m n A.val B.val) := by
  intro X Y h
  have hvec := congrArg (bgNormalizeTarget n B) h
  simp only [bgNormalizeTarget_blockDiffOp q hmn] at hvec
  have hpos : 0 < (n - m).toNat := by omega
  exact Matrix.vec_inj.mp (rescaleSubMonomial_injective q hpos _ hvec)

/-- If the block difference of a matrix germ is an interval Laurent polynomial,
then the matrix germ is zero. -/
theorem eq_zero_of_blockDiffOp_mem_range (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜) {X : Matrix α β K}
    (h : blockDiffOp q m n A.val B.val X ∈ LinearMap.range (blockLaurentPolyToGerm m n)) :
    X = 0 := by
  obtain ⟨u, hu⟩ := h
  have hneg : -blockLaurentPolyToGerm m n u = blockDiffOp q m n A.val B.val (-X) := by
    rw [hu, map_neg]
  have hnorm := congrArg (bgNormalizeTarget n B) hneg
  rw [bgNormalizeTarget_neg_blockLaurentPolyToGerm, bgNormalizeTarget_blockDiffOp q hmn] at hnorm
  have hpos : 0 < (n - m).toNat := by omega
  have hvec := eq_zero_of_rescaleSubMonomial_mem_range q hq hpos _ ⟨_, hnorm⟩
  have hz : -X = 0 := Matrix.vec_inj.mp (hvec.trans Matrix.vec_zero.symm)
  exact neg_eq_zero.mp hz

/-- **Single-block Birkhoff–Guenther splitting.** Over a complete nontrivially normed field with
`‖(q : 𝕜)‖ < 1`, for `m < n` and invertible constant diagonal blocks `A` and `B`, every matrix
germ decomposes uniquely as `blockDiffOp q m n A.val B.val X - blockLaurentPolyToGerm m n u`. -/
def blockBirkhoffGuentherSplitting [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {m n : ℤ}
    (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜) :
    (Matrix α β K × (Fin (n - m).toNat → Matrix α β 𝕜)) ≃ₗ[𝕜] Matrix α β K :=
  let K_mat := Matrix.GeneralLinearGroup.kroneckerHom
    ((Matrix.GeneralLinearGroup.transposeMulEquiv β B⁻¹).unop, A)
  ((Matrix.vecLinearEquiv 𝕜).prodCongr (bgNormalizeDomain (n - m).toNat B)).trans
    ((rescaleSubMonomialEquiv q hq (by omega : 0 < (n - m).toNat) K_mat).trans
      (bgNormalizeTarget n B).symm)

/-- The forward map of `blockBirkhoffGuentherSplitting` is
`blockDiffOp - blockLaurentPolyToGerm`. -/
@[simp]
theorem blockBirkhoffGuentherSplitting_apply [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜)
    (p : Matrix α β K × (Fin (n - m).toNat → Matrix α β 𝕜)) :
    blockBirkhoffGuentherSplitting q hq hmn A B p =
      blockDiffOp q m n A.val B.val p.1 - blockLaurentPolyToGerm m n p.2 := by
  dsimp [blockBirkhoffGuentherSplitting]
  rw [LinearEquiv.symm_apply_eq, rescaleSubMonomialEquiv_apply, Matrix.vecLinearEquiv_apply,
    sub_eq_add_neg (blockDiffOp q m n A.val B.val p.1), map_add,
    bgNormalizeTarget_blockDiffOp q hmn A B p.1,
    bgNormalizeTarget_neg_blockLaurentPolyToGerm m n B p.2]

/-- The inverse of `blockBirkhoffGuentherSplitting` recovers a pair `(X, u)` from its image. -/
@[simp↓]
theorem blockBirkhoffGuentherSplitting_symm_apply [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜)
    (X : Matrix α β K) (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    (blockBirkhoffGuentherSplitting q hq hmn A B).symm
        (blockDiffOp q m n A.val B.val X - blockLaurentPolyToGerm m n u) = (X, u) := by
  rw [← blockBirkhoffGuentherSplitting_apply q hq hmn A B (X, u), LinearEquiv.symm_apply_apply]

/-- **Cokernel of the block difference operator.** Over a complete nontrivially normed field with
`‖(q : 𝕜)‖ < 1`, for `m < n` and invertible constant diagonal blocks, the interval Laurent
polynomials `∑_{-n ≤ ℓ < -m} u_ℓ z^ℓ` represent the cokernel of `blockDiffOp q m n A.val B.val`
exactly once. -/
def blockLaurentPolyEquivQuotientRange [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜) :
    (Fin (n - m).toNat → Matrix α β 𝕜) ≃ₗ[𝕜]
      Matrix α β K ⧸ LinearMap.range (blockDiffOp q m n A.val B.val) :=
  have hbij : Bijective ((blockDiffOp q m n A.val B.val).coprod (blockLaurentPolyToGerm m n)) := by
    have h : ⇑((blockDiffOp q m n A.val B.val).coprod (blockLaurentPolyToGerm m n)) =
        blockBirkhoffGuentherSplitting q hq hmn A B ∘ Prod.map id Neg.neg := by
      funext p
      simp [sub_eq_add_neg]
    rw [h]
    exact (blockBirkhoffGuentherSplitting q hq hmn A B).bijective.comp
      (bijective_id.prodMap neg_involutive.bijective)
  let h := LinearMap.bijective_coprod_iff.mp hbij
  (LinearEquiv.ofInjective (blockLaurentPolyToGerm m n) h.2.1).trans
    (Submodule.quotientEquivOfIsCompl _ _ h.2.2).symm

/-- The cokernel equivalence is induced by the inclusion of interval Laurent polynomials. -/
@[simp]
theorem blockLaurentPolyEquivQuotientRange_apply [CompleteSpace 𝕜] (q : 𝕜ˣ)
    (hq : ‖(q : 𝕜)‖ < 1) {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜)
    (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    blockLaurentPolyEquivQuotientRange q hq hmn A B u =
      Submodule.Quotient.mk (blockLaurentPolyToGerm m n u) := by
  simp [blockLaurentPolyEquivQuotientRange]

/-- The Laurent polynomial coordinates of the class of `Y` are minus the Laurent polynomial
component of the Birkhoff–Guenther splitting of `Y`. -/
@[simp]
theorem blockLaurentPolyEquivQuotientRange_symm_mk [CompleteSpace 𝕜] (q : 𝕜ˣ)
    (hq : ‖(q : 𝕜)‖ < 1) {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜) (Y : Matrix α β K) :
    (blockLaurentPolyEquivQuotientRange q hq hmn A B).symm (Submodule.Quotient.mk Y) =
      -((blockBirkhoffGuentherSplitting q hq hmn A B).symm Y).2 := by
  set p := (blockBirkhoffGuentherSplitting q hq hmn A B).symm Y
  have hY : Y = blockDiffOp q m n A.val B.val p.1 - blockLaurentPolyToGerm m n p.2 := by
    rw [← blockBirkhoffGuentherSplitting_apply q hq hmn A B, LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.symm_apply_eq, blockLaurentPolyEquivQuotientRange_apply, Submodule.Quotient.eq,
    map_neg, hY]
  exact ⟨p.1, by abel⟩

/-- The cokernel of the block difference operator has dimension `(n - m) * |α| * |β|`. -/
theorem finrank_quotient_range_blockDiffOp [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {m n : ℤ} (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜) :
    Module.finrank 𝕜 (Matrix α β K ⧸ LinearMap.range (blockDiffOp q m n A.val B.val)) =
      (n - m).toNat * (Fintype.card α * Fintype.card β) := by
  rw [← (blockLaurentPolyEquivQuotientRange q hq hmn A B).finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_matrix]

end BlockSplitting

private theorem slope_gap_step {d : ℤ} {n : ℕ} (h : d ≤ ((n + 1 : ℕ) : ℤ)) :
    d ≤ n ∨ d = (n : ℤ) + 1 := by omega

section NormalForm

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]

local notation "K" => meromorphicGerms 𝕜 0

private theorem blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) : (scaleRowsBySlope μ C.val).BlockTriangular μ :=
  blockTriangular_scaleRowsBySlope μ
    (blockTriangular_val_of_mem_leviSubgroup hC)

private theorem blockTriangular_scaleRowsBySlope_add {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) {U : Matrix ι ι K} (hU : U.StrictBlockTriangular μ) :
    (scaleRowsBySlope μ C.val + U).BlockTriangular μ ∧
      ∀ i j, μ i = μ j →
        (scaleRowsBySlope μ C.val + U) i j = scaleRowsBySlope μ C.val i j :=
  ⟨(blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup hC).add hU.blockTriangular,
    fun _ _ h ↦ by rw [Matrix.add_apply, hU h.ge, add_zero]⟩

omit [DecidableEq ι] in
private theorem toBlock_map_rescale_mul_of_left_support (q : 𝕜ˣ) {μ : ι → ℤ}
    {M A : Matrix ι ι K} (hA : A.BlockTriangular μ) (m n : ℤ)
    (hM : ∀ a b, μ b - μ a < n - m → M a b = 0) :
    (M.map (rescale q) * A).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) =
      (M.toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n)).map (rescale q) *
        A.toSquareBlock μ n := by
  have hMmap (a b : ι) (h : μ b - μ a < n - m) : (M.map (rescale q)) a b = 0 := by
    rw [Matrix.map_apply, hM a b h, map_zero]
  rw [hA.toBlock_mul_of_left_support m n hMmap]
  exact congrArg (· * _) (Matrix.submatrix_map _ _ _ _)

omit [DecidableEq ι] in
private theorem bg_step_expand (q : 𝕜ˣ) (A₀ A G U ΔG ΔU : Matrix ι ι K) (i j : ι) :
    ((G + ΔG).map (rescale q) * A) i j - ((A₀ + (U + ΔU)) * (G + ΔG)) i j =
      ((G.map (rescale q) * A) i j - ((A₀ + U) * G) i j) +
        ((ΔG.map (rescale q) * A) i j - ((A₀ + U) * ΔG) i j - (ΔU * G) i j -
          (ΔU * ΔG) i j) := by
  have hadd : A₀ + (U + ΔU) = (A₀ + U) + ΔU := by abel
  rw [Matrix.map_add _ (map_add _), hadd]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
  ring

private def diffBlock (μ : ι → ℤ) (m n : ℤ) (M₁ M₂ : Matrix ι ι K) :
    Matrix {a // μ a = m} {b // μ b = n} K :=
  (M₁ - M₂).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n)

omit [Fintype ι] [DecidableEq ι] in
private theorem diffBlock_apply (μ : ι → ℤ) (m n : ℤ) (M₁ M₂ : Matrix ι ι K)
    (a : {a // μ a = m}) (b : {b // μ b = n}) :
    diffBlock μ m n M₁ M₂ a b = M₁ a.val b.val - M₂ a.val b.val := (rfl)

private theorem toSquareBlock_scaleRowsBySlope {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) (m : ℤ) {A : Matrix ι ι K}
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    A.toSquareBlock μ m =
      coordinate (0 : 𝕜) ^ (-m) • (leviDiagBlock hC m).val.map (algebraMap 𝕜 K) := by
  rw [toSquareBlock_eq_smul_of_apply_eq m hA, BlockTriangularGroup.coe_leviDiagBlock]

private theorem toBlock_gauge_difference (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) (m n : ℤ) {A B G X Y : Matrix ι ι K}
    (hA : A.BlockTriangular μ) (hB : B.BlockTriangular μ) (hG : G.BlockUnitriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (hB_diag : ∀ i j, μ i = μ j → B i j = scaleRowsBySlope μ C.val i j)
    (hX : ∀ i j, μ j - μ i < n - m → X i j = 0)
    (hY : ∀ i j, μ j - μ i < n - m → Y i j = 0) :
    (X.map (rescale q) * A - B * X - Y * G).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      blockDiffOp q m n (leviDiagBlock hC m).val (leviDiagBlock hC n).val
        (X.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n)) -
          Y.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) := by
  simp only [Matrix.toBlock_def, Matrix.submatrix_sub, Pi.sub_apply]
  simp only [← Matrix.toBlock_def]
  rw [toBlock_map_rescale_mul_of_left_support q hA m n hX,
    hB.toBlock_mul_of_right_support m n hX, hG.blockTriangular.toBlock_mul_of_left_support m n hY,
    toSquareBlock_scaleRowsBySlope hC n hA_diag, toSquareBlock_scaleRowsBySlope hC m hB_diag,
    hG.toSquareBlock_eq_one, Matrix.mul_one, blockDiffOp_apply]

private theorem bg_step_le_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜)
    {A G U ΔG ΔU : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hG_uni : G.BlockUnitriangular μ) (hU_tri : U.StrictBlockTriangular μ) {N : ℕ}
    (hΔG_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔG i j = 0)
    (hΔU_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔU i j = 0)
    {i j : ι} (hle : μ j - μ i ≤ N)
    (h_eq : (G.map (rescale q) * A) i j = ((scaleRowsBySlope μ C.val + U) * G) i j) :
    ((G + ΔG).map (rescale q) * A) i j =
      ((scaleRowsBySlope μ C.val + (U + ΔU)) * (G + ΔG)) i j := by
  have hA0_tri := (blockTriangular_scaleRowsBySlope_add hC hU_tri).1
  have htri {M : Matrix ι ι K} (hM : M.BlockTriangular μ) :
      RaisesDegree (fun a ↦ -μ a) 0 M :=
    raisesDegree_neg_of_apply_eq_zero fun a b h ↦ hM (by omega)
  have hG' := raisesDegree_neg_of_apply_eq_zero (d := N + 1) fun a b h ↦ hΔG_supp a b h.ne
  have hU' := raisesDegree_neg_of_apply_eq_zero (d := N + 1) fun a b h ↦ hΔU_supp a b h.ne
  have hMap : RaisesDegree (fun a ↦ -μ a) (N + 1) (ΔG.map (rescale q)) :=
    raisesDegree_neg_of_apply_eq_zero fun a b h ↦ by
      rw [Matrix.map_apply, hΔG_supp a b h.ne, map_zero]
  have hΔGA := (hMap.mul (htri hA_tri)).apply_eq_zero (r := i) (s := j) (by omega)
  have hA0ΔG := ((htri hA0_tri).mul hG').apply_eq_zero (r := i) (s := j) (by omega)
  have hΔUG := (hU'.mul (htri hG_uni.blockTriangular)).apply_eq_zero (r := i) (s := j) (by omega)
  have hΔUΔG := (hU'.mul hG').apply_eq_zero (r := i) (s := j) (by omega)
  have hexp := bg_step_expand q (scaleRowsBySlope μ C.val) A G U ΔG ΔU i j
  rw [h_eq, sub_self, hΔGA, hA0ΔG, hΔUG, hΔUΔG] at hexp
  exact sub_eq_zero.mp (by simpa using hexp)

private theorem bg_step_gap_eq [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A G U : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (hG_uni : G.BlockUnitriangular μ) (hU_tri : U.StrictBlockTriangular μ) (N : ℕ)
    (sol : (m : ℤ) → Matrix {i // μ i = m} {j // μ j = m + (N + 1 : ℤ)} K ×
      (Fin (m + (N + 1 : ℤ) - m).toNat →
        Matrix {i // μ i = m} {j // μ j = m + (N + 1 : ℤ)} 𝕜))
    (hsol : ∀ m, blockBirkhoffGuentherSplitting q hq (by omega : m < m + (N + 1 : ℤ))
      (leviDiagBlock hC m) (leviDiagBlock hC (m + (N + 1 : ℤ))) (sol m) =
      ((scaleRowsBySlope μ C.val + U) * G - G.map (rescale q) * A).toBlock
        (fun i ↦ μ i = m) (fun j ↦ μ j = m + (N + 1 : ℤ)))
    {i j : ι} (heq : μ j - μ i = (N + 1 : ℤ)) :
    let ΔG := ofGradeBlocks μ μ (N + 1) (fun m ↦ (sol m).1)
    let ΔU := ofGradeBlocks μ μ (N + 1)
      (fun m ↦ blockLaurentPolyToGerm m (m + (N + 1 : ℤ)) (sol m).2)
    ((G + ΔG).map (rescale q) * A) i j =
      ((scaleRowsBySlope μ C.val + (U + ΔU)) * (G + ΔG)) i j := by
  intro ΔG ΔU
  let m := μ i
  let n := m + (N + 1 : ℤ)
  have hj : μ j = n := by dsimp [n, m]; omega
  have hgap : n - m = (N + 1 : ℤ) := by simp [n]
  obtain ⟨hA₀, hA₀diag⟩ := blockTriangular_scaleRowsBySlope_add hC hU_tri
  have hg (a b : ι) (h : μ b - μ a < n - m) : ΔG a b = 0 :=
    ofGradeBlocks_apply_of_ne μ μ _ _ (ne_of_lt (hgap ▸ h))
  have hu (a b : ι) (h : μ b - μ a < n - m) : ΔU a b = 0 :=
    ofGradeBlocks_apply_of_ne μ μ _ _ (ne_of_lt (hgap ▸ h))
  have hΔG_block : ΔG.toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) = (sol m).1 := by
    unfold ΔG
    rw [ofGradeBlocks_toBlock]
  have hΔU_block : ΔU.toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) =
      blockLaurentPolyToGerm m n (sol m).2 := by
    unfold ΔU
    rw [ofGradeBlocks_toBlock]
  have hlin := toBlock_gauge_difference q hC m n hA_tri hA₀ hG_uni hA_diag hA₀diag hg hu
  rw [hΔG_block, hΔU_block, ← blockBirkhoffGuentherSplitting_apply q hq (by omega), hsol]
    at hlin
  have hentry := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, hj⟩) hlin
  simp only [Matrix.toBlock_apply, Matrix.sub_apply] at hentry
  have hΔUΔG := ((raisesDegree_neg_of_apply_eq_zero hu).mul
    (raisesDegree_neg_of_apply_eq_zero hg)).apply_eq_zero (r := i) (s := j) (by rw [hgap]; omega)
  apply sub_eq_zero.mp
  rw [bg_step_expand, hΔUΔG, sub_zero]
  linear_combination hentry

private theorem step_birkhoffGuenther_upto [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (N : ℕ) {G U : Matrix ι ι K} (hG_uni : G.BlockUnitriangular μ)
    (hU_tri : U.StrictBlockTriangular μ)
    (hU_bg : ∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
      (laurentSeries 0 (U i j)).coeff ℓ = 0)
    (h_eq : ∀ i j, μ j - μ i ≤ N →
      (G.map (rescale q) * A) i j = ((scaleRowsBySlope μ C.val + U) * G) i j) :
    ∃ G' U' : Matrix ι ι K, G'.BlockUnitriangular μ ∧
      U'.StrictBlockTriangular μ ∧
      (∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
        (laurentSeries 0 (U' i j)).coeff ℓ = 0) ∧
      (∀ i j, μ j - μ i ≤ (N + 1 : ℕ) →
        (G'.map (rescale q) * A) i j = ((scaleRowsBySlope μ C.val + U') * G') i j) := by
  let sol (m : ℤ) := (blockBirkhoffGuentherSplitting q hq (by omega : m < m + (N + 1 : ℤ))
    (leviDiagBlock hC m) (leviDiagBlock hC (m + (N + 1 : ℤ)))).symm
    (((scaleRowsBySlope μ C.val + U) * G - G.map (rescale q) * A).toBlock
      (fun i ↦ μ i = m) (fun j ↦ μ j = m + (N + 1 : ℤ)))
  let ΔG := ofGradeBlocks μ μ (N + 1) (fun m ↦ (sol m).1)
  let ΔU := ofGradeBlocks μ μ (N + 1) (fun m ↦ blockLaurentPolyToGerm m (m + (N + 1 : ℤ)) (sol m).2)
  refine ⟨G + ΔG, U + ΔU, ?_, ?_, ?_, ?_⟩
  · refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ ?_
    dsimp only [ΔG]
    rw [Matrix.add_apply, ofGradeBlocks_apply_of_ne μ μ (N + 1) _ (by omega), add_zero]
    exact (blockUnitriangular_iff_forall_le.mp hG_uni) i j (not_lt.mp hij)
  · exact hU_tri.add fun i j hij ↦ ofGradeBlocks_apply_of_ne μ μ (N + 1) _ (by omega)
  · intro i j hij ℓ hℓ
    simp only [Matrix.add_apply, map_add, HahnSeries.coeff_add, hU_bg i j hij ℓ hℓ, zero_add]
    by_cases hgap : μ j - μ i = (N + 1 : ℤ)
    · have hgrade : μ j = μ i + (N + 1 : ℤ) := by omega
      dsimp only [ΔU]
      rw [ofGradeBlocks_apply_of_eq μ μ (N + 1) _ hgap]
      have hzero := meromorphicLaurentCoeff_blockLaurentPolyToGerm_eq_zero (sol (μ i)).2
        (ℓ := ℓ) (by simpa only [← hgrade] using hℓ)
      simpa only [meromorphicLaurentCoeff_apply, Matrix.zero_apply] using
        congrFun (congrFun hzero ⟨i, rfl⟩) ⟨j, hgrade⟩
    · dsimp only [ΔU]
      rw [ofGradeBlocks_apply_of_ne μ μ (N + 1) _ hgap, map_zero, HahnSeries.coeff_zero]
  · intro i j hij
    rcases slope_gap_step hij with hle | heq
    · exact bg_step_le_eq q hC hA_tri hG_uni hU_tri
        (fun a b h ↦ ofGradeBlocks_apply_of_ne μ μ (N + 1) _ h)
        (fun a b h ↦ ofGradeBlocks_apply_of_ne μ μ (N + 1) _ h) hle (h_eq i j hle)
    · exact bg_step_gap_eq q hq hC hA_tri hA_diag hG_uni hU_tri N sol
        (fun m ↦ LinearEquiv.apply_symm_apply _ _) heq

private theorem exists_birkhoffGuenther_upto [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (N : ℕ) :
    ∃ G U : Matrix ι ι K, G.BlockUnitriangular μ ∧
      (U.StrictBlockTriangular μ) ∧
      (∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
        (laurentSeries 0 (U i j)).coeff ℓ = 0) ∧
      (∀ i j, μ j - μ i ≤ N →
        (G.map (rescale q) * A) i j = ((scaleRowsBySlope μ C.val + U) * G) i j) := by
  induction N with
  | zero =>
    refine ⟨1, 0, blockUnitriangular_one, Matrix.StrictBlockTriangular.zero,
      fun _ _ _ _ _ ↦ by simp, fun i j hij ↦ ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, add_zero, Matrix.mul_one]
    rcases hij.lt_or_eq with hlt | heq
    · rw [hA_tri (by omega), (blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup hC) (by omega)]
    · exact hA_diag i j (by omega)
  | succ N ih =>
    obtain ⟨G, U, hG_uni, hU_tri, hU_bg, h_eq⟩ := ih
    exact step_birkhoffGuenther_upto q hq hC hA_tri hA_diag N hG_uni hU_tri hU_bg
      h_eq

private theorem bg_diff_block_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜)
    {A G₁ A₁ G₂ A₂ : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (heq₁ : G₁.map (rescale q) * A = A₁ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (heq₂ : G₂.map (rescale q) * A = A₂ * G₂)
    (N : ℕ) (ih : ∀ i j, μ j - μ i ≤ N → G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j) (m : ℤ) :
    blockDiffOp q m (m + (N + 1 : ℤ))
      (leviDiagBlock hC m).val (leviDiagBlock hC (m + (N + 1 : ℤ))).val
      (diffBlock μ m (m + (N + 1 : ℤ)) G₁ G₂) -
      diffBlock μ m (m + (N + 1 : ℤ)) A₁ A₂ = 0 := by
  let n := m + (N + 1 : ℤ)
  have hgap : n - m = (N + 1 : ℤ) := by simp [n]
  have hg (a b : ι) (h : μ b - μ a < n - m) : (G₁ - G₂) a b = 0 := by
    rw [hgap] at h
    rw [Matrix.sub_apply, (ih a b (by omega)).1, sub_self]
  have ha (a b : ι) (h : μ b - μ a < n - m) : (A₁ - A₂) a b = 0 := by
    rw [hgap] at h
    rw [Matrix.sub_apply, (ih a b (by omega)).2, sub_self]
  have hmaster : (G₁ - G₂).map (rescale q) * A = A₁ * (G₁ - G₂) + (A₁ - A₂) * G₂ := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, heq₁, heq₂, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hlin := toBlock_gauge_difference q hC m n hA_tri hA₁_tri hG₂ hA_diag hA₁_diag hg ha
  have hzero : (G₁ - G₂).map (rescale q) * A - A₁ * (G₁ - G₂) - (A₁ - A₂) * G₂ = 0 := by
    rw [hmaster, add_sub_cancel_left, sub_self]
  rw [hzero] at hlin
  exact hlin.symm

private theorem eq_of_birkhoffGuenther_step (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A G₁ A₁ G₂ A₂ : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (heq₁ : G₁.map (rescale q) * A = A₁ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (hA₂ : IsBirkhoffGuenther μ C.val A₂)
    (heq₂ : G₂.map (rescale q) * A = A₂ * G₂)
    (N : ℕ) (ih : ∀ i j, μ j - μ i ≤ N → G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j)
    {i j : ι} (heq : μ j - μ i = (N + 1 : ℤ)) :
    G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j := by
  let m := μ i
  have hY_range : diffBlock μ m (m + (N + 1 : ℤ)) A₁ A₂ ∈
      LinearMap.range (blockLaurentPolyToGerm (α := {a // μ a = m})
        (β := {b // μ b = m + (N + 1 : ℤ)}) m (m + (N + 1 : ℤ))) := by
    rw [mem_range_blockLaurentPolyToGerm_iff]
    intro ℓ hℓ
    ext a b
    have hab : μ a.val < μ b.val := by rw [a.property, b.property]; omega
    simp [diffBlock_apply,
      hA₁.coeff_laurentSeries_eq_zero hab (by rw [a.property, b.property]; exact hℓ),
      hA₂.coeff_laurentSeries_eq_zero hab (by rw [a.property, b.property]; exact hℓ)]
  have hsplit := sub_eq_zero.mp (bg_diff_block_eq q hC hA_tri hA_diag hA₁.blockTriangular
    (fun _ _ h ↦ hA₁.apply_of_eq h) heq₁ hG₂ heq₂ N ih m)
  have hX0 : diffBlock μ m (m + (N + 1 : ℤ)) G₁ G₂ = 0 :=
    eq_zero_of_blockDiffOp_mem_range q hq (by omega) _ _ (hsplit.symm ▸ hY_range)
  have hY0 : diffBlock μ m (m + (N + 1 : ℤ)) A₁ A₂ = 0 := by
    rw [← hsplit, hX0, map_zero]
  exact ⟨sub_eq_zero.mp (congrFun (congrFun hX0 ⟨i, rfl⟩) ⟨j, by omega⟩),
    sub_eq_zero.mp (congrFun (congrFun hY0 ⟨i, rfl⟩) ⟨j, by omega⟩)⟩

private theorem eq_of_birkhoffGuenther_upto (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A G₁ A₁ G₂ A₂ : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (hG₁ : G₁.BlockUnitriangular μ) (hA₁ : IsBirkhoffGuenther μ C.val A₁)
    (heq₁ : G₁.map (rescale q) * A = A₁ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (hA₂ : IsBirkhoffGuenther μ C.val A₂)
    (heq₂ : G₂.map (rescale q) * A = A₂ * G₂) (N : ℕ) :
    ∀ i j, μ j - μ i ≤ N → G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j := by
  refine sub_le_induction μ (fun i j ↦ G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j) ?_ ?_ N
  · intro i j hij
    refine ⟨?_, ?_⟩
    · rw [(blockUnitriangular_iff_forall_le.mp hG₁) i j (by omega),
        (blockUnitriangular_iff_forall_le.mp hG₂) i j (by omega)]
    · rcases hij.lt_or_eq with hlt | heq
      · rw [hA₁.blockTriangular (by omega), hA₂.blockTriangular (by omega)]
      · rw [hA₁.apply_of_eq (by omega), hA₂.apply_of_eq (by omega)]
  · intro N ih i j heq
    exact eq_of_birkhoffGuenther_step q hq hC hA_tri hA_diag hA₁ heq₁ hG₂ hA₂ heq₂ N ih heq

/-- **Birkhoff–Guenther normal form.** Over a complete nontrivially normed field with
`‖(q : 𝕜)‖ < 1`, every block upper triangular meromorphic system `A` whose diagonal blocks
coincide with `scaleRowsBySlope μ C.val` (`C ∈ leviSubgroup μ 𝕜`) admits a unique block upper
unitriangular meromorphic gauge `G` to a unique Birkhoff–Guenther normal form `A_U` satisfying
`G.map (rescale q) * A = A_U * G`. -/
theorem existsUnique_birkhoffGuenther [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    ∃! p : Matrix ι ι K × Matrix ι ι K,
      p.1.BlockUnitriangular μ ∧ IsBirkhoffGuenther μ C.val p.2 ∧
        p.1.map (rescale q) * A = p.2 * p.1 := by
  obtain ⟨N, hN⟩ := exists_forall_sub_le μ
  obtain ⟨G, U, hG_uni, hU_tri, hU_bg, h_eq⟩ :=
    exists_birkhoffGuenther_upto q hq hC hA_tri hA_diag N
  obtain ⟨hAU_tri, hAU_diag⟩ := blockTriangular_scaleRowsBySlope_add hC hU_tri
  have hAU_bg : IsBirkhoffGuenther μ C.val (scaleRowsBySlope μ C.val + U) := by
    refine ⟨hAU_tri, hAU_diag, fun i j hij ℓ hℓ ↦ ?_⟩
    simp [hU_bg i j hij ℓ hℓ, (mem_leviSubgroup μ).mp hC i j hij.ne]
  refine ⟨(G, scaleRowsBySlope μ C.val + U),
    ⟨hG_uni, hAU_bg, Matrix.ext fun i j ↦ h_eq i j (hN i j)⟩, ?_⟩
  rintro ⟨G', A'⟩ ⟨hG'_uni, hA'_bg, heq'⟩
  have hpair := eq_of_birkhoffGuenther_upto q hq hC hA_tri hA_diag hG'_uni hA'_bg heq'
    hG_uni hAU_bg (Matrix.ext fun i j ↦ h_eq i j (hN i j)) N
  exact Prod.ext (Matrix.ext fun i j ↦ (hpair i j (hN i j)).1)
    (Matrix.ext fun i j ↦ (hpair i j (hN i j)).2)

section Choice

/-- The unique block unitriangular gauge to normal form. -/
def birkhoffGuentherGauge
    [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) : Matrix ι ι K :=
  (existsUnique_birkhoffGuenther q hq hC hA_tri hA_diag).exists.choose.1

/-- The normal form of the given block triangular system. -/
def birkhoffGuentherForm
    [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) : Matrix ι ι K :=
  (existsUnique_birkhoffGuenther q hq hC hA_tri hA_diag).exists.choose.2

theorem blockUnitriangular_birkhoffGuentherGauge
    [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (birkhoffGuentherGauge q hq hC hA_tri hA_diag).BlockUnitriangular μ :=
  (existsUnique_birkhoffGuenther q hq hC hA_tri hA_diag).exists.choose_spec.1

theorem isBirkhoffGuenther_birkhoffGuentherForm
    [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    IsBirkhoffGuenther μ C.val (birkhoffGuentherForm q hq hC hA_tri hA_diag) :=
  (existsUnique_birkhoffGuenther q hq hC hA_tri hA_diag).exists.choose_spec.2.1

theorem birkhoffGuentherGauge_map_rescale_mul
    [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (rescale q) * A =
      birkhoffGuentherForm q hq hC hA_tri hA_diag * birkhoffGuentherGauge q hq hC hA_tri hA_diag :=
  (existsUnique_birkhoffGuenther q hq hC hA_tri hA_diag).exists.choose_spec.2.2

/-- Any normalizing gauge and its target agree with the canonical pair. -/
theorem eq_birkhoffGuenther_of_isBirkhoffGuenther
    [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) {G B : Matrix ι ι K}
    (hG : G.BlockUnitriangular μ) (hB : IsBirkhoffGuenther μ C.val B)
    (heq : G.map (rescale q) * A = B * G) :
    G = birkhoffGuentherGauge q hq hC hA_tri hA_diag ∧
      B = birkhoffGuentherForm q hq hC hA_tri hA_diag := by
  have h := existsUnique_birkhoffGuenther q hq hC hA_tri hA_diag
  have e := h.unique (y₁ := (G, B)) ⟨hG, hB, heq⟩ h.exists.choose_spec
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

end Choice

/-- With a contracting dilation, a block upper unitriangular gauge between two
Birkhoff–Guenther normal forms with the same graded part from a Levi element is the identity,
and the two forms coincide. -/
theorem eq_one_and_eq_of_isBirkhoffGuenther (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A₁ A₂ G : Matrix ι ι K}
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (hA₂ : IsBirkhoffGuenther μ C.val A₂)
    (hG : G.BlockUnitriangular μ) (heq : G.map (rescale q) * A₁ = A₂ * G) :
    G = 1 ∧ A₁ = A₂ := by
  obtain ⟨N, hN⟩ := exists_forall_sub_le μ
  have heq₁ : (1 : Matrix ι ι K).map (rescale q) * A₁ = A₁ * 1 := by
    simp [Matrix.map_one _ (map_zero _) (map_one _)]
  have he := eq_of_birkhoffGuenther_upto q hq hC hA₁.blockTriangular
    (fun _ _ hij ↦ hA₁.apply_of_eq hij) blockUnitriangular_one hA₁ heq₁ hG hA₂ heq N
  exact ⟨(Matrix.ext fun i j ↦ (he i j (hN i j)).1).symm,
    Matrix.ext fun i j ↦ (he i j (hN i j)).2⟩

private theorem target_triangular_and_diagonal_of_gauge (q : 𝕜ˣ) {μ : ι → ℤ}
    {A B G : Matrix ι ι K} (hA : A.BlockTriangular μ) (hG : G.BlockUnitriangular μ)
    (he : G.map (rescale q) * A = B * G) :
    B.BlockTriangular μ ∧ ∀ m, B.toSquareBlock μ m = A.toSquareBlock μ m := by
  have hGmap := hG.map (rescale q)
  have hb : B = (G.map (rescale q) * A) * G⁻¹ := by
    rw [he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG.isUnit_det, Matrix.mul_one]
  refine ⟨hb ▸ (hGmap.blockTriangular.mul hA).mul hG.inv.blockTriangular, fun m ↦ ?_⟩
  rw [hb, (hGmap.blockTriangular.mul hA).toSquareBlock_mul hG.inv.blockTriangular,
    hGmap.blockTriangular.toSquareBlock_mul hA, hGmap.toSquareBlock_eq_one,
    hG.inv.toSquareBlock_eq_one, Matrix.one_mul, Matrix.mul_one]

/-- From a block upper triangular source with the graded diagonal blocks of a Levi element,
there is at most one block upper unitriangular gauge to a fixed target for any unit dilation. -/
theorem eq_of_blockUnitriangular_of_map_rescale_mul_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) {A₁ A₂ G₁ G₂ : Matrix ι ι K} (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hG₁ : G₁.BlockUnitriangular μ) (heq₁ : G₁.map (rescale q) * A₁ = A₂ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (heq₂ : G₂.map (rescale q) * A₁ = A₂ * G₂) :
    G₁ = G₂ := by
  obtain ⟨hA₂_tri, hblocks⟩ := target_triangular_and_diagonal_of_gauge q hA₁_tri hG₁ heq₁
  have hA₂_diag (i j : ι) (h : μ i = μ j) : A₂ i j = scaleRowsBySlope μ C.val i j :=
    (congrFun (congrFun (hblocks (μ i)) ⟨i, rfl⟩) ⟨j, h.symm⟩).trans (hA₁_diag i j h)
  obtain ⟨N, hN⟩ := exists_forall_sub_le μ
  suffices h : ∀ n : ℕ, ∀ i j, μ j - μ i ≤ n → G₁ i j = G₂ i j from
    Matrix.ext fun i j ↦ h N i j (hN i j)
  refine sub_le_induction μ (fun i j ↦ G₁ i j = G₂ i j) ?_ ?_
  · intro i j h
    rw [(blockUnitriangular_iff_forall_le.mp hG₁) i j (by omega),
      (blockUnitriangular_iff_forall_le.mp hG₂) i j (by omega)]
  · intro n ih i j he
    let m := μ i
    have hgap : m < m + (n + 1 : ℤ) := by omega
    have hstep := bg_diff_block_eq q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag heq₁ hG₂ heq₂ n
      (fun a b hab ↦ ⟨ih a b hab, rfl⟩) m
    have hself : diffBlock μ m (m + (n + 1 : ℤ)) A₂ A₂ = 0 :=
      Matrix.ext fun a b ↦ by simp [diffBlock_apply]
    rw [hself, sub_zero, ← map_zero (blockDiffOp q m _ _ _)] at hstep
    have hzero := blockDiffOp_injective q hgap _ _ hstep
    exact sub_eq_zero.mp (congrFun (congrFun hzero ⟨i, rfl⟩) ⟨j, by omega⟩)

end NormalForm

section Coordinates

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The coordinate space of a Birkhoff–Guenther normal form with integral slope labelling `μ`:
for each pair `(i, j)` with `μ i < μ j`, a tuple of `(μ j - μ i)` coefficients in `𝕜`. -/
abbrev BirkhoffGuentherParam (μ : ι → ℤ) (𝕜 : Type*) :=
  ∀ i j : ι, Fin (μ j - μ i).toNat → 𝕜

/-- Construct the Birkhoff–Guenther matrix from its graded part `C` and coordinate tuple `u`. -/
def birkhoffGuentherMatrix (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (u : BirkhoffGuentherParam μ 𝕜) :
    Matrix ι ι K :=
  Matrix.of fun i j ↦
    if μ i < μ j then
      blockLaurentPolyToGerm (μ i) (μ j) (fun r ↦ Matrix.of fun (_ _ : Unit) ↦ u i j r) () ()
    else if μ i = μ j then scaleRowsBySlope μ C i j else 0

@[simp]
theorem birkhoffGuentherMatrix_apply_of_lt (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ i < μ j) :
    birkhoffGuentherMatrix μ C u i j =
      ∑ r : Fin (μ j - μ i).toNat, u i j r • coordinate (0 : 𝕜) ^ ((r : ℤ) - μ j) := by
  rw [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left h, blockLaurentPolyToGerm_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply,
    smul_eq_mul, Algebra.smul_def (R := 𝕜), mul_comm]

@[simp]
theorem birkhoffGuentherMatrix_apply_of_eq (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ i = μ j) :
    birkhoffGuentherMatrix μ C u i j = scaleRowsBySlope μ C i j := by
  simp only [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_right (by omega : ¬ μ i < μ j),
    ite_eq_left h]

@[simp]
theorem birkhoffGuentherMatrix_apply_of_gt (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ j < μ i) :
    birkhoffGuentherMatrix μ C u i j = 0 := by
  simp only [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_right (by omega : ¬ μ i < μ j),
    ite_eq_right (by omega : μ i ≠ μ j)]

/-- Zero coordinates give the row-scaled block diagonal part of the constant matrix. -/
@[simp]
theorem birkhoffGuentherMatrix_zero (μ : ι → ℤ) (C : Matrix ι ι 𝕜) :
    birkhoffGuentherMatrix μ C 0 = scaleRowsBySlope μ (C.blockDiagonalPart μ) := by
  ext i j
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp [birkhoffGuentherMatrix_apply_of_lt _ _ _ h, blockDiagonalPart_apply, h.ne]
  · simp [h]
  · simp [birkhoffGuentherMatrix_apply_of_gt _ _ _ h, blockDiagonalPart_apply, h.ne.symm]

/-- The coefficient indexed by a slope gap recovers its parameter. -/
theorem coeff_birkhoffGuentherMatrix (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ i < μ j)
    (r : Fin (μ j - μ i).toNat) :
    (laurentSeries 0 (birkhoffGuentherMatrix μ C u i j)).coeff ((r : ℤ) - μ j) = u i j r := by
  rw [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left h]
  simpa only [meromorphicLaurentCoeff_apply, Matrix.of_apply] using
    congrFun (congrFun (meromorphicLaurentCoeff_blockLaurentPolyToGerm_fin
      (μ i) (μ j) (fun r ↦ Matrix.of fun (_ _ : Unit) ↦ u i j r) r) ()) ()

/-- Off the prescribed interval the Laurent coefficients vanish. -/
theorem coeff_birkhoffGuentherMatrix_eq_zero (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ i < μ j)
    {ℓ : ℤ} (hℓ : ¬(-μ j ≤ ℓ ∧ ℓ < -μ i)) :
    (laurentSeries 0 (birkhoffGuentherMatrix μ C u i j)).coeff ℓ = 0 := by
  rw [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left h]
  simpa only [meromorphicLaurentCoeff_apply, Matrix.zero_apply] using congrFun (congrFun
    (meromorphicLaurentCoeff_blockLaurentPolyToGerm_eq_zero
      (fun r ↦ Matrix.of fun (_ _ : Unit) ↦ u i j r) hℓ) ()) ()

/-- Every matrix constructed by `birkhoffGuentherMatrix` is in Birkhoff–Guenther normal form. -/
@[simp]
theorem isBirkhoffGuenther_birkhoffGuentherMatrix (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) :
    IsBirkhoffGuenther μ C (birkhoffGuentherMatrix μ C u) :=
  ⟨fun _ _ hij ↦ birkhoffGuentherMatrix_apply_of_gt μ C u hij,
    fun _ _ hij ↦ birkhoffGuentherMatrix_apply_of_eq μ C u hij,
    fun _ _ hij _ hℓ ↦ coeff_birkhoffGuentherMatrix_eq_zero μ C u hij hℓ⟩

/-- The Birkhoff–Guenther matrices with fixed graded part `(μ, C)` are in canonical bijection with
the coordinate space `BirkhoffGuentherParam μ 𝕜`. -/
def birkhoffGuentherEquiv (μ : ι → ℤ) (C : Matrix ι ι 𝕜) :
    BirkhoffGuentherParam μ 𝕜 ≃ {A : Matrix ι ι K // IsBirkhoffGuenther μ C A} where
  toFun u := ⟨birkhoffGuentherMatrix μ C u, isBirkhoffGuenther_birkhoffGuentherMatrix μ C u⟩
  invFun A i j r := (laurentSeries 0 (A.val i j)).coeff ((r : ℤ) - μ j)
  left_inv u := by
    funext i j r
    dsimp only
    have hr := r.isLt
    have h : μ i < μ j := by omega
    exact coeff_birkhoffGuentherMatrix μ C u h r
  right_inv A := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    dsimp only
    rcases lt_trichotomy (μ i) (μ j) with hlt | heq | hgt
    · apply laurentSeries_injective (a := 0)
      ext ℓ
      by_cases hℓ : -μ j ≤ ℓ ∧ ℓ < -μ i
      · let r : Fin (μ j - μ i).toNat := ⟨(ℓ + μ j).toNat, by omega⟩
        have hr : (r : ℤ) - μ j = ℓ := by dsimp [r]; omega
        simpa only [hr] using coeff_birkhoffGuentherMatrix μ C
          (fun i j r ↦ (laurentSeries 0 (A.val i j)).coeff ((r : ℤ) - μ j)) hlt r
      · rw [coeff_birkhoffGuentherMatrix_eq_zero μ C _ hlt hℓ,
          A.property.coeff_laurentSeries_eq_zero hlt hℓ]
    · rw [birkhoffGuentherMatrix_apply_of_eq μ C _ heq, A.property.apply_of_eq heq]
    · rw [birkhoffGuentherMatrix_apply_of_gt μ C _ hgt, A.property.blockTriangular hgt]

@[simp]
theorem birkhoffGuentherEquiv_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (u : BirkhoffGuentherParam μ 𝕜) :
    (birkhoffGuentherEquiv μ C u).val = birkhoffGuentherMatrix μ C u := (rfl)

@[simp]
theorem birkhoffGuentherEquiv_symm_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (A : {A : Matrix ι ι K // IsBirkhoffGuenther μ C A}) (i j : ι) (r : Fin (μ j - μ i).toNat) :
    (birkhoffGuentherEquiv μ C).symm A i j r =
      (laurentSeries 0 (A.val i j)).coeff ((r : ℤ) - μ j) := (rfl)

end Coordinates

section Finrank

variable {R ι : Type*} [Semiring R] [StrongRankCondition R]

/-- The rank (`Module.finrank`) of the Birkhoff–Guenther parameter space is
`∑ i j, (μ j - μ i)₊`. -/
theorem finrank_birkhoffGuentherParam [Fintype ι] (μ : ι → ℤ) :
    Module.finrank R (BirkhoffGuentherParam μ R) = ∑ i : ι, ∑ j : ι, (μ j - μ i).toNat := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]

/-- Grouped by distinct slopes, the rank (`Module.finrank`) of `BirkhoffGuentherParam μ R` is
`∑_{m < n} r_m r_n (n - m)`, where `r_m` is the number of indices `i : ι` with `μ i = m`. -/
theorem finrank_birkhoffGuentherParam_eq_sum_weighted_slope_gaps [Fintype ι] (μ : ι → ℤ) :
    Module.finrank R (BirkhoffGuentherParam μ R) =
      ∑ m ∈ Finset.univ.image μ, ∑ n ∈ (Finset.univ.image μ).filter (m < ·),
        (Finset.univ.filter fun i ↦ μ i = m).card *
          (Finset.univ.filter fun j ↦ μ j = n).card * (n - m).toNat := by
  classical
  rw [finrank_birkhoffGuentherParam, Finset.sum_comp (fun m ↦ ∑ j, (μ j - m).toNat) μ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comp (fun n ↦ (n - m).toNat) μ]
  simp only [nsmul_eq_mul, Finset.mul_sum, mul_assoc]
  refine (Finset.sum_subset (Finset.filter_subset (m < ·) (Finset.univ.image μ)) ?_).symm
  intro n hn_img hn_filt
  simp only [Finset.mem_filter, hn_img, true_and] at hn_filt
  have hgap : (n - m).toNat = 0 := by omega
  simp [hgap]

end Finrank

end TauCeti.meromorphicGerms

open Filter Set Topology

namespace TauCeti

/-! ### Pointwise graded models and Birkhoff–Guenther evaluation -/

section PointwiseModels

variable {K m : Type*} [Field K]

/-- The pointwise row-scaled graded model matrix with `(i, j)` entry `C i j * z^(-μ i)`. -/
def scaleRowsBySlopeEval (μ : m → ℤ) (C : Matrix m m K) (z : K) : Matrix m m K :=
  Matrix.of fun i j ↦ C i j * z ^ (-μ i)

/-- Entrywise formula for `scaleRowsBySlopeEval`. -/
@[simp] theorem scaleRowsBySlopeEval_apply (μ : m → ℤ) (C : Matrix m m K) (z : K) (i j : m) :
    scaleRowsBySlopeEval μ C z i j = C i j * z ^ (-μ i) := (rfl)

/-- Slope scaling is left multiplication by the diagonal of negative slope powers. -/
theorem scaleRowsBySlopeEval_eq_diagonal_mul [Fintype m] [DecidableEq m]
    (μ : m → ℤ) (C : Matrix m m K) (z : K) :
    scaleRowsBySlopeEval μ C z = diagonal (fun i ↦ z ^ (-μ i)) * C := by
  ext i j
  simp [mul_comm]

/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlopeEval μ C z`. -/
theorem blockTriangular_scaleRowsBySlopeEval (μ : m → ℤ) {C : Matrix m m K}
    (hC : C.BlockTriangular μ) (z : K) : (scaleRowsBySlopeEval μ C z).BlockTriangular μ :=
  fun i j hij ↦ by simp [hC hij]

/-- Pointwise evaluation of a Birkhoff–Guenther matrix with graded part `(μ, C)` and coordinates
`u : meromorphicGerms.BirkhoffGuentherParam μ K`. -/
def birkhoffGuentherEval (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) : Matrix m m K :=
  Matrix.of fun i j ↦
    if μ i < μ j then ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j)
    else if μ i = μ j then C i j * z ^ (-μ i) else 0

/-- Entry of `birkhoffGuentherEval` strictly above the slope diagonal. -/
@[simp] theorem birkhoffGuentherEval_apply_of_lt (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ i < μ j) :
    birkhoffGuentherEval μ C u z i j =
      ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j) := by
  simp [birkhoffGuentherEval, h]

/-- Entry of `birkhoffGuentherEval` on the slope diagonal. -/
@[simp] theorem birkhoffGuentherEval_apply_of_eq (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ i = μ j) :
    birkhoffGuentherEval μ C u z i j = C i j * z ^ (-μ i) := by
  simp [birkhoffGuentherEval, h]

/-- The Birkhoff–Guenther evaluation agrees with its graded model on equal-slope entries. -/
theorem birkhoffGuentherEval_apply_eq_scaleRowsBySlopeEval_apply_of_eq
    (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ i = μ j) :
    birkhoffGuentherEval μ C u z i j = scaleRowsBySlopeEval μ C z i j :=
  (birkhoffGuentherEval_apply_of_eq μ C u z h).trans (scaleRowsBySlopeEval_apply μ C z i j).symm

/-- Entry of `birkhoffGuentherEval` strictly below the slope diagonal. -/
@[simp] theorem birkhoffGuentherEval_apply_of_gt (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ j < μ i) :
    birkhoffGuentherEval μ C u z i j = 0 := by
  simp [birkhoffGuentherEval, h.not_gt, h.ne.symm]

/-- Zero Birkhoff–Guenther coordinates evaluate to the row-scaled block-diagonal model. -/
@[simp] theorem birkhoffGuentherEval_zero (μ : m → ℤ) (C : Matrix m m K) (z : K) :
    birkhoffGuentherEval μ C 0 z = scaleRowsBySlopeEval μ (C.blockDiagonalPart μ) z := by
  ext i j
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp [h, Matrix.blockDiagonalPart_apply, h.ne]
  · simp [h]
  · simp [h, Matrix.blockDiagonalPart_apply, h.ne.symm]

/-- Every Birkhoff–Guenther evaluation is block upper triangular for `μ`. -/
theorem blockTriangular_birkhoffGuentherEval (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) :
    (birkhoffGuentherEval μ C u z).BlockTriangular μ :=
  fun _ _ h ↦ birkhoffGuentherEval_apply_of_gt μ C u z h

/-- Every entry of `birkhoffGuentherEval` is meromorphic at `0`. -/
theorem meromorphicAt_birkhoffGuentherEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : m) :
    MeromorphicAt (fun z ↦ birkhoffGuentherEval μ C u z i j) 0 := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp_rw [birkhoffGuentherEval_apply_of_lt _ _ _ _ h]
    exact MeromorphicAt.fun_sum fun r _ ↦
      (MeromorphicAt.const (u i j r) 0).mul ((MeromorphicAt.id 0).zpow ((r : ℤ) - μ j))
  · simp_rw [birkhoffGuentherEval_apply_of_eq _ _ _ _ h]
    exact (MeromorphicAt.const (C i j) 0).mul ((MeromorphicAt.id 0).zpow (-μ i))
  · simp_rw [birkhoffGuentherEval_apply_of_gt _ _ _ _ h]
    exact MeromorphicAt.const 0 0

/-- The entries of the graded model are meromorphic at zero. -/
theorem meromorphicAt_scaleRowsBySlopeEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (i j : m) :
    MeromorphicAt (fun z ↦ scaleRowsBySlopeEval μ C z i j) 0 :=
  (MeromorphicAt.const (C i j) 0).mul ((MeromorphicAt.id 0).zpow (-μ i))

/-- The pointwise graded model represents the slope-scaled germ. -/
@[simp↓] theorem meromorphicGerms_mk_scaleRowsBySlopeEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (i j : m) :
    meromorphicGerms.mk (fun z ↦ scaleRowsBySlopeEval μ C z i j)
        (meromorphicAt_scaleRowsBySlopeEval μ C i j) =
      meromorphicGerms.scaleRowsBySlope μ C i j := by
  apply Subtype.ext
  rw [meromorphicGerms.coe_mk, meromorphicGerms.scaleRowsBySlope_apply]
  simpa only [sub_zero, scaleRowsBySlopeEval_apply] using
    (meromorphicGerms.coe_smul_coordinate_zpow (a := 0) (C i j) (-μ i)).symm

/-- Graded model entries are differentiable off zero. -/
theorem differentiableOn_scaleRowsBySlopeEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (i j : m) :
    DifferentiableOn 𝕜 (fun z ↦ scaleRowsBySlopeEval μ C z i j) {0}ᶜ := by
  simp_rw [scaleRowsBySlopeEval_apply]
  exact (differentiableOn_zpow _ {0}ᶜ (.inl (by simp))).const_mul (C i j)

/-- The germ at `0` of `birkhoffGuentherEval` equals `meromorphicGerms.birkhoffGuentherMatrix`. -/
@[simp] theorem meromorphicGerms_mk_birkhoffGuentherEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : m) :
    meromorphicGerms.mk (fun z ↦ birkhoffGuentherEval μ C u z i j)
        (meromorphicAt_birkhoffGuentherEval μ C u i j) =
      meromorphicGerms.birkhoffGuentherMatrix μ C u i j := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_lt _ _ _ h]
    apply Subtype.ext; rw [meromorphicGerms.coe_mk]
    rw [meromorphicGerms.coe_sum_smul_coordinate_zpow (u i j) (fun r ↦ (r : ℤ) - μ j) Finset.univ]
    simp only [sub_zero]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z ↦
      birkhoffGuentherEval_apply_of_lt μ C u z h)
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_eq _ _ _ h,
      meromorphicGerms.scaleRowsBySlope_apply]
    apply Subtype.ext; rw [meromorphicGerms.coe_mk, meromorphicGerms.coe_smul_coordinate_zpow]
    simp only [sub_zero]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z ↦
      birkhoffGuentherEval_apply_of_eq μ C u z h)
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_gt _ _ _ h]
    apply Subtype.ext; rw [meromorphicGerms.coe_mk, ZeroMemClass.coe_zero, ← Filter.Germ.coe_zero]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z ↦
      birkhoffGuentherEval_apply_of_gt μ C u z h)

/-- Every entry of `birkhoffGuentherEval` is differentiable away from zero. -/
theorem differentiableOn_birkhoffGuentherEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜)
    (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : m) :
    DifferentiableOn 𝕜 (fun z ↦ birkhoffGuentherEval μ C u z i j) {0}ᶜ := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp_rw [birkhoffGuentherEval_apply_of_lt _ _ _ _ h]
    exact DifferentiableOn.fun_sum fun _ _ ↦
      (differentiableOn_zpow _ {0}ᶜ (.inl (by simp))).const_mul _
  · simp_rw [birkhoffGuentherEval_apply_of_eq _ _ _ _ h]
    exact (differentiableOn_zpow _ {0}ᶜ (.inl (by simp))).const_mul _
  · simp_rw [birkhoffGuentherEval_apply_of_gt _ _ _ _ h]; exact differentiableOn_const 0

end PointwiseModels

end TauCeti
