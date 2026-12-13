/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.NegativeSlope
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.DegreeComponent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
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
  rw [scaleRowsBySlope_apply, Algebra.smul_def, map_mul, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, laurentSeries_coordinate_zpow,
    HahnSeries.single_mul_single, zero_add, mul_one]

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
  have hc : (C.map (algebraMap 𝕜 K)).val = C.val.map (algebraMap 𝕜 K) :=
    Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j C
  rw [heq, ← hz, ← hc]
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

private theorem toSlopeBlock_mul {R : Type*} [CommRing R] [Fintype ι] {μ : ι → ℤ}
    (m k n : ℤ) (A B : Matrix ι ι R)
    (h : ∀ a b t, μ a = m → μ b = n → μ t ≠ k → A a t * B t b = 0) :
    (A * B).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      A.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = k) *
        B.toBlock (fun i ↦ μ i = k) (fun j ↦ μ j = n) := by
  rw [Matrix.toBlock_mul_eq_add _ (fun t ↦ μ t = k), add_eq_left]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun (t : {t // μ t ≠ k}) _ ↦ h i j t i.property j.property t.property

private theorem toSquareBlock_eq_smul_of_apply_eq {μ : ι → ℤ} {C : Matrix ι ι 𝕜}
    {A : Matrix ι ι K} (m : ℤ)
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    A.toSquareBlock μ m =
      coordinate (0 : 𝕜) ^ (-m) • (C.toSquareBlock μ m).map (algebraMap 𝕜 K) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.toSquareBlock_def, Matrix.toBlock_apply,
    hA _ _ (i.property.trans j.property.symm), scaleRowsBySlope_apply, i.property,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Algebra.smul_def (R := 𝕜), mul_comm]

private theorem toSquareBlock_levi_conj [Fintype ι] {μ : ι → ℤ} (m : ℤ)
    (D C E : Matrix ι ι 𝕜) (hD : ∀ i j, μ i ≠ μ j → D i j = 0)
    (hE : ∀ i j, μ i ≠ μ j → E i j = 0) :
    (D * C * E).toSquareBlock μ m =
      D.toSquareBlock μ m * C.toSquareBlock μ m * E.toSquareBlock μ m := by
  have he := toSlopeBlock_mul (μ := μ) m m m (D * C) E fun a b t _ hb ht ↦ by
    rw [hE t b (by simpa only [hb] using ht), mul_zero]
  have hd := toSlopeBlock_mul (μ := μ) m m m D C fun a b t ha _ ht ↦ by
    rw [hD a t (by simpa only [ha] using ht.symm), zero_mul]
  simpa only [Matrix.toSquareBlock_def, hd] using he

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
  · have hblock := (hD_bt.mul hA.1).toSquareBlock_mul hDi_bt (μ i)
    rw [hD_bt.toSquareBlock_mul hA.1, toSquareBlock_eq_smul_of_apply_eq (μ i)
      (fun _ _ h ↦ hA.apply_of_eq h), Matrix.mul_smul, Matrix.smul_mul,
      Matrix.map_toSquareBlock, Matrix.map_toSquareBlock, ← Matrix.map_mul, ← Matrix.map_mul,
      ← toSquareBlock_levi_conj (μ i) _ C _ hD_off hDi_off] at hblock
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
  rw [blockDiffOp_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, smul_smul,
    ← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), ← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)),
    add_neg_cancel, zpow_zero, one_smul, ← sub_eq_add_neg]

variable [Fintype β] [DecidableEq β]

private def bgNormalizeTarget (n : ℤ) (B : GL β 𝕜) : Matrix α β K ≃ₗ[𝕜] (β × α → K) :=
  ((LinearEquiv.smulOfNeZero K (Matrix α β K) (coordinate (0 : 𝕜) ^ n)
    (zpow_ne_zero _ (coordinate_ne_zero (0 : 𝕜)))).restrictScalars 𝕜).trans <|
    ((B⁻¹.map (algebraMap 𝕜 K)).mulRightMatrixLinearEquiv α 𝕜).trans (Matrix.vecLinearEquiv 𝕜)

private theorem bgNormalizeTarget_apply (n : ℤ) (B : GL β 𝕜) (Y : Matrix α β K) :
    bgNormalizeTarget n B Y =
      (coordinate (0 : 𝕜) ^ n • Y * B⁻¹.val.map (algebraMap 𝕜 K)).vec := by
  have hmap : (B⁻¹.map (algebraMap 𝕜 K)).val = B⁻¹.val.map (algebraMap 𝕜 K) :=
    Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j B⁻¹
  simp only [bgNormalizeTarget, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, Matrix.GeneralLinearGroup.mulRightMatrixLinearEquiv_apply,
    hmap, Matrix.vecLinearEquiv_apply]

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
  rw [bgNormalizeTarget_apply, zpow_smul_blockDiffOp, ← hgap, zpow_natCast,
    Matrix.sub_mul, Matrix.mul_assoc (X.map _), ← Matrix.map_mul, B.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.smul_mul, Matrix.vec_sub,
    Matrix.vec_smul, Matrix.vec_map, ← Matrix.transpose_transpose (B⁻¹.val.map (algebraMap 𝕜 K)),
    ← Matrix.kronecker_mulVec_vec, ← Matrix.transpose_map, ← Matrix.map_kronecker]
  rw [Matrix.GeneralLinearGroup.coe_kroneckerHom,
    Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv]
  ext i
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def, hmn.le]

omit [Fintype α] [DecidableEq α] in
private theorem bgNormalizeTarget_neg_blockLaurentPolyToGerm (m n : ℤ) (B : GL β 𝕜)
    (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    bgNormalizeTarget n B (-blockLaurentPolyToGerm m n u) =
      polynomialDegreeLTToGerm (n - m).toNat (bgNormalizeDomain (n - m).toNat B u) := by
  rw [bgNormalizeTarget_apply, blockLaurentPolyToGerm_apply, ← Finset.sum_neg_distrib,
    Finset.smul_sum, Matrix.sum_mul]
  funext ⟨j, i⟩
  rw [polynomialDegreeLTToGerm_apply, Matrix.vec, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow : coordinate (0 : 𝕜) ^ n * coordinate (0 : 𝕜) ^ ((r : ℤ) - n) =
      coordinate (0 : 𝕜) ^ (r : ℕ) := by
    rw [← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), add_comm n, sub_add_cancel, zpow_natCast]
  rw [← smul_neg, smul_smul, hpow, Matrix.smul_mul, ← Matrix.map_neg _ (map_neg _),
    ← Matrix.map_mul, Matrix.neg_mul, bgNormalizeDomain_apply]
  simp [Matrix.vec, Algebra.smul_def, mul_comm]

private theorem blockDiffOp_injective (q : 𝕜ˣ) {m n : ℤ} (hmn : m < n)
    (A : GL α 𝕜) (B : GL β 𝕜) :
    Injective (blockDiffOp q m n A.val B.val) := by
  intro X Y h
  have hvec := congrArg (bgNormalizeTarget n B) h
  simp only [bgNormalizeTarget_blockDiffOp q hmn] at hvec
  have hpos : 0 < (n - m).toNat := by omega
  exact Matrix.vec_inj.mp (rescaleSubMonomial_injective q hpos _ hvec)

private theorem eq_zero_of_blockDiffOp_mem_range (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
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

end BlockSplitting

section NormalForm

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]

local notation "K" => meromorphicGerms 𝕜 0

private theorem blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) : (scaleRowsBySlope μ C.val).BlockTriangular μ :=
  blockTriangular_scaleRowsBySlope μ
    (mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC))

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

omit [DecidableEq ι] in
private theorem mul_apply_eq_zero_of_gap_lt {μ : ι → ℤ} {A B : Matrix ι ι K}
    {d e : ℤ} (hA : ∀ i j, μ j - μ i < d → A i j = 0)
    (hB : ∀ i j, μ j - μ i < e → B i j = 0) {i j : ι} (h : μ j - μ i < d + e) :
    (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : μ k - μ i < d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

omit [DecidableEq ι] in
private theorem toSlopeBlock_mul_right {μ : ι → ℤ} (m n : ℤ) {D B : Matrix ι ι K}
    (hD : ∀ i j, μ j - μ i < n - m → D i j = 0) (hB : B.BlockTriangular μ) :
    (D * B).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      D.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) * B.toSquareBlock μ n := by
  refine toSlopeBlock_mul m n n D B fun a b t ha hb ht ↦ ?_
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [hD a t (by omega), zero_mul]
  · rw [hB (by omega : μ b < μ t), mul_zero]

omit [DecidableEq ι] in
private theorem toSlopeBlock_mul_left {μ : ι → ℤ} (m n : ℤ) {A D : Matrix ι ι K}
    (hA : A.BlockTriangular μ) (hD : ∀ i j, μ j - μ i < n - m → D i j = 0) :
    (A * D).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      A.toSquareBlock μ m * D.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) := by
  refine toSlopeBlock_mul m m n A D fun a b t ha hb ht ↦ ?_
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [hA (by omega : μ t < μ a), zero_mul]
  · rw [hD t b (by omega), mul_zero]

omit [Fintype ι] in
private theorem toSquareBlock_eq_one_of_blockUnitriangular {μ : ι → ℤ} {G : Matrix ι ι K}
    (hG : G.BlockUnitriangular μ) (m : ℤ) : G.toSquareBlock μ m = 1 := by
  rw [← Matrix.toSquareBlock_one μ m]
  exact Matrix.ext fun i j ↦ hG.apply_of_eq (i.property.trans j.property.symm)

private theorem toSquareBlock_scaleRowsBySlope {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) (m : ℤ) {A : Matrix ι ι K}
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    A.toSquareBlock μ m =
      coordinate (0 : 𝕜) ^ (-m) • (leviDiagBlock hC m).val.map (algebraMap 𝕜 K) := by
  rw [toSquareBlock_eq_smul_of_apply_eq m hA, BlockTriangularGroup.coe_leviDiagBlock]

private theorem gap_le_or_eq_succ {a : ℤ} {N : ℕ} (h : a ≤ (N + 1 : ℕ)) :
    a ≤ N ∨ a = (N + 1 : ℤ) := by omega

private theorem bg_step_le_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜)
    {A G U ΔG ΔU : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hG_uni : G.BlockUnitriangular μ) (hU_tri : U.StrictBlockTriangular μ) {N : ℕ}
    (hΔG_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔG i j = 0)
    (hΔU_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔU i j = 0)
    {i j : ι} (hle : μ j - μ i ≤ N)
    (h_eq : (G.map (rescale q) * A) i j = ((scaleRowsBySlope μ C.val + U) * G) i j) :
    ((G + ΔG).map (rescale q) * A) i j =
      ((scaleRowsBySlope μ C.val + (U + ΔU)) * (G + ΔG)) i j := by
  have hA0_tri : (scaleRowsBySlope μ C.val + U).BlockTriangular μ :=
    (blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup hC).add hU_tri.blockTriangular
  have hG' (a b : ι) (h : μ b - μ a < (N + 1 : ℤ)) : ΔG a b = 0 :=
    hΔG_supp a b (by omega)
  have hU (a b : ι) (h : μ b - μ a < (N + 1 : ℤ)) : ΔU a b = 0 :=
    hΔU_supp a b (by omega)
  have hMap (a b : ι) (h : μ b - μ a < (N + 1 : ℤ)) : (ΔG.map (rescale q)) a b = 0 := by
    rw [Matrix.map_apply, hG' a b h, map_zero]
  have hΔGA := mul_apply_eq_zero_of_gap_lt hMap (fun a b h ↦ hA_tri (i := a) (j := b) (by omega))
    (i := i) (j := j) (e := 0) (by omega)
  have hA0ΔG := mul_apply_eq_zero_of_gap_lt (fun a b h ↦ hA0_tri (i := a) (j := b) (by omega)) hG'
    (i := i) (j := j) (d := 0) (by omega)
  have hΔUG := mul_apply_eq_zero_of_gap_lt hU
    (fun a b h ↦ hG_uni.blockTriangular (i := a) (j := b) (by omega))
    (i := i) (j := j) (e := 0) (by omega)
  have hΔUΔG := mul_apply_eq_zero_of_gap_lt hU hG' (i := i) (j := j) (by omega)
  have hexp := bg_step_expand q (scaleRowsBySlope μ C.val) A G U ΔG ΔU i j
  rw [h_eq, sub_self, hΔGA, hA0ΔG, hΔUG, hΔUΔG] at hexp
  exact sub_eq_zero.mp (by simpa using hexp)

omit [Fintype ι] [DecidableEq ι] in
private theorem ofGradeBlocks_zero_of_gap_lt {μ : ι → ℤ} (d : ℤ)
    (X : (m : ℤ) → Matrix {i // μ i = m} {j // μ j = m + d} K) (i j : ι)
    (h : μ j - μ i < d) : ofGradeBlocks μ μ d X i j = 0 :=
  ofGradeBlocks_apply_of_ne μ μ d X (ne_of_lt h)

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
  have hA₀ : (scaleRowsBySlope μ C.val + U).BlockTriangular μ :=
    (blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup hC).add hU_tri.blockTriangular
  have hA₀diag : ∀ a b, μ a = μ b →
      (scaleRowsBySlope μ C.val + U) a b = scaleRowsBySlope μ C.val a b :=
    fun a b h ↦ by rw [Matrix.add_apply, hU_tri h.ge, add_zero]
  have hg (a b : ι) (h : μ b - μ a < n - m) : ΔG a b = 0 :=
    ofGradeBlocks_zero_of_gap_lt _ _ a b (hgap ▸ h)
  have hu (a b : ι) (h : μ b - μ a < n - m) : ΔU a b = 0 :=
    ofGradeBlocks_zero_of_gap_lt _ _ a b (hgap ▸ h)
  have hgmap (a b : ι) (h : μ b - μ a < n - m) : (ΔG.map (rescale q)) a b = 0 := by
    rw [Matrix.map_apply, hg a b h, map_zero]
  have left := toSlopeBlock_mul_right m n hgmap hA_tri
  have hmap : (ΔG.map (rescale q)).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) =
      (ΔG.toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n)).map (rescale q) :=
    Matrix.submatrix_map _ _ _ _
  rw [toSquareBlock_scaleRowsBySlope hC n hA_diag, hmap, ofGradeBlocks_toBlock] at left
  have right := toSlopeBlock_mul_left m n hA₀ hg
  rw [toSquareBlock_scaleRowsBySlope hC m hA₀diag, ofGradeBlocks_toBlock] at right
  have unit := toSlopeBlock_mul_right m n hu hG_uni.blockTriangular
  rw [toSquareBlock_eq_one_of_blockUnitriangular hG_uni, Matrix.mul_one] at unit
  have hΔUΔG := mul_apply_eq_zero_of_gap_lt hu hg (i := i) (j := j)
    (by rw [hgap]; omega)
  have hblock := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, by omega⟩) (hsol (μ i))
  rw [blockBirkhoffGuentherSplitting_apply] at hblock
  simp only [blockDiffOp_apply, Matrix.sub_apply, Matrix.toBlock_apply] at hblock
  have hexp := bg_step_expand q (scaleRowsBySlope μ C.val) A G U ΔG ΔU i j
  have hl := congrFun (congrFun left ⟨i, rfl⟩) ⟨j, hj⟩
  have hr := congrFun (congrFun right ⟨i, rfl⟩) ⟨j, hj⟩
  have hu' := congrFun (congrFun unit ⟨i, rfl⟩) ⟨j, hj⟩
  simp only [Matrix.toBlock_apply] at hl hr hu'
  have hentry : ΔU i j = blockLaurentPolyToGerm m n (sol m).2 ⟨i, rfl⟩ ⟨j, hj⟩ :=
    ofGradeBlocks_apply_of_eq μ μ (N + 1) _ heq
  rw [hl, hr, hu', hΔUΔG, hentry] at hexp
  dsimp only [m, n] at hexp
  exact sub_eq_zero.mp (by rw [hexp]; linear_combination hblock)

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
    rw [Matrix.add_apply, map_add, HahnSeries.coeff_add, hU_bg i j hij ℓ hℓ, zero_add]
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
    rcases gap_le_or_eq_succ hij with hle | heq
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
  have hgmap (a b : ι) (h : μ b - μ a < n - m) : ((G₁ - G₂).map (rescale q)) a b = 0 := by
    rw [Matrix.map_apply, hg a b h, map_zero]
  have ha (a b : ι) (h : μ b - μ a < n - m) : (A₁ - A₂) a b = 0 := by
    rw [hgap] at h
    rw [Matrix.sub_apply, (ih a b (by omega)).2, sub_self]
  have hmaster : (G₁ - G₂).map (rescale q) * A = A₁ * (G₁ - G₂) + (A₁ - A₂) * G₂ := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, heq₁, heq₂, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hblock := congrArg (fun M : Matrix ι ι K ↦ M.toBlock (fun i ↦ μ i = m)
    (fun j ↦ μ j = n)) hmaster
  have hadd :
      (A₁ * (G₁ - G₂) + (A₁ - A₂) * G₂).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
        (A₁ * (G₁ - G₂)).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) +
          ((A₁ - A₂) * G₂).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) :=
    congrFun (congrFun (Matrix.submatrix_add _ _) Subtype.val) Subtype.val
  have hmap : ((G₁ - G₂).map (rescale q)).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) =
      ((G₁ - G₂).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n)).map (rescale q) :=
    Matrix.submatrix_map _ _ _ _
  have hl := toSlopeBlock_mul_right m n hgmap hA_tri
  have hr := toSlopeBlock_mul_left m n hA₁_tri hg
  have hu := toSlopeBlock_mul_right m n ha hG₂.blockTriangular
  rw [hadd, hl, hr, hu, toSquareBlock_scaleRowsBySlope hC n hA_diag, hmap,
    toSquareBlock_scaleRowsBySlope hC m hA₁_diag, toSquareBlock_eq_one_of_blockUnitriangular hG₂,
    Matrix.mul_one] at hblock
  dsimp only [n] at hblock
  simpa only [blockDiffOp_apply, diffBlock, sub_eq_zero, sub_eq_iff_eq_add', add_zero] using hblock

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
    rw [meromorphicLaurentCoeff_apply, diffBlock_apply, Matrix.zero_apply, map_sub,
      HahnSeries.coeff_sub,
      hA₁.coeff_laurentSeries_eq_zero hab (by rw [a.property, b.property]; exact hℓ),
      hA₂.coeff_laurentSeries_eq_zero hab (by rw [a.property, b.property]; exact hℓ), sub_zero]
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
  induction N with
  | zero =>
    intro i j hij
    refine ⟨?_, ?_⟩
    · rw [(blockUnitriangular_iff_forall_le.mp hG₁) i j (by omega),
        (blockUnitriangular_iff_forall_le.mp hG₂) i j (by omega)]
    · rcases hij.lt_or_eq with hlt | heq
      · rw [hA₁.blockTriangular (by omega), hA₂.blockTriangular (by omega)]
      · rw [hA₁.apply_of_eq (by omega), hA₂.apply_of_eq (by omega)]
  | succ N ih =>
    intro i j hij
    rcases gap_le_or_eq_succ hij with hle | heq
    · exact ih i j hle
    · exact eq_of_birkhoffGuenther_step q hq hC hA_tri hA_diag hA₁ heq₁ hG₂ hA₂ heq₂ N ih heq

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_gap_bound [Finite ι] (μ : ι → ℤ) : ∃ N : ℕ, ∀ i j, μ j - μ i ≤ N := by
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat, fun i j ↦ ?_⟩
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
    (Finset.le_sup (f := fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat) (Finset.mem_univ (i, j))))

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
  obtain ⟨N, hN⟩ := exists_gap_bound μ
  obtain ⟨G, U, hG_uni, hU_tri, hU_bg, h_eq⟩ :=
    exists_birkhoffGuenther_upto q hq hC hA_tri hA_diag N
  have hAU_tri : (scaleRowsBySlope μ C.val + U).BlockTriangular μ :=
    (blockTriangular_scaleRowsBySlope_of_mem_leviSubgroup hC).add hU_tri.blockTriangular
  have hAU_diag : ∀ i j, μ i = μ j →
      (scaleRowsBySlope μ C.val + U) i j = scaleRowsBySlope μ C.val i j :=
    fun i j hij ↦ by rw [Matrix.add_apply, hU_tri hij.ge, add_zero]
  have hAU_bg : IsBirkhoffGuenther μ C.val (scaleRowsBySlope μ C.val + U) := by
    refine ⟨hAU_tri, hAU_diag, fun i j hij ℓ hℓ ↦ ?_⟩
    rw [Matrix.add_apply, map_add, HahnSeries.coeff_add, hU_bg i j hij ℓ hℓ, add_zero,
      scaleRowsBySlope_apply, (mem_leviSubgroup μ).mp hC i j hij.ne, zero_smul, map_zero,
      HahnSeries.coeff_zero]
  refine ⟨(G, scaleRowsBySlope μ C.val + U),
    ⟨hG_uni, hAU_bg, Matrix.ext fun i j ↦ h_eq i j (hN i j)⟩, ?_⟩
  rintro ⟨G', A'⟩ ⟨hG'_uni, hA'_bg, heq'⟩
  have hpair := eq_of_birkhoffGuenther_upto q hq hC hA_tri hA_diag hG'_uni hA'_bg heq'
    hG_uni hAU_bg (Matrix.ext fun i j ↦ h_eq i j (hN i j)) N
  exact Prod.ext (Matrix.ext fun i j ↦ (hpair i j (hN i j)).1)
    (Matrix.ext fun i j ↦ (hpair i j (hN i j)).2)

/-- With a contracting dilation, a block upper unitriangular gauge between two
Birkhoff–Guenther normal forms with the same graded part from a Levi element is the identity,
and the two forms coincide. -/
theorem eq_one_and_eq_of_isBirkhoffGuenther (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A₁ A₂ G : Matrix ι ι K}
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (hA₂ : IsBirkhoffGuenther μ C.val A₂)
    (hG : G.BlockUnitriangular μ) (heq : G.map (rescale q) * A₁ = A₂ * G) :
    G = 1 ∧ A₁ = A₂ := by
  obtain ⟨N, hN⟩ := exists_gap_bound μ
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
    hGmap.blockTriangular.toSquareBlock_mul hA, toSquareBlock_eq_one_of_blockUnitriangular hGmap,
    toSquareBlock_eq_one_of_blockUnitriangular hG.inv, Matrix.one_mul, Matrix.mul_one]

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
  obtain ⟨N, hN⟩ := exists_gap_bound μ
  suffices h : ∀ n : ℕ, ∀ i j, μ j - μ i ≤ n → G₁ i j = G₂ i j from
    Matrix.ext fun i j ↦ h N i j (hN i j)
  intro n
  induction n with
  | zero =>
    intro i j h
    rw [(blockUnitriangular_iff_forall_le.mp hG₁) i j (by omega),
      (blockUnitriangular_iff_forall_le.mp hG₂) i j (by omega)]
  | succ n ih =>
    intro i j h
    rcases gap_le_or_eq_succ h with hl | he
    · exact ih i j hl
    · let m := μ i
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

/-- Every matrix constructed by `birkhoffGuentherMatrix` is in Birkhoff–Guenther normal form. -/
@[simp]
theorem isBirkhoffGuenther_birkhoffGuentherMatrix (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) :
    IsBirkhoffGuenther μ C (birkhoffGuentherMatrix μ C u) :=
  ⟨fun i j hij ↦ birkhoffGuentherMatrix_apply_of_gt μ C u hij,
    fun i j hij ↦ birkhoffGuentherMatrix_apply_of_eq μ C u hij,
    fun i j hij ℓ hℓ ↦ by
      rw [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left hij]
      simpa only [meromorphicLaurentCoeff_apply, Matrix.zero_apply] using congrFun (congrFun
        (meromorphicLaurentCoeff_blockLaurentPolyToGerm_eq_zero
          (fun r ↦ Matrix.of fun (_ _ : Unit) ↦ u i j r) hℓ) ()) ()⟩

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
    rw [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left h]
    simpa only [meromorphicLaurentCoeff_apply, Matrix.of_apply] using
      congrFun (congrFun (meromorphicLaurentCoeff_blockLaurentPolyToGerm_fin
        (μ i) (μ j) (fun r ↦ Matrix.of fun (_ _ : Unit) ↦ u i j r) r) ()) ()
  right_inv A := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    dsimp only
    rcases lt_trichotomy (μ i) (μ j) with hlt | heq | hgt
    · rw [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left hlt]
      let Y : Matrix Unit Unit K := Matrix.of fun _ _ ↦ A.val i j
      have hY : Y ∈ LinearMap.range (blockLaurentPolyToGerm (μ i) (μ j)) := by
        refine (mem_range_blockLaurentPolyToGerm_iff Y).2 fun ℓ hℓ ↦ Matrix.ext fun _ _ ↦ ?_
        simpa only [meromorphicLaurentCoeff_apply, Y, Matrix.of_apply, Matrix.zero_apply]
          using A.property.coeff_laurentSeries_eq_zero hlt hℓ
      obtain ⟨u, hu⟩ := hY
      have hcoeff (r : Fin (μ j - μ i).toNat) :
          Y.meromorphicLaurentCoeff ((r : ℤ) - μ j) = u r := by
        rw [← hu, meromorphicLaurentCoeff_blockLaurentPolyToGerm_fin]
      have heval :
          (fun r : Fin (μ j - μ i).toNat ↦ Matrix.of fun (_ _ : Unit) ↦
            (laurentSeries 0 (A.val i j)).coeff ((r : ℤ) - μ j)) = u := by
        funext r
        ext a b
        simpa only [meromorphicLaurentCoeff_apply, Y, Matrix.of_apply] using
          congrFun (congrFun (hcoeff r) a) b
      rw [heval, hu]
      rfl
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
  rw [finrank_birkhoffGuentherParam, ← Finset.sum_fiberwise_of_maps_to (g := μ)
    (t := Finset.univ.image μ) (fun _ h ↦ Finset.mem_image_of_mem μ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  trans ∑ _i ∈ Finset.univ.filter fun i ↦ μ i = m,
      ∑ n ∈ Finset.univ.image μ, ∑ _j ∈ Finset.univ.filter fun j ↦ μ j = n, (n - m).toNat
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := μ) (t := Finset.univ.image μ)
      (fun _ h ↦ Finset.mem_image_of_mem μ h)]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  · rw [Finset.sum_comm, ← Finset.sum_subset (Finset.filter_subset (m < ·) (Finset.univ.image μ))]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Finset.sum_const, smul_eq_mul]
      ring
    · intro n hn_img hn_filt
      simp only [Finset.mem_filter, hn_img, true_and] at hn_filt
      have hgap : (n - m).toNat = 0 := by omega
      simp [hgap]

end Finrank

end TauCeti.meromorphicGerms
