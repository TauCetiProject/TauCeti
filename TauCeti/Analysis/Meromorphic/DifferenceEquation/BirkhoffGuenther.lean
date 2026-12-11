/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.NegativeSlope
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Birkhoff–Guenther normal form for integral-slope q-difference systems

Let `𝕜` be a nontrivially normed field, `q : 𝕜ˣ`, and `μ : ι → ℤ` an integral slope labelling
on a finite index type `ι`. A block upper triangular system `A` over `meromorphicGerms 𝕜 0` with
diagonal blocks `gradedModel μ C` (`z^(-μ i) C i j`) is in *Birkhoff–Guenther normal form*
(`IsBirkhoffGuenther μ C A`) when each strictly upper block `(i, j)` (`μ i < μ j`) has Laurent
coefficients supported in the interval `-μ j ≤ ℓ < -μ i`.

When `𝕜` is complete and `‖(q : 𝕜)‖ < 1`, every block upper triangular system with diagonal blocks
`gradedModel μ C.val` (`C ∈ leviSubgroup μ 𝕜`) admits a unique block upper unitriangular
meromorphic gauge to a unique Birkhoff–Guenther normal form (`existsUnique_birkhoffGuenther`).
The Birkhoff–Guenther matrices with fixed graded part `C` are parametrized linearly by
`BirkhoffGuentherParam μ 𝕜` of dimension `∑_{m < n} r_m r_n (n - m)`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §3.1, §3.3 (Propositions 3.3.1, 3.3.4, Theorem 3.3.5), and
  Appendix A.7.
-/

public noncomputable section

open Function Matrix
open scoped Kronecker

namespace TauCeti.meromorphicGerms

section Model

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The analytic graded block-diagonal model `z^(-μ i) C i j` over `meromorphicGerms 𝕜 0`. -/
def gradedModel (μ : ι → ℤ) (C : Matrix ι ι 𝕜) : Matrix ι ι K :=
  Matrix.of fun i j ↦ C i j • coordinate (0 : 𝕜) ^ (-μ i)

/-- Entrywise formula for the analytic graded model. -/
@[simp]
theorem gradedModel_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (i j : ι) :
    gradedModel μ C i j = C i j • coordinate (0 : 𝕜) ^ (-μ i) := (rfl)

/-- If `C` is block upper triangular for `μ`, then so is `gradedModel μ C`. -/
theorem blockTriangular_gradedModel (μ : ι → ℤ) {C : Matrix ι ι 𝕜}
    (hC : C.BlockTriangular μ) : (gradedModel μ C).BlockTriangular μ := fun i j hij ↦ by
  simp [hC hij]

/-- Laurent expansion of each entry of the analytic graded model. -/
theorem laurentSeries_gradedModel_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (i j : ι) :
    laurentSeries 0 (gradedModel μ C i j) = HahnSeries.single (-μ i) (C i j) := by
  rw [gradedModel_apply, Algebra.smul_def, map_mul, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, map_zpow₀, laurentSeries_coordinate,
    ← RatFunc.single_zpow, HahnSeries.single_mul_single, zero_add, mul_one]

/-- A matrix `A` over `meromorphicGerms 𝕜 0` is in *Birkhoff–Guenther normal form* with graded
part `(μ, C)` if it is block upper triangular for `μ`, agrees with `gradedModel μ C` on the
diagonal blocks, and has each strictly upper block `(i, j)` supported in Laurent degrees
`-μ j ≤ ℓ < -μ i`. -/
def IsBirkhoffGuenther (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (A : Matrix ι ι K) : Prop :=
  A.BlockTriangular μ ∧ (∀ i j, μ i = μ j → A i j = gradedModel μ C i j) ∧
    ∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
      (laurentSeries 0 (A i j)).coeff ℓ = 0

/-- Characterization of Birkhoff–Guenther normal form. -/
theorem isBirkhoffGuenther_iff (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (A : Matrix ι ι K) :
    IsBirkhoffGuenther μ C A ↔
      A.BlockTriangular μ ∧ (∀ i j, μ i = μ j → A i j = gradedModel μ C i j) ∧
        ∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
          (laurentSeries 0 (A i j)).coeff ℓ = 0 := Iff.rfl

theorem IsBirkhoffGuenther.blockTriangular {μ : ι → ℤ} {C : Matrix ι ι 𝕜} {A : Matrix ι ι K}
    (h : IsBirkhoffGuenther μ C A) : A.BlockTriangular μ := h.1

theorem IsBirkhoffGuenther.apply_of_eq {μ : ι → ℤ} {C : Matrix ι ι 𝕜} {A : Matrix ι ι K}
    (h : IsBirkhoffGuenther μ C A) {i j : ι} (hij : μ i = μ j) :
    A i j = gradedModel μ C i j := h.2.1 i j hij

theorem IsBirkhoffGuenther.coeff_laurentSeries_eq_zero {μ : ι → ℤ} {C : Matrix ι ι 𝕜}
    {A : Matrix ι ι K} (h : IsBirkhoffGuenther μ C A) {i j : ι} (hij : μ i < μ j)
    {ℓ : ℤ} (hℓ : ¬(-μ j ≤ ℓ ∧ ℓ < -μ i)) : (laurentSeries 0 (A i j)).coeff ℓ = 0 :=
  h.2.2 i j hij ℓ hℓ

/-- The graded model itself is in Birkhoff–Guenther normal form whenever `C` is block upper
triangular and vanishes strictly above the diagonal blocks. -/
theorem isBirkhoffGuenther_gradedModel (μ : ι → ℤ) {C : Matrix ι ι 𝕜}
    (hC_tri : C.BlockTriangular μ) (hC_upper : ∀ i j, μ i < μ j → C i j = 0) :
    IsBirkhoffGuenther μ C (gradedModel μ C) :=
  ⟨blockTriangular_gradedModel μ hC_tri, fun _ _ _ ↦ rfl, fun i j hij ℓ _ ↦ by
    simp [hC_upper i j hij]⟩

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
  · simp only [Matrix.mul_apply, Matrix.map_apply, gradedModel_apply, Finset.sum_mul,
      Algebra.smul_def, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hlj : μ l = μ j
    · by_cases hik : μ i = μ k
      · have hkl : μ k = μ l := by omega
        rw [hA.apply_of_eq hkl, gradedModel_apply, Algebra.smul_def, ← hik]
        ring
      · simp [hD_off i k hik]
    · simp [hDi_off l j hlj]
  · simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hlj : μ l = μ j
    · by_cases hik : μ i = μ k
      · have hkl : μ k < μ l := by omega
        have hcoeff := hA.coeff_laurentSeries_eq_zero hkl (ℓ := ℓ)
          (by rw [← hik, hlj]; exact hℓ)
        simp only [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
        rw [HahnSeries.coeff_mul_single_zero, HahnSeries.single_zero_mul_eq_smul,
          HahnSeries.coeff_smul, smul_eq_mul, hcoeff, mul_zero, zero_mul]
      · simp [hD_off i k hik]
    · simp [hDi_off l j hlj]

end Model

section BlockSplitting

variable {𝕜 α β : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The linear block difference operator `X ↦ X(qz) (z^(-n) B) - (z^(-m) A) X(z)` on
`α × β` matrices over `meromorphicGerms 𝕜 0`. -/
def blockDiffOp [Fintype α] [Fintype β] (q : 𝕜ˣ) (m n : ℤ)
    (A : Matrix α α 𝕜) (B : Matrix β β 𝕜) : Matrix α β K →ₗ[𝕜] Matrix α β K where
  toFun X := X.map (rescale q) * (coordinate (0 : 𝕜) ^ (-n) • B.map (algebraMap 𝕜 K)) -
    (coordinate (0 : 𝕜) ^ (-m) • A.map (algebraMap 𝕜 K)) * X
  map_add' X Y := by
    ext i j
    simp [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.mul_add]
    ring
  map_smul' c X := by
    apply Matrix.ext; intro i j
    simp only [RingHom.id_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.map_apply, map_smul]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
    simp_rw [mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Evaluation of the block difference operator. -/
@[simp]
theorem blockDiffOp_apply [Fintype α] [Fintype β] (q : 𝕜ˣ) (m n : ℤ)
    (A : Matrix α α 𝕜) (B : Matrix β β 𝕜) (X : Matrix α β K) :
    blockDiffOp q m n A B X =
      X.map (rescale q) * (coordinate (0 : 𝕜) ^ (-n) • B.map (algebraMap 𝕜 K)) -
        (coordinate (0 : 𝕜) ^ (-m) • A.map (algebraMap 𝕜 K)) * X := (rfl)

/-- Embed a tuple of `(n - m)` constant matrices into `Matrix α β K` as a Laurent polynomial
supported in degrees `-n ≤ ℓ < -m`. -/
def blockBGToGerm (m n : ℤ) : (Fin (n - m).toNat → Matrix α β 𝕜) →ₗ[𝕜] Matrix α β K where
  toFun u := ∑ r : Fin (n - m).toNat,
    coordinate (0 : 𝕜) ^ ((r : ℤ) - n) • (u r).map (algebraMap 𝕜 K)
  map_add' u v := by
    simp only [Pi.add_apply, Matrix.map_add _ (map_add _), smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i j
    simp [Algebra.smul_def, Finset.mul_sum, mul_left_comm]

/-- Evaluation of `blockBGToGerm`. -/
@[simp]
theorem blockBGToGerm_apply (m n : ℤ) (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    blockBGToGerm m n u = ∑ r : Fin (n - m).toNat,
      coordinate (0 : 𝕜) ^ ((r : ℤ) - n) • (u r).map (algebraMap 𝕜 K) := (rfl)

/-- A matrix germ lies in the range of `blockBGToGerm m n` (for `m < n`) exactly when every
entry has Laurent coefficients vanishing outside `-n ≤ ℓ < -m`. -/
theorem mem_range_blockBGToGerm_iff {m n : ℤ} (hmn : m < n) (Y : Matrix α β K) :
    Y ∈ LinearMap.range (blockBGToGerm (𝕜 := 𝕜) (α := α) (β := β) m n) ↔
      ∀ i j (ℓ : ℤ), ¬(-n ≤ ℓ ∧ ℓ < -m) → (laurentSeries 0 (Y i j)).coeff ℓ = 0 := by
  have hcoeff (u : Fin (n - m).toNat → Matrix α β 𝕜) (i j) (ℓ : ℤ) :
      (laurentSeries 0 (blockBGToGerm m n u i j)).coeff ℓ =
        if _ : -n ≤ ℓ ∧ ℓ < -m then u ⟨(ℓ + n).toNat, by omega⟩ i j else 0 := by
    simp only [blockBGToGerm_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, map_sum, map_mul, map_zpow₀, laurentSeries_coordinate,
      ← RatFunc.single_zpow, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.single_mul_single, one_mul, add_zero, HahnSeries.coeff_sum,
      HahnSeries.coeff_single]
    split_ifs with h
    · let r : Fin (n - m).toNat := ⟨(ℓ + n).toNat, by omega⟩
      rw [Finset.sum_eq_single r]
      · split_ifs
        · rfl
        · exfalso; dsimp [r] at *; omega
      · intro s _ hsr
        split_ifs with hs
        · exact absurd (Fin.ext (by dsimp [r]; omega)) hsr
        · rfl
      · simp
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · exfalso; omega
      · rfl
  constructor
  · rintro ⟨u, rfl⟩ i j ℓ hℓ
    rw [hcoeff _ i j ℓ, dite_eq_right hℓ]
  · intro hY
    refine ⟨fun r i j ↦ (laurentSeries 0 (Y i j)).coeff ((r : ℤ) - n), Matrix.ext fun i j ↦ ?_⟩
    apply laurentSeries_injective
    ext ℓ
    rw [hcoeff (fun r i j ↦ (laurentSeries 0 (Y i j)).coeff ((r : ℤ) - n)) i j ℓ]
    split_ifs with h
    · congr 2; dsimp only; omega
    · exact (hY i j ℓ h).symm

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def bgNormalizeTarget (n : ℤ) (B : GL β 𝕜) : Matrix α β K ≃ₗ[𝕜] (β × α → K) where
  toFun Y := (coordinate (0 : 𝕜) ^ n • Y * B⁻¹.val.map (algebraMap 𝕜 K)).vec
  invFun v := coordinate (0 : 𝕜) ^ (-n) •
    ((Matrix.vecLinearEquiv 𝕜).symm v * B.val.map (algebraMap 𝕜 K))
  left_inv Y := by
    simp only [Matrix.vecLinearEquiv_symm_vec, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.map_mul, B.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
      smul_smul, ← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), neg_add_cancel, zpow_zero, one_smul]
  right_inv v := by
    simp only [smul_smul, ← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), add_neg_cancel, zpow_zero,
      one_smul, Matrix.mul_assoc, ← Matrix.map_mul, B.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.vec_vecLinearEquiv_symm]
  map_add' Y₁ Y₂ := by simp [smul_add, Matrix.add_mul]
  map_smul' c Y := by simp [smul_comm (coordinate (0 : 𝕜) ^ n) c]

private def bgNormalizeDomain (d : ℕ) (B : GL β 𝕜) :
    (Fin d → Matrix α β 𝕜) ≃ₗ[𝕜] (Fin d → β × α → 𝕜) where
  toFun u r := (-(u r * B⁻¹.val)).vec
  invFun w r := -((Matrix.vecLinearEquiv 𝕜).symm (w r) * B.val)
  left_inv u := funext fun r ↦ by simp [Matrix.neg_mul, Matrix.mul_assoc]
  right_inv w := funext fun r ↦ by simp [Matrix.neg_mul, Matrix.mul_assoc]
  map_add' u v := funext fun r ↦ funext fun ⟨j, i⟩ ↦ by
    simp only [Matrix.vec, Matrix.mul_apply, Pi.add_apply, Matrix.add_apply, Matrix.neg_apply,
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c u := funext fun r ↦ funext fun ⟨j, i⟩ ↦ by
    simp [Matrix.vec, Matrix.mul_apply, Finset.mul_sum]

private theorem bgNormalizeTarget_blockDiffOp (q : 𝕜ˣ) {m n : ℤ} (hmn : m < n)
    (A : GL α 𝕜) (B : GL β 𝕜) (X : Matrix α β K) :
    bgNormalizeTarget n B (blockDiffOp q m n A.val B.val X) =
      rescaleSubMonomial q (n - m).toNat
        ((Matrix.GeneralLinearGroup.transposeMulEquiv β B⁻¹).unop.kronecker A).val X.vec := by
  have h1 : coordinate (0 : 𝕜) ^ n * coordinate (0 : 𝕜) ^ (-n) = 1 := by
    rw [← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), add_neg_cancel, zpow_zero]
  have h2 : coordinate (0 : 𝕜) ^ n * coordinate (0 : 𝕜) ^ (-m) =
      coordinate (0 : 𝕜) ^ (n - m).toNat := by
    rw [← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), ← zpow_natCast]
    congr 1; omega
  have hmul : bgNormalizeTarget n B (blockDiffOp q m n A.val B.val X) =
      (X.map (rescale q) - coordinate (0 : 𝕜) ^ (n - m).toNat •
        (A.val.map (algebraMap 𝕜 K) * X * B⁻¹.val.map (algebraMap 𝕜 K))).vec := by
    dsimp [bgNormalizeTarget]
    simp only [blockDiffOp_apply, smul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    rw [← Matrix.map_mul, B.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
      smul_smul, h1, one_smul, smul_smul, h2, ← Matrix.mul_assoc, Matrix.vec_sub, Matrix.vec_smul]
  rw [hmul]
  funext ⟨j, i⟩
  have hkron := congrFun (Matrix.kronecker_mulVec_vec
    (A.val.map (algebraMap 𝕜 K)) X (B⁻¹.val.map (algebraMap 𝕜 K))ᵀ) (j, i)
  rw [Matrix.transpose_transpose] at hkron
  simp only [Matrix.vec, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    rescaleSubMonomial_apply, smul_eq_mul] at hkron ⊢
  rw [← hkron, Matrix.mulVec, dotProduct]
  congr 1

omit [Fintype α] [DecidableEq α] in
private theorem bgNormalizeTarget_neg_blockBGToGerm (m n : ℤ) (B : GL β 𝕜)
    (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    bgNormalizeTarget n B (-blockBGToGerm m n u) =
      polynomialDegreeLTToGerm (n - m).toNat (bgNormalizeDomain (n - m).toNat B u) := by
  funext ⟨j, i⟩
  dsimp [bgNormalizeTarget, Matrix.vec]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, blockBGToGerm_apply,
    Matrix.sum_apply, polynomialDegreeLTToGerm_apply, smul_eq_mul, mul_neg, neg_mul,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow : coordinate (0 : 𝕜) ^ n * coordinate (0 : 𝕜) ^ ((r : ℤ) - n) =
      coordinate (0 : 𝕜) ^ (r : ℕ) := by
    rw [← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), ← zpow_natCast]
    congr 1; omega
  have hmat : ∑ x : β, (u r).map (algebraMap 𝕜 K) i x * B⁻¹.val.map (algebraMap 𝕜 K) x j =
      algebraMap 𝕜 K (-(bgNormalizeDomain (n - m).toNat B u r (j, i))) := by
    simp [bgNormalizeDomain, Matrix.vec, Matrix.mul_apply, map_sum, map_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc]]
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc],
    ← Finset.mul_sum, hmat]
  rw [map_neg, Algebra.smul_def]
  calc
    -(coordinate (0 : 𝕜) ^ n * (coordinate (0 : 𝕜) ^ ((r : ℤ) - n) *
        (-algebraMap 𝕜 K (bgNormalizeDomain (n - m).toNat B u r (j, i))))) =
      (coordinate (0 : 𝕜) ^ n * coordinate (0 : 𝕜) ^ ((r : ℤ) - n)) *
        algebraMap 𝕜 K (bgNormalizeDomain (n - m).toNat B u r (j, i)) := by ring
    _ = algebraMap 𝕜 K (bgNormalizeDomain (n - m).toNat B u r (j, i)) *
        coordinate (0 : 𝕜) ^ (r : ℕ) := by rw [hpow, mul_comm]

/-- **Single-block Birkhoff–Guenther splitting.** Over a complete nontrivially normed field with
`‖(q : 𝕜)‖ < 1`, for `m < n` and invertible constant diagonal blocks `A` and `B`, every matrix
germ decomposes uniquely as `blockDiffOp q m n A.val B.val X - blockBGToGerm m n u`. -/
def blockBGSplitting [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {m n : ℤ} (hmn : m < n)
    (A : GL α 𝕜) (B : GL β 𝕜) :
    (Matrix α β K × (Fin (n - m).toNat → Matrix α β 𝕜)) ≃ₗ[𝕜] Matrix α β K :=
  let K_mat := (Matrix.GeneralLinearGroup.transposeMulEquiv β B⁻¹).unop.kronecker A
  ((Matrix.vecLinearEquiv 𝕜).prodCongr (bgNormalizeDomain (n - m).toNat B)).trans
    ((rescaleSubMonomialEquiv q hq (by omega : 0 < (n - m).toNat) K_mat).trans
      (bgNormalizeTarget n B).symm)

/-- The forward map of `blockBGSplitting` is `blockDiffOp - blockBGToGerm`. -/
@[simp]
theorem blockBGSplitting_apply [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {m n : ℤ}
    (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜)
    (p : Matrix α β K × (Fin (n - m).toNat → Matrix α β 𝕜)) :
    blockBGSplitting q hq hmn A B p =
      blockDiffOp q m n A.val B.val p.1 - blockBGToGerm m n p.2 := by
  dsimp [blockBGSplitting]
  rw [LinearEquiv.symm_apply_eq, rescaleSubMonomialEquiv_apply, Matrix.vecLinearEquiv_apply,
    sub_eq_add_neg (blockDiffOp q m n A.val B.val p.1), map_add,
    bgNormalizeTarget_blockDiffOp q hmn A B p.1, bgNormalizeTarget_neg_blockBGToGerm m n B p.2]

/-- The inverse of `blockBGSplitting` recovers a pair `(X, u)` from its image. -/
theorem blockBGSplitting_symm_apply [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {m n : ℤ}
    (hmn : m < n) (A : GL α 𝕜) (B : GL β 𝕜)
    (X : Matrix α β K) (u : Fin (n - m).toNat → Matrix α β 𝕜) :
    (blockBGSplitting q hq hmn A B).symm
        (blockDiffOp q m n A.val B.val X - blockBGToGerm m n u) = (X, u) := by
  rw [← blockBGSplitting_apply q hq hmn A B (X, u), LinearEquiv.symm_apply_apply]

end BlockSplitting

section NormalForm

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]

local notation "K" => meromorphicGerms 𝕜 0

omit [DecidableEq ι] in
private theorem mul_gap_eq_zero_of_ne {μ : ι → ℤ} {M N : Matrix ι ι K} {d₁ d₂ : ℤ}
    (hM : ∀ i j, μ j - μ i ≠ d₁ → M i j = 0)
    (hN : ∀ i j, μ j - μ i ≠ d₂ → N i j = 0)
    {i j : ι} (hij : μ j - μ i ≠ d₁ + d₂) : (M * N) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : μ k - μ i = d₁
  · rw [hN k j (by omega), mul_zero]
  · rw [hM i k h1, zero_mul]

private theorem bg_step_le_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜)
    {A G U ΔG ΔU : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hG_uni : G.BlockUnitriangular μ) (hU_tri : ∀ i j, μ j ≤ μ i → U i j = 0) {N : ℕ}
    (hΔG_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔG i j = 0)
    (hΔU_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔU i j = 0)
    {i j : ι} (hle : μ j - μ i ≤ N)
    (h_eq : (G.map (rescale q) * A) i j = ((gradedModel μ C.val + U) * G) i j) :
    ((G + ΔG).map (rescale q) * A) i j = ((gradedModel μ C.val + (U + ΔU)) * (G + ΔG)) i j := by
  have h1 := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
  have hA0_tri : (gradedModel μ C.val + U).BlockTriangular μ :=
    (blockTriangular_gradedModel μ h1).add fun a b hab ↦ hU_tri a b hab.le
  have hΔGA : (ΔG.map (rescale q) * A) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : μ k - μ i = (N + 1 : ℤ)
    · rw [hA_tri (by omega : μ j < μ k), mul_zero]
    · rw [Matrix.map_apply, hΔG_supp i k hk, map_zero, zero_mul]
  have hA0ΔG : ((gradedModel μ C.val + U) * ΔG) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : μ j - μ k = (N + 1 : ℤ)
    · rw [hA0_tri (by omega : μ k < μ i), zero_mul]
    · rw [hΔG_supp k j hk, mul_zero]
  have hΔUG : (ΔU * G) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : μ k - μ i = (N + 1 : ℤ)
    · rw [hG_uni.blockTriangular (by omega : μ j < μ k), mul_zero]
    · rw [hΔU_supp i k hk, zero_mul]
  rw [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.add_apply, hΔGA, add_zero,
    show gradedModel μ C.val + (U + ΔU) = (gradedModel μ C.val + U) + ΔU by abel,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, hA0ΔG, hΔUG, mul_gap_eq_zero_of_ne hΔU_supp hΔG_supp (by omega),
    add_zero, add_zero, add_zero]
  exact h_eq

private theorem bg_step_gap_mul_left (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} {A ΔG : Matrix ι ι K}
    (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j) (N : ℕ)
    (X : (m : ℤ) → Matrix {i // μ i = m} {j // μ j = m + (N + 1 : ℤ)} K)
    (hΔG : ∀ i j, ΔG i j =
      if _ : μ j - μ i = (N + 1 : ℤ) then X (μ i) ⟨i, rfl⟩ ⟨j, by omega⟩ else 0)
    (fiber : (m : ℤ) → GL {i // μ i = m} 𝕜)
    (hfiber : ∀ m i j, (fiber m).val i j = C.val i.val j.val)
    {i j : ι} (heq : μ j - μ i = (N + 1 : ℤ)) :
    (ΔG.map (rescale q) * A) i j =
      ((X (μ i)).map (rescale q) *
        (coordinate (0 : 𝕜) ^ (-(μ i + (N + 1 : ℤ))) •
          (fiber (μ i + (N + 1 : ℤ))).val.map (algebraMap 𝕜 K))) ⟨i, rfl⟩ ⟨j, by omega⟩ := by
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k ↦ μ k = μ j)]
  rw [Fintype.sum_eq_zero (fun k : {k // ¬ μ k = μ j} ↦ (ΔG.map (rescale q)) i k.val * A k.val j)
    (fun k ↦ by
      rw [Matrix.map_apply, hΔG i k.val, dite_eq_right (by omega), map_zero, zero_mul]), add_zero]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by omega) _ _ fun k ↦ ?_
  have hk : μ k.val - μ i = (N + 1 : ℤ) := by omega
  rw [hA_diag k.val j k.property, gradedModel_apply, k.property,
    show -μ j = -(μ i + (N + 1 : ℤ)) by omega]
  simp [hΔG, hk, hfiber, Equiv.subtypeEquivRight_apply, Algebra.smul_def, mul_comm]

private theorem bg_step_gap_mul_right {μ : ι → ℤ} {C : GL ι 𝕜} {U ΔG : Matrix ι ι K}
    (hU_tri : ∀ i j, μ j ≤ μ i → U i j = 0) (N : ℕ)
    (X : (m : ℤ) → Matrix {i // μ i = m} {j // μ j = m + (N + 1 : ℤ)} K)
    (hΔG : ∀ i j, ΔG i j =
      if _ : μ j - μ i = (N + 1 : ℤ) then X (μ i) ⟨i, rfl⟩ ⟨j, by omega⟩ else 0)
    (fiber : (m : ℤ) → GL {i // μ i = m} 𝕜)
    (hfiber : ∀ m i j, (fiber m).val i j = C.val i.val j.val)
    {i j : ι} (heq : μ j - μ i = (N + 1 : ℤ)) :
    ((gradedModel μ C.val + U) * ΔG) i j =
      ((coordinate (0 : 𝕜) ^ (-μ i) • (fiber (μ i)).val.map (algebraMap 𝕜 K)) *
        X (μ i)) ⟨i, rfl⟩ ⟨j, by omega⟩ := by
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k ↦ μ k = μ i)]
  rw [Fintype.sum_eq_zero (fun k : {k // ¬ μ k = μ i} ↦
      (gradedModel μ C.val + U) i k.val * ΔG k.val j)
    (fun k ↦ by rw [hΔG k.val j, dite_eq_right (by omega), mul_zero]), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases k with ⟨k, hk_eq⟩
  have hk : μ j - μ k = (N + 1 : ℤ) := by omega
  have hX_eq (m : ℤ) (hm : μ k = m) (hm' : m + (N + 1 : ℤ) = μ j) :
      X (μ k) ⟨k, rfl⟩ ⟨j, by omega⟩ = X m ⟨k, hm⟩ ⟨j, hm'.symm⟩ := by subst hm; rfl
  rw [Matrix.add_apply, hU_tri i k hk_eq.le, add_zero, gradedModel_apply]
  simp only [hΔG k j, dite_eq_left hk, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, hfiber, Algebra.smul_def]
  rw [← hX_eq (μ i) hk_eq (by omega)]
  ring

private theorem bg_step_gap_eq [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} {A G U : Matrix ι ι K}
    (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j)
    (hG_uni : G.BlockUnitriangular μ) (hU_tri : ∀ i j, μ j ≤ μ i → U i j = 0) (N : ℕ)
    (fiber : (m : ℤ) → GL {i // μ i = m} 𝕜)
    (hfiber : ∀ m i j, (fiber m).val i j = C.val i.val j.val)
    (sol : (m : ℤ) → Matrix {i // μ i = m} {j // μ j = m + (N + 1 : ℤ)} K ×
      (Fin (m + (N + 1 : ℤ) - m).toNat →
        Matrix {i // μ i = m} {j // μ j = m + (N + 1 : ℤ)} 𝕜))
    (hsol : ∀ m, blockBGSplitting q hq (by omega : m < m + (N + 1 : ℤ))
      (fiber m) (fiber (m + (N + 1 : ℤ))) (sol m) =
      Matrix.of fun i j ↦ ((gradedModel μ C.val + U) * G - G.map (rescale q) * A) i.val j.val)
    {i j : ι} (heq : μ j - μ i = (N + 1 : ℤ)) :
    let ΔG : Matrix ι ι K := Matrix.of fun a b ↦
      if _ : μ b - μ a = (N + 1 : ℤ) then (sol (μ a)).1 ⟨a, rfl⟩ ⟨b, by omega⟩ else 0
    let ΔU : Matrix ι ι K := Matrix.of fun a b ↦
      if _ : μ b - μ a = (N + 1 : ℤ) then
        blockBGToGerm (μ a) (μ a + (N + 1 : ℤ)) (sol (μ a)).2 ⟨a, rfl⟩ ⟨b, by omega⟩
      else 0
    ((G + ΔG).map (rescale q) * A) i j =
      ((gradedModel μ C.val + (U + ΔU)) * (G + ΔG)) i j := by
  intro ΔG ΔU
  have hΔG_supp : ∀ a b, μ b - μ a ≠ (N + 1 : ℤ) → ΔG a b = 0 := fun a b h ↦ by
    simp only [ΔG, Matrix.of_apply, dite_eq_right h]
  have hΔU_supp : ∀ a b, μ b - μ a ≠ (N + 1 : ℤ) → ΔU a b = 0 := fun a b h ↦ by
    simp only [ΔU, Matrix.of_apply, dite_eq_right h]
  have hΔUG : (ΔU * G) i j = ΔU i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hG_uni.apply_of_eq rfl, Matrix.one_apply_eq, mul_one]
    · intro k _ hkj
      by_cases hk : μ k - μ i = (N + 1 : ℤ)
      · rw [(blockUnitriangular_iff_forall_le.mp hG_uni) k j (by omega), Matrix.one_apply_ne hkj,
          mul_zero]
      · rw [hΔU_supp i k hk, zero_mul]
    · simp
  have hblock := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, by omega⟩) (hsol (μ i))
  rw [blockBGSplitting_apply] at hblock
  simp only [blockDiffOp_apply, Matrix.sub_apply, Matrix.of_apply] at hblock
  rw [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.add_apply,
    show gradedModel μ C.val + (U + ΔU) = (gradedModel μ C.val + U) + ΔU by abel,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, mul_gap_eq_zero_of_ne hΔU_supp hΔG_supp (by omega), add_zero,
    bg_step_gap_mul_left q hA_diag N (ΔG := ΔG) (fun m ↦ (sol m).1) (fun _ _ ↦ rfl)
      fiber hfiber heq,
    bg_step_gap_mul_right hU_tri N (ΔG := ΔG) (fun m ↦ (sol m).1) (fun _ _ ↦ rfl)
      fiber hfiber heq, hΔUG]
  simp only [ΔU, Matrix.of_apply, dite_eq_left heq] at hblock ⊢
  linear_combination hblock

private theorem step_birkhoffGuenther_upto [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ) (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j)
    (N : ℕ) {G U : Matrix ι ι K} (hG_uni : G.BlockUnitriangular μ)
    (hG_supp : ∀ i j, (N : ℤ) < μ j - μ i → G i j = 0)
    (hU_tri : ∀ i j, μ j ≤ μ i → U i j = 0)
    (hU_supp : ∀ i j, (N : ℤ) < μ j - μ i → U i j = 0)
    (hU_bg : ∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
      (laurentSeries 0 (U i j)).coeff ℓ = 0)
    (h_eq : ∀ i j, μ j - μ i ≤ N →
      (G.map (rescale q) * A) i j = ((gradedModel μ C.val + U) * G) i j) :
    ∃ G' U' : Matrix ι ι K, G'.BlockUnitriangular μ ∧
      (∀ i j, ((N + 1 : ℕ) : ℤ) < μ j - μ i → G' i j = 0) ∧
      (∀ i j, μ j ≤ μ i → U' i j = 0) ∧
      (∀ i j, ((N + 1 : ℕ) : ℤ) < μ j - μ i → U' i j = 0) ∧
      (∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
        (laurentSeries 0 (U' i j)).coeff ℓ = 0) ∧
      (∀ i j, μ j - μ i ≤ (N + 1 : ℕ) →
        (G'.map (rescale q) * A) i j = ((gradedModel μ C.val + U') * G') i j) := by
  have h1 := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
  have h2 := mem_blockTriangularGroup_iff.mp
    (leviSubgroup_le_blockTriangularGroup ((leviSubgroup μ 𝕜).inv_mem hC))
  let fiber (m : ℤ) : GL {i // μ i = m} 𝕜 :=
    ⟨C.val.toSquareBlock μ m, C⁻¹.val.toSquareBlock μ m,
      by rw [← BlockTriangular.toSquareBlock_mul h1 h2 m, C.mul_inv, toSquareBlock_one],
      by rw [← BlockTriangular.toSquareBlock_mul h2 h1 m, C.inv_mul, toSquareBlock_one]⟩
  let sol (m : ℤ) := (blockBGSplitting q hq (by omega : m < m + (N + 1 : ℤ))
    (fiber m) (fiber (m + (N + 1 : ℤ)))).symm
    (Matrix.of fun (i : {i // μ i = m}) (j : {j // μ j = m + (N + 1 : ℤ)}) ↦
      ((gradedModel μ C.val + U) * G - G.map (rescale q) * A) i.val j.val)
  let ΔG : Matrix ι ι K := Matrix.of fun i j ↦
    if _ : μ j - μ i = (N + 1 : ℤ) then (sol (μ i)).1 ⟨i, rfl⟩ ⟨j, by omega⟩ else 0
  let ΔU : Matrix ι ι K := Matrix.of fun i j ↦
    if _ : μ j - μ i = (N + 1 : ℤ) then
      blockBGToGerm (μ i) (μ i + (N + 1 : ℤ)) (sol (μ i)).2 ⟨i, rfl⟩ ⟨j, by omega⟩
    else 0
  have hΔG_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔG i j = 0 := fun i j h ↦ by
    simp only [ΔG, Matrix.of_apply, dite_eq_right h]
  have hΔU_supp : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → ΔU i j = 0 := fun i j h ↦ by
    simp only [ΔU, Matrix.of_apply, dite_eq_right h]
  refine ⟨G + ΔG, U + ΔU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ ?_
    rw [Matrix.add_apply, hΔG_supp i j (by omega), add_zero]
    exact (blockUnitriangular_iff_forall_le.mp hG_uni) i j (not_lt.mp hij)
  · intro i j hij; rw [Matrix.add_apply, hG_supp i j (by omega), hΔG_supp i j (by omega), add_zero]
  · intro i j hij; rw [Matrix.add_apply, hU_tri i j hij, hΔU_supp i j (by omega), add_zero]
  · intro i j hij; rw [Matrix.add_apply, hU_supp i j (by omega), hΔU_supp i j (by omega), add_zero]
  · intro i j hij ℓ hℓ
    rw [Matrix.add_apply, map_add, HahnSeries.coeff_add, hU_bg i j hij ℓ hℓ, zero_add]
    by_cases hgap : μ j - μ i = (N + 1 : ℤ)
    · simp only [ΔU, Matrix.of_apply, dite_eq_left hgap]
      have hr : blockBGToGerm (μ i) (μ i + (N + 1 : ℤ)) (sol (μ i)).2 ∈
          LinearMap.range (blockBGToGerm (𝕜 := 𝕜) (α := {a // μ a = μ i})
            (β := {b // μ b = μ i + (N + 1 : ℤ)}) (μ i) (μ i + (N + 1 : ℤ))) := ⟨_, rfl⟩
      rw [mem_range_blockBGToGerm_iff (by omega : μ i < μ i + (N + 1 : ℤ))] at hr
      exact hr ⟨i, rfl⟩ ⟨j, by omega⟩ ℓ (by rw [← show μ j = μ i + (N + 1 : ℤ) by omega]; exact hℓ)
    · rw [hΔU_supp i j hgap, map_zero, HahnSeries.coeff_zero]
  · intro i j hij
    rcases (show μ j - μ i ≤ N ∨ μ j - μ i = (N + 1 : ℤ) by omega) with hle | heq
    · exact bg_step_le_eq q hC hA_tri hG_uni hU_tri hΔG_supp hΔU_supp hle (h_eq i j hle)
    · exact bg_step_gap_eq q hq hA_diag hG_uni hU_tri N fiber (fun _ _ _ ↦ rfl) sol
        (fun m ↦ LinearEquiv.apply_symm_apply _ _) heq

private theorem exists_birkhoffGuenther_upto [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ) (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j)
    (N : ℕ) :
    ∃ G U : Matrix ι ι K, G.BlockUnitriangular μ ∧
      (∀ i j, (N : ℤ) < μ j - μ i → G i j = 0) ∧
      (∀ i j, μ j ≤ μ i → U i j = 0) ∧
      (∀ i j, (N : ℤ) < μ j - μ i → U i j = 0) ∧
      (∀ i j, μ i < μ j → ∀ ℓ : ℤ, ¬(-μ j ≤ ℓ ∧ ℓ < -μ i) →
        (laurentSeries 0 (U i j)).coeff ℓ = 0) ∧
      (∀ i j, μ j - μ i ≤ N →
        (G.map (rescale q) * A) i j = ((gradedModel μ C.val + U) * G) i j) := by
  induction N with
  | zero =>
    refine ⟨1, 0, blockUnitriangular_one, fun i j hij ↦ one_apply_ne fun h ↦ by subst h; omega,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp, fun i j hij ↦ ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, add_zero, Matrix.mul_one]
    rcases hij.lt_or_eq with hlt | heq
    · have h1 := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
      rw [hA_tri (by omega), (blockTriangular_gradedModel μ h1) (by omega)]
    · exact hA_diag i j (by omega)
  | succ N ih =>
    obtain ⟨G, U, hG_uni, hG_supp, hU_tri, hU_supp, hU_bg, h_eq⟩ := ih
    exact step_birkhoffGuenther_upto q hq hC hA_tri hA_diag N hG_uni hG_supp hU_tri hU_supp hU_bg
      h_eq

private theorem bg_diff_block_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜}
    {A G₁ A₁ G₂ A₂ : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j)
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (heq₁ : G₁.map (rescale q) * A = A₁ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (heq₂ : G₂.map (rescale q) * A = A₂ * G₂)
    (N : ℕ) (ih : ∀ i j, μ j - μ i ≤ N → G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j) (m : ℤ)
    (fiber : (s : ℤ) → GL {i // μ i = s} 𝕜)
    (hfiber : ∀ s i j, (fiber s).val i j = C.val i.val j.val) :
    blockDiffOp q m (m + (N + 1 : ℤ)) (fiber m).val (fiber (m + (N + 1 : ℤ))).val
      (Matrix.of fun (a : {a // μ a = m}) (b : {b // μ b = m + (N + 1 : ℤ)}) ↦
        G₁ a.val b.val - G₂ a.val b.val) -
      (Matrix.of fun (a : {a // μ a = m}) (b : {b // μ b = m + (N + 1 : ℤ)}) ↦
        A₁ a.val b.val - A₂ a.val b.val) = 0 := by
  let X : Matrix {a // μ a = m} {b // μ b = m + (N + 1 : ℤ)} K :=
    Matrix.of fun a b ↦ G₁ a.val b.val - G₂ a.val b.val
  let Y : Matrix {a // μ a = m} {b // μ b = m + (N + 1 : ℤ)} K :=
    Matrix.of fun a b ↦ A₁ a.val b.val - A₂ a.val b.val
  change blockDiffOp q m (m + (N + 1 : ℤ)) (fiber m).val (fiber (m + (N + 1 : ℤ))).val X - Y = 0
  apply Matrix.ext; intro a b
  have hmaster : ((G₁ - G₂).map (rescale q) * A) a.val b.val =
      (A₁ * (G₁ - G₂) + (A₁ - A₂) * G₂) a.val b.val := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, heq₁, heq₂, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply]; abel
  have hL : ((G₁ - G₂).map (rescale q) * A) a.val b.val =
      (X.map (rescale q) * (coordinate (0 : 𝕜) ^ (-(m + (N + 1 : ℤ))) •
        (fiber (m + (N + 1 : ℤ))).val.map (algebraMap 𝕜 K))) a b := by
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k ↦ μ k = m + (N + 1 : ℤ)),
      Fintype.sum_eq_zero _ (fun k : {k // ¬ μ k = m + (N + 1 : ℤ)} ↦ by
        rcases lt_or_gt_of_ne k.property with hlt | hgt
        · rw [Matrix.map_apply, Matrix.sub_apply, (ih a.val k.val (by rw [a.property]; omega)).1,
            sub_self, map_zero, zero_mul]
        · rw [hA_tri (by rw [b.property]; exact hgt), mul_zero]), add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hA_diag k.val b.val (k.property.trans b.property.symm), gradedModel_apply, k.property]
      simp only [X, hfiber, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.sub_apply, map_sub, Algebra.smul_def, Algebra.algebraMap_self_apply]; ring
  have hR1 : (A₁ * (G₁ - G₂)) a.val b.val =
      ((coordinate (0 : 𝕜) ^ (-m) • (fiber m).val.map (algebraMap 𝕜 K)) * X) a b := by
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k ↦ μ k = m),
      Fintype.sum_eq_zero _ (fun k : {k // ¬ μ k = m} ↦ by
        rcases lt_or_gt_of_ne k.property with hlt | hgt
        · rw [hA₁.blockTriangular (by rw [a.property]; exact hlt), zero_mul]
        · rw [Matrix.sub_apply, (ih k.val b.val (by rw [b.property]; omega)).1,
            sub_self, mul_zero]), add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hA₁.apply_of_eq (a.property.trans k.property.symm), gradedModel_apply, a.property]
      simp only [X, hfiber, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.sub_apply, Algebra.smul_def, Algebra.algebraMap_self_apply]; ring
  have hR2 : ((A₁ - A₂) * G₂) a.val b.val = Y a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b.val (fun k _ hkb ↦ ?_) (by simp),
      hG₂.apply_of_eq rfl, Matrix.one_apply_eq, mul_one]
    · rfl
    · rcases lt_or_ge (μ k) (μ b.val) with hlt | hge
      · rw [Matrix.sub_apply, (ih a.val k (by rw [a.property, b.property] at *; omega)).2,
          sub_self, zero_mul]
      · rw [(blockUnitriangular_iff_forall_le.mp hG₂) k b.val hge, Matrix.one_apply_ne hkb,
          mul_zero]
  rw [Matrix.sub_apply, Matrix.zero_apply, blockDiffOp_apply, Matrix.sub_apply, ← hL, ← hR1, ← hR2]
  simp only [Matrix.add_apply] at hmaster
  linear_combination hmaster

private theorem eq_of_birkhoffGuenther_step [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A G₁ A₁ G₂ A₂ : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ) (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j)
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (heq₁ : G₁.map (rescale q) * A = A₁ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (hA₂ : IsBirkhoffGuenther μ C.val A₂)
    (heq₂ : G₂.map (rescale q) * A = A₂ * G₂)
    (N : ℕ) (ih : ∀ i j, μ j - μ i ≤ N → G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j)
    {i j : ι} (heq : μ j - μ i = (N + 1 : ℤ)) :
    G₁ i j = G₂ i j ∧ A₁ i j = A₂ i j := by
  have h1 := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
  have h2 := mem_blockTriangularGroup_iff.mp
    (leviSubgroup_le_blockTriangularGroup ((leviSubgroup μ 𝕜).inv_mem hC))
  let fiber (s : ℤ) : GL {i // μ i = s} 𝕜 :=
    ⟨C.val.toSquareBlock μ s, C⁻¹.val.toSquareBlock μ s,
      by rw [← BlockTriangular.toSquareBlock_mul h1 h2 s, C.mul_inv, toSquareBlock_one],
      by rw [← BlockTriangular.toSquareBlock_mul h2 h1 s, C.inv_mul, toSquareBlock_one]⟩
  let m := μ i
  let X : Matrix {a // μ a = m} {b // μ b = m + (N + 1 : ℤ)} K :=
    Matrix.of fun a b ↦ G₁ a.val b.val - G₂ a.val b.val
  let Y : Matrix {a // μ a = m} {b // μ b = m + (N + 1 : ℤ)} K :=
    Matrix.of fun a b ↦ A₁ a.val b.val - A₂ a.val b.val
  have hY_range : Y ∈ LinearMap.range (blockBGToGerm (𝕜 := 𝕜) (α := {a // μ a = m})
      (β := {b // μ b = m + (N + 1 : ℤ)}) m (m + (N + 1 : ℤ))) := by
    rw [mem_range_blockBGToGerm_iff (by omega : m < m + (N + 1 : ℤ))]
    intro a b ℓ hℓ
    have hab : μ a.val < μ b.val := by rw [a.property, b.property]; omega
    dsimp only [Y]
    rw [Matrix.of_apply, map_sub, HahnSeries.coeff_sub,
      hA₁.coeff_laurentSeries_eq_zero hab (by rw [a.property, b.property]; exact hℓ),
      hA₂.coeff_laurentSeries_eq_zero hab (by rw [a.property, b.property]; exact hℓ), sub_zero]
  obtain ⟨u, hu⟩ := hY_range
  have hsplit := bg_diff_block_eq q hA_tri hA_diag hA₁ heq₁ hG₂ heq₂ N ih m fiber
    (fun _ _ _ ↦ rfl)
  change blockDiffOp q m (m + (N + 1 : ℤ)) (fiber m).val (fiber (m + (N + 1 : ℤ))).val X - Y = 0
    at hsplit
  rw [← hu, ← blockBGSplitting_apply q hq (by omega : m < m + (N + 1 : ℤ))
    (fiber m) (fiber (m + (N + 1 : ℤ))) (X, u)] at hsplit
  have hpair : (X, u) = (0, 0) :=
    (blockBGSplitting q hq (by omega : m < m + (N + 1 : ℤ))
      (fiber m) (fiber (m + (N + 1 : ℤ)))).injective (hsplit.trans (map_zero _).symm)
  have hX0 : X = 0 := congrArg Prod.fst hpair
  have hu0 : u = 0 := congrArg Prod.snd hpair
  have hY0 : Y = 0 := by rw [← hu, hu0, map_zero]
  exact ⟨sub_eq_zero.mp (congrFun (congrFun hX0 ⟨i, rfl⟩) ⟨j, by omega⟩),
    sub_eq_zero.mp (congrFun (congrFun hY0 ⟨i, rfl⟩) ⟨j, by omega⟩)⟩

private theorem eq_of_birkhoffGuenther_upto [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A G₁ A₁ G₂ A₂ : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ) (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j)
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
    rcases (show μ j - μ i ≤ N ∨ μ j - μ i = (N + 1 : ℤ) by omega) with hle | heq
    · exact ih i j hle
    · exact eq_of_birkhoffGuenther_step q hq hC hA_tri hA_diag hA₁ heq₁ hG₂ hA₂ heq₂ N ih heq

/-- **Birkhoff–Guenther normal form.** Over a complete nontrivially normed field with
`‖(q : 𝕜)‖ < 1`, every block upper triangular meromorphic system `A` whose diagonal blocks
coincide with `gradedModel μ C.val` (`C ∈ leviSubgroup μ 𝕜`) admits a unique block upper
unitriangular meromorphic gauge `G` to a unique Birkhoff–Guenther normal form `A_U` satisfying
`G.map (rescale q) * A = A_U * G`. -/
theorem existsUnique_birkhoffGuenther [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = gradedModel μ C.val i j) :
    ∃! p : Matrix ι ι K × Matrix ι ι K,
      p.1.BlockUnitriangular μ ∧ IsBirkhoffGuenther μ C.val p.2 ∧
        p.1.map (rescale q) * A = p.2 * p.1 := by
  let N : ℕ := Finset.univ.sup fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat
  have hN : ∀ i j : ι, μ j - μ i ≤ N := fun i j ↦
    (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
      (Finset.le_sup (f := fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat) (Finset.mem_univ (i, j))))
  obtain ⟨G, U, hG_uni, -, hU_tri, -, hU_bg, h_eq⟩ :=
    exists_birkhoffGuenther_upto q hq hC hA_tri hA_diag N
  have h1 := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
  have hAU_tri : (gradedModel μ C.val + U).BlockTriangular μ :=
    (blockTriangular_gradedModel μ h1).add fun i j hij ↦ hU_tri i j hij.le
  have hAU_diag : ∀ i j, μ i = μ j → (gradedModel μ C.val + U) i j = gradedModel μ C.val i j :=
    fun i j hij ↦ by rw [Matrix.add_apply, hU_tri i j hij.ge, add_zero]
  have hAU_bg : IsBirkhoffGuenther μ C.val (gradedModel μ C.val + U) := by
    refine ⟨hAU_tri, hAU_diag, fun i j hij ℓ hℓ ↦ ?_⟩
    rw [Matrix.add_apply, map_add, HahnSeries.coeff_add, hU_bg i j hij ℓ hℓ, add_zero,
      gradedModel_apply, (mem_leviSubgroup μ).mp hC i j hij.ne, zero_smul, map_zero,
      HahnSeries.coeff_zero]
  refine ⟨(G, gradedModel μ C.val + U), ⟨hG_uni, hAU_bg, Matrix.ext fun i j ↦ h_eq i j (hN i j)⟩,
    ?_⟩
  rintro ⟨G', A'⟩ ⟨hG'_uni, hA'_bg, heq'⟩
  have hpair := eq_of_birkhoffGuenther_upto q hq hC hA_tri hA_diag hG'_uni hA'_bg heq' hG_uni hAU_bg
    (Matrix.ext fun i j ↦ h_eq i j (hN i j)) N
  exact Prod.ext (Matrix.ext fun i j ↦ (hpair i j (hN i j)).1)
    (Matrix.ext fun i j ↦ (hpair i j (hN i j)).2)

/-- No nonidentity block upper unitriangular gauge relates two Birkhoff–Guenther normal forms with
the same graded part. -/
theorem eq_one_and_eq_of_isBirkhoffGuenther [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A₁ A₂ G : Matrix ι ι K}
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (hA₂ : IsBirkhoffGuenther μ C.val A₂)
    (hG : G.BlockUnitriangular μ) (heq : G.map (rescale q) * A₁ = A₂ * G) :
    G = 1 ∧ A₁ = A₂ := by
  have h1 : (G, A₂) = (1, A₁) :=
    (existsUnique_birkhoffGuenther q hq hC hA₁.blockTriangular
      (fun _ _ hij ↦ hA₁.apply_of_eq hij)).unique ⟨hG, hA₂, heq⟩
      ⟨blockUnitriangular_one, hA₁, by simp [Matrix.map_one _ (map_zero _) (map_one _)]⟩
  exact ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).symm⟩

/-- Between two block upper triangular systems with the same graded diagonal blocks, there is at
most one block upper unitriangular horizontal gauge. -/
theorem eq_of_blockUnitriangular_horizontal [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A₁ A₂ G₁ G₂ : Matrix ι ι K}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = gradedModel μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = gradedModel μ C.val i j)
    (hG₁ : G₁.BlockUnitriangular μ) (heq₁ : G₁.map (rescale q) * A₁ = A₂ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (heq₂ : G₂.map (rescale q) * A₁ = A₂ * G₂) :
    G₁ = G₂ := by
  obtain ⟨⟨H, B⟩, ⟨hH_uni, hB_bg, hH_eq⟩, _⟩ :=
    existsUnique_birkhoffGuenther q hq hC hA₂_tri hA₂_diag
  have hcomp (G : Matrix ι ι K) (hG : G.BlockUnitriangular μ)
      (heq : G.map (rescale q) * A₁ = A₂ * G) :
      (H * G).BlockUnitriangular μ ∧ IsBirkhoffGuenther μ C.val B ∧
        (H * G).map (rescale q) * A₁ = B * (H * G) := by
    refine ⟨hH_uni.mul hG, hB_bg, ?_⟩
    rw [Matrix.map_mul, Matrix.mul_assoc, heq, ← Matrix.mul_assoc, hH_eq, Matrix.mul_assoc]
  have hHG : (H * G₁, B) = (H * G₂, B) :=
    (existsUnique_birkhoffGuenther q hq hC hA₁_tri hA₁_diag).unique
      (hcomp G₁ hG₁ heq₁) (hcomp G₂ hG₂ heq₂)
  have hmul : H * G₁ = H * G₂ := congrArg Prod.fst hHG
  calc
    G₁ = H⁻¹ * (H * G₁) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul H hH_uni.isUnit_det,
      Matrix.one_mul]
    _ = H⁻¹ * (H * G₂) := by rw [hmul]
    _ = G₂ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul H hH_uni.isUnit_det,
      Matrix.one_mul]

end NormalForm

section Coordinates

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The affine coordinates of a Birkhoff–Guenther normal form with integral slope labelling `μ`:
for each pair `(i, j)` with `μ i < μ j`, a tuple of `(μ j - μ i)` coefficients in `𝕜`. -/
abbrev BirkhoffGuentherParam (μ : ι → ℤ) (𝕜 : Type*) :=
  ∀ i j : ι, Fin (μ j - μ i).toNat → 𝕜

/-- Construct the Birkhoff–Guenther matrix from its graded part `C` and coordinate tuple `u`. -/
def birkhoffGuentherMatrix (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (u : BirkhoffGuentherParam μ 𝕜) :
    Matrix ι ι K :=
  Matrix.of fun i j ↦
    if μ i < μ j then
      ∑ r : Fin (μ j - μ i).toNat, u i j r • coordinate (0 : 𝕜) ^ ((r : ℤ) - μ j)
    else if μ i = μ j then gradedModel μ C i j else 0

@[simp]
theorem birkhoffGuentherMatrix_apply_of_lt (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ i < μ j) :
    birkhoffGuentherMatrix μ C u i j =
      ∑ r : Fin (μ j - μ i).toNat, u i j r • coordinate (0 : 𝕜) ^ ((r : ℤ) - μ j) := by
  simp only [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_left h]

@[simp]
theorem birkhoffGuentherMatrix_apply_of_eq (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ i = μ j) :
    birkhoffGuentherMatrix μ C u i j = gradedModel μ C i j := by
  simp only [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_right (by omega : ¬ μ i < μ j),
    ite_eq_left h]

@[simp]
theorem birkhoffGuentherMatrix_apply_of_gt (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) {i j : ι} (h : μ j < μ i) :
    birkhoffGuentherMatrix μ C u i j = 0 := by
  simp only [birkhoffGuentherMatrix, Matrix.of_apply, ite_eq_right (by omega : ¬ μ i < μ j),
    ite_eq_right (by omega : μ i ≠ μ j)]

private theorem coeff_birkhoffGuenther_entry (μ : ι → ℤ) {i j : ι} (h : μ i < μ j)
    (a : Fin (μ j - μ i).toNat → 𝕜) (ℓ : ℤ) :
    (laurentSeries 0 (∑ r : Fin (μ j - μ i).toNat,
        a r • coordinate (0 : 𝕜) ^ ((r : ℤ) - μ j))).coeff ℓ =
      if _ : -μ j ≤ ℓ ∧ ℓ < -μ i then a ⟨(ℓ + μ j).toNat, by omega⟩ else 0 := by
  simp only [map_sum, HahnSeries.coeff_sum, coeff_laurentSeries_smul, map_zpow₀,
    laurentSeries_coordinate, ← RatFunc.single_zpow, HahnSeries.coeff_single]
  split_ifs with hℓ
  · let r : Fin (μ j - μ i).toNat := ⟨(ℓ + μ j).toNat, by omega⟩
    rw [Finset.sum_eq_single r]
    · split_ifs
      · exact mul_one _
      · exfalso; dsimp [r] at *; omega
    · intro s _ hsr
      split_ifs with hs
      · exact absurd (Fin.ext (by dsimp [r]; omega)) hsr
      · exact mul_zero _
    · simp
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · exfalso; omega
    · exact mul_zero _

/-- Every matrix constructed by `birkhoffGuentherMatrix` is in Birkhoff–Guenther normal form. -/
theorem isBirkhoffGuenther_birkhoffGuentherMatrix (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) :
    IsBirkhoffGuenther μ C (birkhoffGuentherMatrix μ C u) :=
  ⟨fun i j hij ↦ birkhoffGuentherMatrix_apply_of_gt μ C u hij,
    fun i j hij ↦ birkhoffGuentherMatrix_apply_of_eq μ C u hij,
    fun i j hij ℓ hℓ ↦ by
      rw [birkhoffGuentherMatrix_apply_of_lt μ C u hij, coeff_birkhoffGuenther_entry μ hij,
        dite_eq_right hℓ]⟩

/-- The Birkhoff–Guenther matrices with fixed graded part `(μ, C)` are in canonical bijection with
the affine coordinate space `BirkhoffGuentherParam μ 𝕜`. -/
def birkhoffGuentherEquiv (μ : ι → ℤ) (C : Matrix ι ι 𝕜) :
    BirkhoffGuentherParam μ 𝕜 ≃ {A : Matrix ι ι K // IsBirkhoffGuenther μ C A} where
  toFun u := ⟨birkhoffGuentherMatrix μ C u, isBirkhoffGuenther_birkhoffGuentherMatrix μ C u⟩
  invFun A i j r := (laurentSeries 0 (A.val i j)).coeff ((r : ℤ) - μ j)
  left_inv u := by
    funext i j r
    dsimp only
    have hr := r.isLt
    have h : μ i < μ j := by omega
    rw [birkhoffGuentherMatrix_apply_of_lt μ C u h, coeff_birkhoffGuenther_entry μ h,
      dite_eq_left (by omega)]
    congr 1; ext; dsimp only; omega
  right_inv A := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    dsimp only
    rcases lt_trichotomy (μ i) (μ j) with hlt | heq | hgt
    · rw [birkhoffGuentherMatrix_apply_of_lt μ C _ hlt]
      apply laurentSeries_injective; ext ℓ
      rw [coeff_birkhoffGuenther_entry μ hlt]
      split_ifs with hℓ
      · dsimp only; congr 2; omega
      · exact (A.property.coeff_laurentSeries_eq_zero hlt hℓ).symm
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

/-- The vector-space dimension of the Birkhoff–Guenther parameter space is `∑ i j, (μ j - μ i)₊`. -/
theorem finrank_birkhoffGuentherParam [Fintype ι] (μ : ι → ℤ) :
    Module.finrank 𝕜 (BirkhoffGuentherParam μ 𝕜) = ∑ i : ι, ∑ j : ι, (μ j - μ i).toNat := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]

/-- Grouped by distinct slopes, the Birkhoff–Guenther dimension is
`∑_{m < n} r_m r_n (n - m)`. -/
theorem finrank_birkhoffGuentherParam_eq_sum_slopes [Fintype ι] (μ : ι → ℤ) :
    Module.finrank 𝕜 (BirkhoffGuentherParam μ 𝕜) =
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
      simp [show (n - m).toNat = 0 by omega]

end Coordinates

end TauCeti.meromorphicGerms
