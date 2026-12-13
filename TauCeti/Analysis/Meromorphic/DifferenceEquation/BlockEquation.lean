/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.LinearAlgebra.Matrix.Resonance
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Single-block holomorphic q-difference solver on `ℂˣ`

For `q : ℂˣ` and square matrices `A` and `B`, this file solves the single-block holomorphic
`q`-difference equation `X(q * z) * B - A * X(z) = Y(z)` on `ℂˣ`:

* `TauCeti.eqOn_of_differentiableOn_rescale_mul_sub_mul_eq`: under the nonresonance condition
  `∀ α ∈ σ(A), ∀ β ∈ σ(B), ∀ k : ℤ, q^k * β ≠ α`, any two holomorphic solutions on `ℂˣ` with the
  same holomorphic right-hand side coincide on `ℂˣ`.
* `TauCeti.exists_differentiableOn_rescale_mul_sub_mul_eq`: when `‖q‖ < 1`, `A` and `B` are
  invertible, nonresonance holds, and `Y` is holomorphic on `ℂˣ`, there exists a holomorphic
  solution `X` on `ℂˣ`.

The proof expands `Y` in a bilateral Laurent series on `ℂˣ`, transports the `k`-th Laurent
coefficient operator `-Matrix.sylvesterMap A ((q : ℂ)^k • B)` to `(m → n → ℂ) →L[ℂ] (m → n → ℂ)`
via `Matrix.ofLinearEquiv`, and bounds its operator-norm inverse uniformly as `k → +∞` and as
`k → -∞`.

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Metric Set Topology

namespace TauCeti

section NormedOperator

private noncomputable def matrixEndToCLM (m n : Type*) [Fintype m] [Fintype n] :
    (Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) ≃ₐ[ℂ] ((m → n → ℂ) →L[ℂ] (m → n → ℂ)) :=
  ((Matrix.ofLinearEquiv ℂ).symm.conjAlgEquiv ℂ).trans
    (Module.End.toContinuousLinearMap (m → n → ℂ))

private theorem matrixEndToCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (X : m → n → ℂ) :
    matrixEndToCLM m n T X = (Matrix.ofLinearEquiv ℂ).symm (T (Matrix.of X)) :=
  rfl

private theorem bijective_matrixEndToCLM_iff {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) :
    Function.Bijective (matrixEndToCLM m n T) ↔ Function.Bijective T := by
  have hfun : (matrixEndToCLM m n T : (m → n → ℂ) → (m → n → ℂ)) =
      (Matrix.ofLinearEquiv ℂ).symm ∘ T ∘ Matrix.ofLinearEquiv ℂ :=
    funext (matrixEndToCLM_apply T)
  rw [hfun, (Matrix.ofLinearEquiv ℂ).symm.bijective.of_comp_iff' _,
    (Matrix.ofLinearEquiv ℂ).bijective.of_comp_iff]

private noncomputable abbrev mulLeftCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) : (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  matrixEndToCLM m n (mulLeftLinearMap n ℂ A)

private noncomputable abbrev mulRightCLM {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix n n ℂ) : (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  matrixEndToCLM m n (mulRightLinearMap m ℂ B)

private noncomputable abbrev blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) :
    (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  matrixEndToCLM m n (-Matrix.sylvesterMap A ((q : ℂ) ^ k • B))

private theorem blockCoeffCLM_eq {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) :
    blockCoeffCLM q A B k = (q : ℂ) ^ k • mulRightCLM (m := m) B - mulLeftCLM (n := n) A := by
  ext X i j
  simp [blockCoeffCLM, mulRightCLM, mulLeftCLM, matrixEndToCLM_apply, Matrix.mul_smul, smul_eq_mul]

private theorem isUnit_mulLeftCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsUnit A) : IsUnit (mulLeftCLM (n := n) A) :=
  (isUnit_iff_exists.mpr ⟨mulLeftLinearMap n ℂ (hA.unit⁻¹ : (Matrix m m ℂ)ˣ),
    by ext X; simp only [mul_apply_eq_comp, mulLeftLinearMap_apply, ← Matrix.mul_assoc,
      hA.mul_val_inv, Matrix.one_mul, one_apply_eq_self],
    by ext X; simp only [mul_apply_eq_comp, mulLeftLinearMap_apply, ← Matrix.mul_assoc,
      hA.val_inv_mul, Matrix.one_mul, one_apply_eq_self]⟩).map (matrixEndToCLM m n)

private theorem isUnit_mulRightCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B) : IsUnit (mulRightCLM (m := m) B) :=
  (isUnit_iff_exists.mpr ⟨mulRightLinearMap m ℂ (hB.unit⁻¹ : (Matrix n n ℂ)ˣ),
    by ext X; simp only [mul_apply_eq_comp, mulRightLinearMap_apply, Matrix.mul_assoc,
      hB.val_inv_mul, Matrix.mul_one, one_apply_eq_self],
    by ext X; simp only [mul_apply_eq_comp, mulRightLinearMap_apply, Matrix.mul_assoc,
      hB.mul_val_inv, Matrix.mul_one, one_apply_eq_self]⟩).map (matrixEndToCLM m n)

private theorem bddAbove_norm_inverse_blockCoeffCLM_nat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {A : Matrix m m ℂ} (hA : IsUnit A)
    (B : Matrix n n ℂ) :
    BddAbove (Set.range fun k : ℕ ↦ ‖Ring.inverse (blockCoeffCLM q A B (k : ℤ))‖) := by
  let L := -(mulLeftCLM (n := n) A)
  have hL : IsUnit L := (isUnit_mulLeftCLM hA).neg
  have hpow : Tendsto (fun k : ℕ ↦ (q : ℂ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hL0 : ((0 : ℂ) • mulRightCLM (m := m) B - mulLeftCLM (n := n) A) = L := by
    ext X; simp [L]
  have hlim : Tendsto (fun k : ℕ ↦ blockCoeffCLM q A B (k : ℤ)) atTop (𝓝 (hL.unit : _)) := by
    rw [IsUnit.unit_spec, ← hL0]
    simpa only [blockCoeffCLM_eq, zpow_natCast] using
      (hpow.smul_const (mulRightCLM (m := m) B)).sub_const (mulLeftCLM (n := n) A)
  exact ((NormedRing.inverse_continuousAt hL.unit).tendsto.comp hlim).norm.bddAbove_range

private theorem exists_norm_inverse_blockCoeffCLM_neg_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (A : Matrix m m ℂ)
    {B : Matrix n n ℂ} (hB : IsUnit B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      ‖Ring.inverse (blockCoeffCLM q A B (-(j : ℤ)))‖ ≤ M * ‖(q : ℂ)‖ ^ j := by
  let R := mulRightCLM (m := m) B
  have hR : IsUnit R := isUnit_mulRightCLM hB
  let T (j : ℕ) := R - (q : ℂ) ^ j • mulLeftCLM (n := n) A
  have hpow : Tendsto (fun j : ℕ ↦ (q : ℂ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hR0 : R - (0 : ℂ) • mulLeftCLM (n := n) A = R := by
    ext X; simp
  have hlim : Tendsto T atTop (𝓝 (hR.unit : _)) := by
    rw [IsUnit.unit_spec, ← hR0]
    exact Tendsto.const_sub R (hpow.smul_const (mulLeftCLM (n := n) A))
  obtain ⟨M0, hM0⟩ :=
    ((NormedRing.inverse_continuousAt hR.unit).tendsto.comp hlim).norm.bddAbove_range
  refine ⟨max M0 0, le_max_right _ _, fun j ↦ ?_⟩
  have hEq : blockCoeffCLM q A B (-(j : ℤ)) = (q : ℂ) ^ (-(j : ℤ)) • T j := by
    have hqpow : (q : ℂ) ^ j ≠ 0 := pow_ne_zero j (Units.ne_zero q)
    simp only [blockCoeffCLM_eq, T, R, smul_sub, smul_smul, _root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ hqpow, one_smul]
  rw [hEq, ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.inverse_smul,
    ← ContinuousLinearMap.ringInverse_eq_inverse]
  simp only [norm_smul, _root_.zpow_neg, zpow_natCast, inv_inv, norm_pow]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM0 ⟨j, rfl⟩).trans (le_max_left _ _)) (by positivity)

private theorem exists_bound_ringInverse_blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {A : Matrix m m ℂ} (hA : IsUnit A) {B : Matrix n n ℂ} (hB : IsUnit B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, ‖Ring.inverse (blockCoeffCLM q A B k)‖ ≤ M := by
  obtain ⟨Mpos, hMpos⟩ := bddAbove_norm_inverse_blockCoeffCLM_nat hq hA B
  obtain ⟨Mneg, hMneg0, hMneg⟩ := exists_norm_inverse_blockCoeffCLM_neg_le hq A hB
  refine ⟨max (max Mpos 0) Mneg, le_trans hMneg0 (le_max_right _ _), fun k ↦ ?_⟩
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · exact (hMpos ⟨j, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hMneg j).trans
      ((mul_le_of_le_one_right hMneg0 (pow_le_one₀ (norm_nonneg _) hq.le)).trans (le_max_right _ _))

private theorem hasLaurentSeries_rescale_mul_sub_mul {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (X : ℂ → (m → n → ℂ))
    (a : ℤ → (m → n → ℂ)) (hX : HasLaurentSeriesOnAnnulus X a 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus
      (fun z i j ↦ (Matrix.of (X ((q : ℂ) * z)) * B - A * Matrix.of (X z)) i j)
      (fun k ↦ blockCoeffCLM q A B k (a k)) 0 0 ⊤ := by
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ ?_
  have hz0 : z ≠ 0 := by simpa using hz
  have hqz : (q : ℂ) * z ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 := by
    simp [Units.ne_zero q, hz0]
  have hz' : z ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 := by
    simp [hz0]
  have hR := (hX.hasSum hqz).map (mulRightCLM (m := m) B) (mulRightCLM B).continuous
  have hL := (hX.hasSum hz').map (mulLeftCLM (n := n) A) (mulLeftCLM A).continuous
  refine (hR.sub hL).congr_fun fun k ↦ ?_
  simp [blockCoeffCLM_eq, mul_zpow, smul_sub, smul_smul, mul_comm ((q : ℂ) ^ k)]

private theorem bijective_blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, (q : ℂ) ^ k * β ≠ α) :
    Function.Bijective (blockCoeffCLM q A B k) := by
  rw [blockCoeffCLM, bijective_matrixEndToCLM_iff]
  simpa only [Units.val_zpow_eq_zpow_val] using
    (Matrix.bijective_neg_sylvesterMap_smul_iff (q ^ k) A B).mpr
      (by simpa only [Units.val_zpow_eq_zpow_val] using hspec)

private theorem hasLaurentSeriesOnAnnulus_of_differentiableOn_entries {m n : Type*}
    [Fintype m] [Fintype n] {F : ℂ → (m → n → ℂ)}
    (hF : ∀ a b, DifferentiableOn ℂ (fun z ↦ F z a b) {0}ᶜ) :
    HasLaurentSeriesOnAnnulus F (circleLaurentCoeff F 0 1) 0 0 ⊤ := by
  have hdiff : DifferentiableOn ℂ F (eball (0 : ℂ) ⊤ \ closedBall 0 0) := by
    rw [eball_top, closedBall_zero, ← compl_eq_univ_sdiff]
    exact differentiableOn_pi.mpr fun a ↦ differentiableOn_pi.mpr fun b ↦ hF a b
  exact hdiff.hasLaurentSeriesOnAnnulus le_rfl zero_lt_one (by simp)

end NormedOperator

/-- Uniqueness of holomorphic solutions on `ℂˣ` to `X(q * z) * B - A * X(z) = Y(z)` under
nonresonance. -/
theorem eqOn_of_differentiableOn_rescale_mul_sub_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, ∀ k : ℤ, (q : ℂ) ^ k * β ≠ α)
    {X₁ X₂ Y : ℂ → Matrix m n ℂ}
    (hX₁ : ∀ a b, DifferentiableOn ℂ (fun z ↦ X₁ z a b) {0}ᶜ)
    (hX₂ : ∀ a b, DifferentiableOn ℂ (fun z ↦ X₂ z a b) {0}ᶜ)
    (h₁ : ∀ z ≠ 0, X₁ (q * z) * B - A * X₁ z = Y z)
    (h₂ : ∀ z ≠ 0, X₂ (q * z) * B - A * X₂ z = Y z) :
    Set.EqOn X₁ X₂ {0}ᶜ := by
  let Z : ℂ → (m → n → ℂ) := fun z i j ↦ X₁ z i j - X₂ z i j
  have hZ_mat (w : ℂ) : Matrix.of (Z w) = X₁ w - X₂ w := Matrix.ext fun _ _ ↦ rfl
  have hZ := hasLaurentSeriesOnAnnulus_of_differentiableOn_entries (F := Z)
    fun a b ↦ (hX₁ a b).sub (hX₂ a b)
  have hL := hasLaurentSeries_rescale_mul_sub_mul q A B Z (circleLaurentCoeff Z 0 1) hZ
  have hzero : HasLaurentSeriesOnAnnulus (fun _ ↦ (0 : m → n → ℂ)) (fun _ ↦ 0) 0 0 ⊤ :=
    hasLaurentSeriesOnAnnulus_of_hasSum fun _ _ ↦ by simp
  have hL0 : HasLaurentSeriesOnAnnulus
      (fun z i j ↦ (Matrix.of (Z ((q : ℂ) * z)) * B - A * Matrix.of (Z z)) i j)
      (fun _ ↦ 0) 0 0 ⊤ := hzero.congr fun z hz ↦ by
    have hz0 : z ≠ 0 := by simpa using hz
    ext i j
    have heq := congrArg (fun M : Matrix m n ℂ ↦ M i j)
      (sub_eq_zero.mpr ((h₁ z hz0).trans (h₂ z hz0).symm))
    rw [hZ_mat, hZ_mat, Matrix.sub_mul, Matrix.mul_sub]
    simpa [sub_sub_sub_comm] using heq.symm
  have hcoeff := hL.coeff_unique hL0
  intro z hz
  have hsum := hZ.hasSum (by simpa using hz)
  have hcoeff0 (k : ℤ) : circleLaurentCoeff Z 0 1 k = 0 := by
    have hop : blockCoeffCLM q A B k (circleLaurentCoeff Z 0 1 k) = 0 := congrFun hcoeff k
    have hbij := bijective_blockCoeffCLM q A B k fun α hα β hβ ↦ hspec α hα β hβ k
    exact hbij.1 (hop.trans (map_zero _).symm)
  simp_rw [hcoeff0, smul_zero] at hsum
  exact sub_eq_zero.mp (Matrix.ext fun i j ↦ (congr_fun₂ (hsum.unique hasSum_zero).symm i j).symm)

/-- Existence of a holomorphic solution on `ℂˣ` to `X(q * z) * B - A * X(z) = Y(z)` when
`‖q‖ < 1`, `A` and `B` are invertible, nonresonance holds, and `Y` is holomorphic on `ℂˣ`. -/
theorem exists_differentiableOn_rescale_mul_sub_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {A : Matrix m m ℂ} (hA : IsUnit A) {B : Matrix n n ℂ} (hB : IsUnit B)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, ∀ k : ℤ, (q : ℂ) ^ k * β ≠ α)
    {Y : ℂ → Matrix m n ℂ} (hY : ∀ a b, DifferentiableOn ℂ (fun z ↦ Y z a b) {0}ᶜ) :
    ∃ X : ℂ → Matrix m n ℂ,
      (∀ a b, DifferentiableOn ℂ (fun z ↦ X z a b) {0}ᶜ) ∧
      ∀ z ≠ 0, X (q * z) * B - A * X z = Y z := by
  let Yf : ℂ → (m → n → ℂ) := fun z i j ↦ Y z i j
  have hYL := hasLaurentSeriesOnAnnulus_of_differentiableOn_entries hY
  let y := circleLaurentCoeff Yf 0 1
  let x (k : ℤ) : (m → n → ℂ) := Ring.inverse (blockCoeffCLM q A B k) (y k)
  obtain ⟨M, _, hM⟩ := exists_bound_ringInverse_blockCoeffCLM (m := m) (n := n) hq hA hB
  let X (z : ℂ) : (m → n → ℂ) := ∑' k : ℤ, z ^ k • x k
  have hX_sum {z : ℂ} (hz : z ≠ 0) : HasSum (fun k : ℤ ↦ z ^ k • x k) (X z) := by
    have hnorm : Summable fun k : ℤ ↦ ‖y k‖ * ‖z‖ ^ k := by
      simpa using hYL.summable_norm_mul_zpow (ρ := ‖z‖) (norm_pos_iff.mpr hz) (by simp)
    refine Summable.hasSum <| Summable.of_norm_bounded (hnorm.mul_left M) fun k ↦ ?_
    rw [norm_smul, norm_zpow]
    calc
      ‖z‖ ^ k * ‖x k‖ ≤ ‖z‖ ^ k * (‖Ring.inverse (blockCoeffCLM q A B k)‖ * ‖y k‖) :=
        mul_le_mul_of_nonneg_left ((Ring.inverse (blockCoeffCLM q A B k)).le_opNorm (y k))
          (by positivity)
      _ ≤ ‖z‖ ^ k * (M * ‖y k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
          (by positivity)
      _ = M * (‖y k‖ * ‖z‖ ^ k) := by ring
  have hXL : HasLaurentSeriesOnAnnulus X x 0 0 ⊤ :=
    hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ by simpa only [sub_zero] using hX_sum hz
  have hXL_diff : DifferentiableOn ℂ X {0}ᶜ := by
    simpa only [eball_top, closedBall_zero, ← compl_eq_univ_sdiff] using hXL.differentiableOn
  refine ⟨fun z ↦ Matrix.of (X z),
    fun a b ↦ differentiableOn_pi.mp (differentiableOn_pi.mp hXL_diff a) b, fun z hz ↦ ?_⟩
  have hL := hasLaurentSeries_rescale_mul_sub_mul q A B X x hXL
  have hop_eq (k : ℤ) : blockCoeffCLM q A B k (x k) = y k := by
    have hbij := bijective_blockCoeffCLM q A B k fun α hα β hβ ↦ hspec α hα β hβ k
    exact DFunLike.congr_fun
      (Ring.mul_inverse_cancel _ (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)) (y k)
  have h1 := hL.hasSum (by simpa using hz)
  have h2 := hYL.hasSum (by simpa using hz)
  simp only [hop_eq] at h1
  ext i j
  exact congr_fun₂ (h1.unique h2) i j

end TauCeti
