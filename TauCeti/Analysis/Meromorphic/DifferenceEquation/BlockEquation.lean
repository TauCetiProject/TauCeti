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
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.LinearAlgebra.Matrix.Resonance
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.Matrix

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
* `TauCeti.eqOn_zero_of_differentiableOn_rescale_mul_eq_zpow_smul`: when `‖q‖ ≤ 1`, `A` is
  invertible, and `d > 0`, any holomorphic solution on `ℂˣ` to `X(q * z) * B = z ^ d • (A * X z)`
  vanishes identically on `ℂˣ`.

The proof expands `Y` in a bilateral Laurent series on `ℂˣ`, represents the `k`-th Laurent
coefficient operator `X ↦ q^k X B - A X` on `(m → n → ℂ) →L[ℂ] (m → n → ℂ)` via
`Matrix.mulLeftCLM` and `Matrix.mulRightCLM`, and bounds its operator-norm inverse uniformly as
`k → +∞` and as `k → -∞`.

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Metric Set Topology

namespace TauCeti

section NormedOperator

private noncomputable abbrev blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) :
    (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  (q : ℂ) ^ k • B.mulRightCLM m - A.mulLeftCLM n

private theorem bddAbove_norm_inverse_blockCoeffCLM_nat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {A : Matrix m m ℂ} (hA : IsUnit A)
    (B : Matrix n n ℂ) :
    BddAbove (Set.range fun k : ℕ ↦ ‖Ring.inverse (blockCoeffCLM q A B (k : ℤ))‖) := by
  let L := -(A.mulLeftCLM n)
  have hL : IsUnit L := (Matrix.isUnit_mulLeftCLM hA n).neg
  have hpow : Tendsto (fun k : ℕ ↦ (q : ℂ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hL0 : ((0 : ℂ) • B.mulRightCLM m - A.mulLeftCLM n) = L := by
    ext X; simp [L]
  have hlim : Tendsto (fun k : ℕ ↦ blockCoeffCLM q A B (k : ℤ)) atTop (𝓝 (hL.unit : _)) := by
    rw [IsUnit.unit_spec, ← hL0]
    simpa only [blockCoeffCLM, zpow_natCast] using
      (hpow.smul_const (B.mulRightCLM m)).sub_const (A.mulLeftCLM n)
  exact ((NormedRing.inverse_continuousAt hL.unit).tendsto.comp hlim).norm.bddAbove_range

private theorem exists_norm_inverse_blockCoeffCLM_neg_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (A : Matrix m m ℂ)
    {B : Matrix n n ℂ} (hB : IsUnit B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      ‖Ring.inverse (blockCoeffCLM q A B (-(j : ℤ)))‖ ≤ M * ‖(q : ℂ)‖ ^ j := by
  let R := B.mulRightCLM m
  have hR : IsUnit R := Matrix.isUnit_mulRightCLM hB m
  let T (j : ℕ) := R - (q : ℂ) ^ j • A.mulLeftCLM n
  have hpow : Tendsto (fun j : ℕ ↦ (q : ℂ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hR0 : R - (0 : ℂ) • A.mulLeftCLM n = R := by
    ext X; simp
  have hlim : Tendsto T atTop (𝓝 (hR.unit : _)) := by
    rw [IsUnit.unit_spec, ← hR0]
    exact Tendsto.const_sub R (hpow.smul_const (A.mulLeftCLM n))
  obtain ⟨M0, hM0⟩ :=
    ((NormedRing.inverse_continuousAt hR.unit).tendsto.comp hlim).norm.bddAbove_range
  refine ⟨max M0 0, le_max_right _ _, fun j ↦ ?_⟩
  have hEq : blockCoeffCLM q A B (-(j : ℤ)) = (q : ℂ) ^ (-(j : ℤ)) • T j := by
    have hqpow : (q : ℂ) ^ j ≠ 0 := pow_ne_zero j (Units.ne_zero q)
    simp only [blockCoeffCLM, T, R, smul_sub, smul_smul, _root_.zpow_neg, zpow_natCast,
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

private theorem hasLaurentSeries_tsum_ringInverse_blockCoeffCLM {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {A : Matrix m m ℂ} (hA : IsUnit A) {B : Matrix n n ℂ} (hB : IsUnit B)
    {Y : ℂ → (m → n → ℂ)} {y : ℤ → (m → n → ℂ)} (hY : HasLaurentSeriesOnAnnulus Y y 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus
      (fun z ↦ ∑' k : ℤ, z ^ k • Ring.inverse (blockCoeffCLM q A B k) (y k))
      (fun k ↦ Ring.inverse (blockCoeffCLM q A B k) (y k)) 0 0 ⊤ := by
  obtain ⟨M, _, hM⟩ := exists_bound_ringInverse_blockCoeffCLM (m := m) (n := n) hq hA hB
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ ?_
  have hnorm : Summable fun k : ℤ ↦ ‖y k‖ * ‖z‖ ^ k := by
    simpa using hY.summable_norm_mul_zpow (ρ := ‖z‖) (norm_pos_iff.mpr hz) (by simp)
  simpa only [sub_zero] using (Summable.of_norm_bounded (hnorm.mul_left M) fun k ↦ by
    rw [norm_smul, norm_zpow]
    calc
      ‖z‖ ^ k * ‖Ring.inverse (blockCoeffCLM q A B k) (y k)‖
          ≤ ‖z‖ ^ k * (‖Ring.inverse (blockCoeffCLM q A B k)‖ * ‖y k‖) :=
        mul_le_mul_of_nonneg_left ((Ring.inverse (blockCoeffCLM q A B k)).le_opNorm (y k))
          (by positivity)
      _ ≤ ‖z‖ ^ k * (M * ‖y k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
          (by positivity)
      _ = M * (‖y k‖ * ‖z‖ ^ k) := by ring).hasSum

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
  have hR := (hX.hasSum hqz).map (B.mulRightCLM m) (B.mulRightCLM m).continuous
  have hL := (hX.hasSum hz').map (A.mulLeftCLM n) (A.mulLeftCLM n).continuous
  have hsub : B.mulRightCLM m (X ((q : ℂ) * z)) - A.mulLeftCLM n (X z) =
      fun i j ↦ (Matrix.of (X ((q : ℂ) * z)) * B - A * Matrix.of (X z)) i j := by
    ext i j
    simp
  rw [← hsub]
  refine (hR.sub hL).congr_fun fun k ↦ ?_
  simp [blockCoeffCLM, mul_zpow, smul_sub, smul_smul, mul_comm ((q : ℂ) ^ k)]

private theorem bijective_blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, (q : ℂ) ^ k * β ≠ α) :
    Function.Bijective (blockCoeffCLM q A B k) := by
  have hfun : ⇑(blockCoeffCLM q A B k) =
      ⇑(Matrix.ofLinearEquiv ℂ).symm ∘ ⇑(-Matrix.sylvesterMap A ((q : ℂ) ^ k • B)) ∘
        ⇑(Matrix.ofLinearEquiv ℂ) := by
    ext X i j
    simp [blockCoeffCLM, Matrix.mul_smul, smul_eq_mul]
  rw [hfun, (Matrix.ofLinearEquiv ℂ).symm.bijective.of_comp_iff' _,
    (Matrix.ofLinearEquiv ℂ).bijective.of_comp_iff]
  simpa only [Units.val_zpow_eq_zpow_val] using
    (Matrix.bijective_neg_sylvesterMap_smul_iff (q ^ k) A B).mpr
      (by simpa only [Units.val_zpow_eq_zpow_val] using hspec)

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
  have hZ_diff : DifferentiableOn ℂ Z {0}ᶜ :=
    differentiableOn_pi.mpr fun a ↦ differentiableOn_pi.mpr fun b ↦ (hX₁ a b).sub (hX₂ a b)
  have hZ := hZ_diff.hasLaurentSeriesOnAnnulus_compl_singleton (ρ := 1) zero_lt_one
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
  have hYf_diff : DifferentiableOn ℂ Yf {0}ᶜ :=
    differentiableOn_pi.mpr fun a ↦ differentiableOn_pi.mpr fun b ↦ hY a b
  have hYL := hYf_diff.hasLaurentSeriesOnAnnulus_compl_singleton (ρ := 1) zero_lt_one
  let y := circleLaurentCoeff Yf 0 1
  let x (k : ℤ) : (m → n → ℂ) := Ring.inverse (blockCoeffCLM q A B k) (y k)
  let X (z : ℂ) : (m → n → ℂ) := ∑' k : ℤ, z ^ k • x k
  have hXL : HasLaurentSeriesOnAnnulus X x 0 0 ⊤ :=
    hasLaurentSeries_tsum_ringInverse_blockCoeffCLM (m := m) (n := n) hq hA hB hYL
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

/-! ### Vanishing for positive slope gaps -/

private theorem hasLaurentSeries_rescale_mulRight {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (B : Matrix n n ℂ) (X : ℂ → (m → n → ℂ)) (a : ℤ → (m → n → ℂ))
    (hX : HasLaurentSeriesOnAnnulus X a 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus (fun z i j ↦ (Matrix.of (X ((q : ℂ) * z)) * B) i j)
      (fun k ↦ (q : ℂ) ^ k • B.mulRightCLM m (a k)) 0 0 ⊤ := by
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ ?_
  have hz0 : z ≠ 0 := by simpa using hz
  have hqz : (q : ℂ) * z ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 := by
    simp [Units.ne_zero q, hz0]
  have hR := (hX.hasSum hqz).map (B.mulRightCLM m) (B.mulRightCLM m).continuous
  have heq : B.mulRightCLM m (X ((q : ℂ) * z)) =
      fun i j ↦ (Matrix.of (X ((q : ℂ) * z)) * B) i j := by
    ext i j; simp
  rw [← heq]
  exact hR.congr_fun fun k ↦ by simp [mul_zpow, smul_smul, mul_comm ((q : ℂ) ^ k)]

private theorem hasLaurentSeries_pow_smul_mulLeft {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (d : ℕ) (X : ℂ → (m → n → ℂ)) (a : ℤ → (m → n → ℂ))
    (hX : HasLaurentSeriesOnAnnulus X a 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus (fun z i j ↦ (z ^ d • (A * Matrix.of (X z))) i j)
      (fun k ↦ A.mulLeftCLM n (a (k - d))) 0 0 ⊤ := by
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ ?_
  have hz0 : z ≠ 0 := by simpa using hz
  have hz' : z ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 := by simp [hz0]
  have hL := ((hX.hasSum hz').map (A.mulLeftCLM n) (A.mulLeftCLM n).continuous).const_smul (z ^ d)
  have heq : z ^ d • A.mulLeftCLM n (X z) =
      fun i j ↦ (z ^ d • (A * Matrix.of (X z))) i j := by
    ext i j; simp
  rw [← heq]
  refine ((Equiv.subRight (d : ℤ)).hasSum_iff.mpr hL).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, sub_zero, map_smul, smul_smul]
  congr 2
  rw [← zpow_natCast z d, ← zpow_add₀ hz0, add_sub_cancel]

private theorem eq_zero_of_zpow_mul_rec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ ≤ 1) {T : E →L[ℂ] E} {d : ℕ} (hd : 0 < d) {a : ℤ → E}
    (hsum_all : ∀ r : ℝ, 0 < r → Summable fun j : ℤ ↦ ‖a j‖ * r ^ j)
    (hrec : ∀ k : ℤ, a k = (q : ℂ) ^ (k + d) • T (a (k + d))) : ∀ k : ℤ, a k = 0 := by
  have hbound (k : ℤ) (hk : 0 ≤ k) (N : ℕ) : ‖a k‖ ≤ ‖T‖ ^ N * ‖a (k + N * d)‖ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hqp : ‖(q : ℂ)‖ ^ (k + N * d + d) ≤ 1 := by
        rw [show k + (N : ℤ) * d + d = ((k + N * d + d).toNat : ℤ) from
          (Int.toNat_of_nonneg (by positivity)).symm, zpow_natCast]
        exact pow_le_one₀ (norm_nonneg _) hq
      calc ‖a k‖ ≤ ‖T‖ ^ N * ‖a (k + N * d)‖ := ih
        _ = ‖T‖ ^ N * (‖(q : ℂ)‖ ^ (k + N * d + d) * ‖T (a (k + N * d + d))‖) := by
          rw [hrec (k + N * d), norm_smul, norm_zpow]
        _ ≤ ‖T‖ ^ N * (1 * (‖T‖ * ‖a (k + N * d + d)‖)) := by gcongr; exact T.le_opNorm _
        _ = ‖T‖ ^ (N + 1) * ‖a (k + (N + 1 : ℕ) * d)‖ := by push_cast; ring_nf
  have hzero_nonneg (k : ℤ) (hk : 0 ≤ k) : a k = 0 := by
    let r : ℝ := ‖T‖ + 2
    have hr1 : 1 < r := by dsimp [r]; linarith [norm_nonneg T]
    have hsum := hsum_all r (by positivity)
    let M : ℝ := ∑' j : ℤ, ‖a j‖ * r ^ j
    have hle (N : ℕ) : ‖a k‖ ≤ (‖T‖ / r ^ d) ^ N * (r ^ (-k) * M) := by
      have haN : ‖a (k + N * d)‖ ≤ M * r ^ (-(k + N * d)) := by
        rw [_root_.zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hsum.le_tsum (k + N * d) fun _ _ ↦ by positivity
      calc ‖a k‖ ≤ ‖T‖ ^ N * (M * r ^ (-(k + N * d))) := (hbound k hk N).trans (by gcongr)
        _ = (‖T‖ / r ^ d) ^ N * (r ^ (-k) * M) := by
          rw [div_pow, ← pow_mul, ← zpow_natCast r (d * N),
            show -(k + (N : ℤ) * (d : ℤ)) = -k + -((d * N : ℕ) : ℤ) by push_cast; ring,
            zpow_add₀ (by positivity), _root_.zpow_neg r ((d * N : ℕ) : ℤ), _root_.zpow_neg r k]
          ring
    have hratio : ‖T‖ / r ^ d < 1 := (div_lt_one (by positivity)).2 <|
      calc ‖T‖ < r := by dsimp [r]; linarith
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ d := pow_le_pow_right₀ hr1.le hd
    exact norm_le_zero_iff.mp <| ge_of_tendsto' (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).mul_const (r ^ (-k) * M)) hle
  have hshift (N : ℕ) : ∀ m : ℤ, 0 ≤ m + N * d → a m = 0 := by
    induction N with
    | zero => intro m hm; exact hzero_nonneg m (by simpa using hm)
    | succ N ih =>
      intro m hm; rw [hrec m, ih (m + d) (by push_cast at hm; linarith), map_zero, smul_zero]
  intro k
  exact hshift (-k).toNat k
    (by nlinarith [Int.self_le_toNat (-k), show (1 : ℤ) ≤ d by exact_mod_cast hd])

/-- For `‖q‖ ≤ 1`, invertible `A`, and `d > 0`, every holomorphic matrix solution on `ℂˣ` to
`X(q * z) * B = z ^ d • (A * X z)` vanishes identically on `ℂˣ`. -/
theorem eqOn_zero_of_differentiableOn_rescale_mul_eq_zpow_smul {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] {q : ℂˣ} (hq : ‖(q : ℂ)‖ ≤ 1)
    {A : Matrix m m ℂ} (hA : IsUnit A) (B : Matrix n n ℂ)
    {d : ℕ} (hd : 0 < d) {X : ℂ → Matrix m n ℂ}
    (hX : ∀ a b, DifferentiableOn ℂ (fun z ↦ X z a b) {0}ᶜ)
    (hEq : ∀ z ≠ 0, X ((q : ℂ) * z) * B = z ^ d • (A * X z)) :
    Set.EqOn X 0 {0}ᶜ := by
  let Xf : ℂ → (m → n → ℂ) := fun z i j ↦ X z i j
  have hXf_diff : DifferentiableOn ℂ Xf {0}ᶜ :=
    differentiableOn_pi.mpr fun a ↦ differentiableOn_pi.mpr fun b ↦ hX a b
  have hL := hXf_diff.hasLaurentSeriesOnAnnulus_compl_singleton (ρ := 1) zero_lt_one
  let a := circleLaurentCoeff Xf 0 1
  have hL1 := hasLaurentSeries_rescale_mulRight q B Xf a hL
  have hL2 := (hasLaurentSeries_pow_smul_mulLeft A d Xf a hL).congr fun z hz ↦ by
    have hz0 : z ≠ 0 := by simpa using hz
    ext i j; exact congrArg (fun M : Matrix m n ℂ ↦ M i j) (hEq z hz0).symm
  have hcoeff := hL1.coeff_unique hL2
  let T : (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
    ((↑(hA.unit⁻¹) : Matrix m m ℂ).mulLeftCLM n).comp (B.mulRightCLM m)
  have hrec (k : ℤ) : a k = (q : ℂ) ^ (k + d) • T (a (k + d)) := by
    have hk := congrFun hcoeff (k + d)
    simp only [add_sub_cancel_right] at hk
    have hmul := congrArg ((↑(hA.unit⁻¹) : Matrix m m ℂ).mulLeftCLM n) hk
    have hinv : (↑(hA.unit⁻¹) : Matrix m m ℂ).mulLeftCLM n (A.mulLeftCLM n (a k)) = a k := by
      simp only [Matrix.mulLeftCLM_apply, Equiv.apply_symm_apply, ← Matrix.mul_assoc,
        hA.val_inv_mul, Matrix.one_mul, Equiv.symm_apply_apply]
    rw [hinv, map_smul] at hmul
    exact hmul.symm
  have hzero : ∀ k, a k = 0 :=
    eq_zero_of_zpow_mul_rec hq hd (fun r hr ↦ hL.summable_norm_mul_zpow hr (by simp)) hrec
  intro z hz
  have hsum := hL.hasSum (by simpa using hz)
  have hsum0 : HasSum (fun k : ℤ ↦ (z - 0) ^ k • (0 : m → n → ℂ)) (Xf z) :=
    hsum.congr_fun fun k ↦ by change _ = (z - 0) ^ k • a k; rw [hzero k]
  simp_rw [smul_zero] at hsum0
  ext i j
  exact congr_fun₂ (hsum0.unique hasSum_zero) i j

end TauCeti
