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
public import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Operator.WeightedSequence
import TauCeti.LinearAlgebra.Matrix.Resonance
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.Matrix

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
* `TauCeti.eqOn_zero_and_coeff_eq_zero_of_differentiableOn_rescale_mul_sub_pow_mul`: for
  contracting `q` and invertible `A, B`, the equation with positive gap `d` and a polynomial
  right-hand side of degree less than `d` forces both the solution and the polynomial to vanish.

* `TauCeti.eqOn_zero_of_differentiableOn_rescale_mul_eq_pow_smul`: when `‖q‖ ≤ 1`, `A` is
  invertible, and `d > 0`, any holomorphic solution on `ℂˣ` to `X(q * z) * B = z ^ d • (A * X z)`
  vanishes identically on `ℂˣ`.

The recurrence `a k = q ^ (k + d) • T (a (k + d))` forces every coefficient of a bilateral sequence
to vanish when `d > 0`, `‖q‖ ≤ 1`, and the weights `‖a n‖ * r ^ n` for `n : ℕ` are summable
at some radius `r ≥ max 1 ‖T‖`.
Applying `eq_zero_of_summable_norm_mul_pow_of_backward_recurrence` to Laurent coefficients gives
`eqOn_zero_of_differentiableOn_rescale_mul_eq_pow_smul`.

The solver’s proof expands `Y` in a bilateral Laurent series on `ℂˣ`, represents the `k`-th Laurent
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

private theorem blockCoeffCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) (x : m → n → ℂ) :
    blockCoeffCLM q A B k x = (q : ℂ) ^ k • B.mulRightCLM m x - A.mulLeftCLM n x := rfl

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

/-- Rescaling the argument multiplies the coefficient of order `n` by `q ^ n`.
The factor `z ^ d` on the left multiplication shifts its input to order `n - d`. -/
theorem hasLaurentSeriesOnAnnulus_rescale_mulRight_sub_pow_mulLeft
    {p r : Type*} [Fintype p] [Fintype r] (q : ℂˣ) (d : ℕ) (A : Matrix p p ℂ) (B : Matrix r r ℂ)
    (Xf : ℂ → (p → r → ℂ)) (a : ℤ → (p → r → ℂ)) (hX : HasLaurentSeriesOnAnnulus Xf a 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus
      (fun z ↦ B.mulRightCLM p (Xf ((q : ℂ) * z)) - z ^ d • A.mulLeftCLM r (Xf z))
      (fun n ↦ (q : ℂ) ^ n • B.mulRightCLM p (a n) - A.mulLeftCLM r (a (n - d))) 0 0 ⊤ := by
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ ?_
  have hz0 : z ≠ 0 := by simpa using hz
  have hR : HasSum (fun n ↦ (z - 0) ^ n • (q : ℂ) ^ n • B.mulRightCLM p (a n))
      (B.mulRightCLM p (Xf ((q : ℂ) * z))) :=
    ((hX.hasSum (by simp [q.ne_zero, hz0])).map (B.mulRightCLM p) (B.mulRightCLM p).continuous)
      |>.congr_fun fun n ↦ by
        ext i j; simp only [Function.comp_apply, sub_zero, map_smul, Pi.smul_apply, smul_eq_mul,
          mul_zpow]; ring
  have hL : HasSum (fun n ↦ (z - 0) ^ n • A.mulLeftCLM r (a (n - d)))
      (z ^ d • A.mulLeftCLM r (Xf z)) :=
    ((Equiv.subRight (d : ℤ)).hasSum_iff.mpr
      (((hX.hasSum (by simp [hz0])).map (A.mulLeftCLM r) (A.mulLeftCLM r).continuous).const_smul
        (z ^ d))).congr_fun fun n ↦ by
      ext i j; simp only [Function.comp_apply, Equiv.subRight_apply, sub_zero, map_smul,
        Pi.smul_apply, smul_eq_mul]
      have hpow : z ^ d * z ^ (n - (d : ℤ)) = z ^ n := by
        rw [← zpow_natCast, ← zpow_add₀ hz0, show (d : ℤ) + (n - d) = n by ring]
      linear_combination -(A.mulLeftCLM r (a (n - d)) i j) * hpow
  exact (hR.sub hL).congr_fun fun _ ↦ by simp [smul_sub]

private theorem hasLaurentSeries_rescale_mul_sub_mul
    {m n : Type*} [Fintype m] [Fintype n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    {X : ℂ → (m → n → ℂ)} {a : ℤ → (m → n → ℂ)} (hX : HasLaurentSeriesOnAnnulus X a 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus
      (fun z i j ↦ (Matrix.of (X ((q : ℂ) * z)) * B - A * Matrix.of (X z)) i j)
      (fun k ↦ blockCoeffCLM q A B k (a k)) 0 0 ⊤ := by
  have h := hasLaurentSeriesOnAnnulus_rescale_mulRight_sub_pow_mulLeft q 0 A B X a hX
  simp only [pow_zero, one_smul, Nat.cast_zero, sub_zero, ← blockCoeffCLM_apply] at h
  refine h.congr fun z _ ↦ ?_
  ext i j
  simp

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
  have hL := hasLaurentSeries_rescale_mul_sub_mul q A B hZ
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
  have hcoeff0 (k : ℤ) : circleLaurentCoeff Z 0 1 k = 0 := by
    have hop : blockCoeffCLM q A B k (circleLaurentCoeff Z 0 1 k) = 0 := congrFun hcoeff k
    have hbij := bijective_blockCoeffCLM q A B k fun α hα β hβ ↦ hspec α hα β hβ k
    exact hbij.1 (hop.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Matrix.ext fun i j ↦
    congr_fun₂ (hZ.eqOn_zero hcoeff0 (by simpa using hz)) i j)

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
  have hL := hasLaurentSeries_rescale_mul_sub_mul q A B hXL
  have hop_eq (k : ℤ) : blockCoeffCLM q A B k (x k) = y k := by
    have hbij := bijective_blockCoeffCLM q A B k fun α hα β hβ ↦ hspec α hα β hβ k
    exact DFunLike.congr_fun
      (Ring.mul_inverse_cancel _ (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)) (y k)
  have h1 := hL.hasSum (by simpa using hz)
  have h2 := hYL.hasSum (by simpa using hz)
  simp only [hop_eq] at h1
  ext i j
  simpa [Yf] using congr_fun₂ (h1.unique h2) i j

/-! ### Positive-gap inhomogeneous Laurent rigidity -/

private lemma coeff_eq_zero_of_recurrence {p r : Type*} [Fintype p] [Fintype r]
    [DecidableEq p] [DecidableEq r] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {d : ℕ} (hd : 0 < d)
    {A : Matrix p p ℂ} (hA : IsUnit A) {B : Matrix r r ℂ} (hB : IsUnit B)
    {a : ℤ → (p → r → ℂ)} (ha : Tendsto a cofinite (𝓝 0))
    (hrec : ∀ n : ℤ, ¬ (0 ≤ n ∧ n < (d : ℤ)) →
      (q : ℂ) ^ n • B.mulRightCLM p (a n) = A.mulLeftCLM r (a (n - d))) : ∀ n, a n = 0 := by
  let uL := (Matrix.isUnit_mulLeftCLM hA r).unit
  let invL : (p → r → ℂ) →L[ℂ] (p → r → ℂ) := ↑uL⁻¹
  let uR := (Matrix.isUnit_mulRightCLM hB p).unit
  let invR : (p → r → ℂ) →L[ℂ] (p → r → ℂ) := ↑uR⁻¹
  have hinvL (v) : invL (A.mulLeftCLM r v) = v :=
    ContinuousLinearMap.units_inv_apply_apply uL v
  have hinvR (v) : invR (B.mulRightCLM p v) = v :=
    ContinuousLinearMap.units_inv_apply_apply uR v
  have hbd (c : ℝ) (hc : 0 ≤ c) (T₁ T₂ : (p → r → ℂ) →L[ℂ] (p → r → ℂ)) v :
      c * ‖T₁ (T₂ v)‖ ≤ (c * (‖T₁‖ * ‖T₂‖)) * ‖v‖ := by
    have h1 := (T₁.le_opNorm (T₂ v)).trans
      (mul_le_mul_of_nonneg_left (T₂.le_opNorm v) (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left h1 hc]
  have hpos := eq_zero_of_tendsto_cofinite_of_contracting_step ha (norm_nonneg _) hq
    (by omega : (d : ℤ) ≠ 0)
    (f := fun k : ℕ ↦ (k : ℤ)) (fun k ↦ by push_cast; ring)
    (C := ‖(q : ℂ)‖ ^ d * (‖invL‖ * ‖B.mulRightCLM p‖)) fun k ↦ by
      have he := congrArg invL (hrec ((k : ℤ) + d) (by omega))
      simp only [add_sub_cancel_right, map_smul, hinvL] at he
      rw [← he, norm_smul, norm_zpow, ← Nat.cast_add, zpow_natCast]
      simpa only [pow_add, mul_assoc] using
        hbd (‖(q : ℂ)‖ ^ (k + d)) (by positivity) invL (B.mulRightCLM p) _
  have hneg := eq_zero_of_tendsto_cofinite_of_contracting_step ha (norm_nonneg _) hq
    (by omega : -(d : ℤ) ≠ 0)
    (f := fun k : ℕ ↦ -((k : ℤ) + 1)) (fun k ↦ by push_cast; ring)
    (C := ‖(q : ℂ)‖ * (‖invR‖ * ‖A.mulLeftCLM r‖)) fun k ↦ by
      have he := congrArg (fun v ↦ (q : ℂ) ^ ((k : ℤ) + 1) • invR v)
        (hrec (-((k : ℤ) + 1)) (by omega))
      simp only [map_smul, smul_smul, ← zpow_add₀ q.ne_zero, add_neg_cancel, zpow_zero,
        one_smul, hinvR] at he
      rw [show -((k : ℤ) + 1) - (d : ℤ) = -(((k + d : ℕ) : ℤ) + 1) by push_cast; ring] at he
      rw [he, norm_smul, norm_zpow, ← Nat.cast_add_one, zpow_natCast]
      simpa only [pow_succ, mul_assoc] using
        hbd (‖(q : ℂ)‖ ^ (k + 1)) (by positivity) invR (A.mulLeftCLM r) _
  intro n; rcases le_or_gt 0 n with h0 | h0
  · simpa only [Int.toNat_of_nonneg h0] using hpos n.toNat
  · rw [show n = -((((-n - 1).toNat : ℕ) : ℤ) + 1) by omega]; exact hneg (-n - 1).toNat

/-- For contracting `q`, `d > 0`, and invertible `A, B`, the only holomorphic solution `X` on `ℂˣ`
to `X (q * z) * B - z ^ d • (A * X z) = ∑ k : Fin d, z ^ k • y k` is `X = 0` and `y = 0`. -/
theorem eqOn_zero_and_coeff_eq_zero_of_differentiableOn_rescale_mul_sub_pow_mul
    {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {d : ℕ} (hd : 0 < d)
    {A : Matrix p p ℂ} (hA : IsUnit A) {B : Matrix r r ℂ} (hB : IsUnit B)
    {X : ℂ → Matrix p r ℂ} (hX : ∀ i j, DifferentiableOn ℂ (fun z ↦ X z i j) {0}ᶜ)
    {y : Fin d → Matrix p r ℂ}
    (heq : ∀ z : ℂ, z ≠ 0 →
      X ((q : ℂ) * z) * B - z ^ d • (A * X z) = ∑ k : Fin d, z ^ (k : ℕ) • y k) :
    Set.EqOn X 0 {0}ᶜ ∧ ∀ k : Fin d, y k = 0 := by
  let Xf : ℂ → (p → r → ℂ) := fun z i j ↦ X z i j; let yf k i j := y k i j
  have hXL := (differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ hX i j)
    |>.hasLaurentSeriesOnAnnulus_compl_singleton (ρ := 1) zero_lt_one
  let a := circleLaurentCoeff Xf 0 1
  have hsum : Summable fun k : ℤ ↦ ‖a k‖ := by
    simpa only [_root_.one_zpow, mul_one] using
      hXL.summable_norm_mul_zpow (ρ := 1) zero_lt_one (by simp)
  have hcoeff :=
    (hasLaurentSeriesOnAnnulus_rescale_mulRight_sub_pow_mulLeft q d A B Xf a hXL).coeff_unique
    ((hasLaurentSeriesOnAnnulus_fin_sum_pow_smul yf).congr fun z hz ↦ Matrix.ext fun i j ↦ by
      have hij := congrArg (fun M : Matrix p r ℂ ↦ M i j) (heq z (by simpa using hz))
      have hXeq (w : ℂ) : Matrix.of (Xf w) = X w := Matrix.ext fun _ _ ↦ rfl
      simpa [yf, hXeq, Matrix.sum_apply, Finset.sum_apply] using hij.symm)
  have ha := tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_cofinite_zero
  have ha_zero := coeff_eq_zero_of_recurrence hq hd hA hB ha fun n hnot ↦
    sub_eq_zero.mp <| by simpa only [hnot, ↓reduceDIte] using congrFun hcoeff n
  refine ⟨fun z hz ↦ Matrix.ext fun i j ↦
    congr_fun₂ (hXL.eqOn_zero ha_zero (by simpa using hz)) i j, fun k ↦ ?_⟩
  have hk : 0 ≤ (k : ℤ) ∧ (k : ℤ) < (d : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast k.isLt⟩
  have hc := congrFun hcoeff (k : ℤ)
  simp only [ha_zero, map_zero, smul_zero, sub_self, hk] at hc
  exact Matrix.ext fun i j ↦ congr_fun₂ hc.symm i j

/-! ### Vanishing for positive slope gaps -/

/-- For `‖q‖ ≤ 1`, invertible `A`, and `d > 0`, every holomorphic matrix solution on `ℂˣ` to
`X(q * z) * B = z ^ d • (A * X z)` vanishes identically on `ℂˣ`. -/
theorem eqOn_zero_of_differentiableOn_rescale_mul_eq_pow_smul {m n : Type*} [Fintype m]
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
  have hcoeff :=
    (hasLaurentSeriesOnAnnulus_rescale_mulRight_sub_pow_mulLeft q d A B Xf a hL).coeff_unique
      ((hasLaurentSeriesOnAnnulus_fin_sum_pow_smul (fun _ : Fin d ↦ (0 : m → n → ℂ))).congr
        fun z hz ↦ Matrix.ext fun i j ↦ by
          have hXeq (w : ℂ) : Matrix.of (Xf w) = X w := Matrix.ext fun _ _ ↦ rfl
          simp [hXeq, hEq z (by simpa using hz)])
  let T : (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
    ((↑(hA.unit⁻¹) : Matrix m m ℂ).mulLeftCLM n).comp (B.mulRightCLM m)
  have hrec (k : ℤ) : a k = (q : ℂ) ^ (k + d) • T (a (k + d)) := by
    have hk : (q : ℂ) ^ (k + d) • B.mulRightCLM m (a (k + d)) =
        A.mulLeftCLM n (a k) := by
      apply sub_eq_zero.mp
      simpa only [add_sub_cancel_right, dite_eq_ite, ite_self] using congrFun hcoeff (k + d)
    have hmul := congrArg ((↑(hA.unit⁻¹) : Matrix m m ℂ).mulLeftCLM n) hk
    have hinv : (↑(hA.unit⁻¹) : Matrix m m ℂ).mulLeftCLM n (A.mulLeftCLM n (a k)) = a k := by
      simp only [Matrix.mulLeftCLM_apply, Equiv.apply_symm_apply, ← Matrix.mul_assoc,
        hA.val_inv_mul, Matrix.one_mul, Equiv.symm_apply_apply]
    rw [hinv, map_smul] at hmul
    exact hmul.symm
  have hzero : ∀ k, circleLaurentCoeff Xf 0 1 k = 0 :=
    eq_zero_of_summable_norm_mul_pow_of_backward_recurrence (q := (q : ℂ)) hq hd
      ⟨max 1 ‖T‖, le_rfl, hL.summable_norm_mul_pow
        (zero_lt_one.trans_le (le_max_left _ _)) (by simp)⟩ hrec
  exact fun z hz ↦ Matrix.ext fun i j ↦
    congr_fun₂ (hL.eqOn_zero hzero (by simpa using hz)) i j

end TauCeti
