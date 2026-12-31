/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Order.SupNorm
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Transporting energy bounds through coordinate maps

Given an ambient weight matrix `H`, coordinates mapped into the ambient space by `J` have
weight `Jᴴ * H * J`. There are two ways to control the energy in these coordinates.

* Euclidean distortion bounds on a rectangular inclusion give scalar Loewner bounds on
  the new weight. Applying `Matrix.energyNorm_le_sqrt_mul_card_mul_norm` afterwards costs
  only the dimension of the coordinate space.
* For a change of basis, use the induced maximum row-sum norms directly. With `J = P⁻¹`,
  the lower estimate uses a bound on `‖P‖` and the upper estimate uses a bound on `‖P⁻¹‖`.
  Each estimate also works separately for rectangular maps with the indicated data.
-/

public section

namespace Matrix

open RCLike WithLp
open scoped MatrixOrder ComplexOrder

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]

section Gram

variable [DecidableEq κ]

/-- A lower Euclidean distortion bound is equivalent to a lower Gram matrix bound. -/
theorem smul_one_le_conjTranspose_mul_self_iff (J : Matrix ι κ 𝕜) {l : ℝ} (hl : 0 ≤ l) :
    ((l ^ 2 : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) ≤ Jᴴ * J ↔
      ∀ x, l * ‖toLp 2 x‖ ≤ ‖toLp 2 (J *ᵥ x)‖ := by
  have hGram := posSemidef_conjTranspose_mul_self J
  have hscalar : (((l ^ 2 : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜)).IsHermitian :=
    isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hiff := Iff.intro (fun h x ↦ re_star_dotProduct_mulVec_mono h x)
    (hscalar.le_of_re_star_dotProduct_mulVec_le hGram.isHermitian)
  rw [hiff]
  refine forall_congr' fun x ↦ ?_
  rw [re_star_dotProduct_smul_one_mulVec, ← hGram.energyNorm_sq,
    energyNorm_conjTranspose_mul_self]
  rw [← sq_le_sq₀ (mul_nonneg hl (norm_nonneg _)) (norm_nonneg _), mul_pow,
    EuclideanSpace.norm_sq_eq (toLp 2 x), ofLp_toLp]

/-- An upper Euclidean distortion bound is equivalent to an upper Gram matrix bound. -/
theorem conjTranspose_mul_self_le_smul_one_iff (J : Matrix ι κ 𝕜) {L : ℝ} (hL : 0 ≤ L) :
    Jᴴ * J ≤ ((L ^ 2 : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) ↔
      ∀ x, ‖toLp 2 (J *ᵥ x)‖ ≤ L * ‖toLp 2 x‖ := by
  rw [← real_smul_eq_coe_smul (K := 𝕜), Matrix.le_iff,
    ← l2_opNorm_sq_le_iff_posSemidef (sq_nonneg L), l2_opNorm_sq_le_iff (sq_nonneg L)]
  refine forall_congr' fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow]
  simp only [EuclideanSpace.norm_sq_eq]

end Gram

variable [DecidableEq ι] {H : Matrix ι ι 𝕜} {m M : ℝ}

/-- Transport a lower Loewner certificate through a map with lower Euclidean stretch `l`. -/
theorem smul_one_le_conjTranspose_mul_mul [DecidableEq κ] (J : Matrix ι κ 𝕜)
    (hm : 0 ≤ m) (hH : (m : 𝕜) • (1 : Matrix ι ι 𝕜) ≤ H) {l : ℝ} (hl : 0 ≤ l)
    (hJ : ∀ x, l * ‖toLp 2 x‖ ≤ ‖toLp 2 (J *ᵥ x)‖) :
    ((m * l ^ 2 : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) ≤ Jᴴ * H * J := by
  refine le_trans ?_ (conjTranspose_mul_mul_le_conjTranspose_mul_mul J hH)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ofReal_mul, mul_smul]
  exact smul_le_smul_of_nonneg_left ((J.smul_one_le_conjTranspose_mul_self_iff hl).2 hJ)
    (ofReal_nonneg.mpr hm)

/-- Transport an upper Loewner certificate through a map of Euclidean norm at most `L`. -/
theorem conjTranspose_mul_mul_le_smul_one [DecidableEq κ] (J : Matrix ι κ 𝕜)
    (hM : 0 ≤ M) (hH : H ≤ (M : 𝕜) • (1 : Matrix ι ι 𝕜)) {L : ℝ}
    (hJ : ∀ x, ‖toLp 2 (J *ᵥ x)‖ ≤ L * ‖toLp 2 x‖) :
    Jᴴ * H * J ≤ ((M * L ^ 2 : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) := by
  refine le_trans (conjTranspose_mul_mul_le_conjTranspose_mul_mul J hH) ?_
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ofReal_mul, mul_smul]
  have h := (J.conjTranspose_mul_self_le_smul_one_iff (abs_nonneg L)).2 fun x ↦
    (hJ x).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  rw [sq_abs] at h
  exact smul_le_smul_of_nonneg_left h (ofReal_nonneg.mpr hM)

open scoped Matrix.Norms.Operator

/-- A row-sum bound on a left inverse gives a lower energy estimate in the new coordinates.
The constant is zero when the bound is zero, including the empty coordinate space. -/
theorem div_mul_norm_le_energyNorm_conjTranspose_mul_mul [DecidableEq κ]
    (J : Matrix ι κ 𝕜) (P : Matrix κ ι 𝕜) (hP : P * J = 1)
    (hH : (m : 𝕜) • (1 : Matrix ι ι 𝕜) ≤ H) {B : ℝ} (hB : ‖P‖ ≤ B) (x : κ → 𝕜) :
    Real.sqrt m / B * ‖x‖ ≤ energyNorm (Jᴴ * H * J) x := by
  rcases (norm_nonneg P).trans hB |>.eq_or_lt with h | h
  · simpa [← h] using energyNorm_nonneg (Jᴴ * H * J) x
  have hx : ‖x‖ ≤ B * ‖J *ᵥ x‖ := calc
    ‖x‖ = ‖P *ᵥ (J *ᵥ x)‖ := by rw [mulVec_mulVec, hP, one_mulVec]
    _ ≤ ‖P‖ * ‖J *ᵥ x‖ := linfty_opNorm_mulVec _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  calc
    _ ≤ Real.sqrt m / B * (B * ‖J *ᵥ x‖) := by gcongr
    _ = Real.sqrt m * ‖J *ᵥ x‖ := by rw [← mul_assoc, div_mul_cancel₀ _ h.ne']
    _ ≤ energyNorm H (J *ᵥ x) := sqrt_mul_norm_le_energyNorm hH _
    _ = _ := by simpa using (energyNorm_mul_mul_conjTranspose Jᴴ H x).symm

/-- A row-sum bound on the coordinate map gives an upper energy estimate. -/
theorem energyNorm_conjTranspose_mul_mul_le (J : Matrix ι κ 𝕜)
    (hH : H ≤ (M : 𝕜) • (1 : Matrix ι ι 𝕜)) {B : ℝ} (hB : ‖J‖ ≤ B) (x : κ → 𝕜) :
    energyNorm (Jᴴ * H * J) x ≤ Real.sqrt (M * Fintype.card ι) * B * ‖x‖ := by
  calc
    _ = energyNorm H (J *ᵥ x) := by simpa using energyNorm_mul_mul_conjTranspose Jᴴ H x
    _ ≤ Real.sqrt (M * Fintype.card ι) * ‖J *ᵥ x‖ := energyNorm_le_sqrt_mul_card_mul_norm hH _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((linfty_opNorm_mulVec J x).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (Real.sqrt_nonneg _)

end Matrix
