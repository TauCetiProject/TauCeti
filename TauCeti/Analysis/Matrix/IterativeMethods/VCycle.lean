/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Multigrid
public import TauCeti.Analysis.Matrix.IterativeMethods.WeightedApproximation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosSemidef.WeightedBound
import TauCeti.LinearAlgebra.Matrix.PosSemidef.WeightedPower

/-!
# V-cycle convergence

The symmetric V-cycle solves each coarse problem by a single recursive cycle and uses the same
number `m` of pre- and post-smoothing steps. This file bounds the energy norm of its iteration
matrix `M_ℓ` uniformly in the level. The setting is a hierarchy of Galerkin levels with symmetric
smoothers `S = 1 - W⁻¹ A`, `A ≤ W`, for which the weighted approximation property
`A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r ≤ C W_{ℓ+1}⁻¹` holds at every level with one constant `C`. Then, at every
nonempty level, `‖M_ℓ‖_{A_ℓ} ≤ C / (C + 2 m)`, and this energy norm is the spectral radius of `M_ℓ`.

The bound is less than one for `m ≥ 1`, so one pre- and one post-smoothing step already give a
convergence rate that does not depend on the number of levels.

The estimate is proved in the Loewner order, in the form
`0 ≤ A_ℓ M_ℓ ≤ C / (C + 2 m) A_ℓ`, by induction on the level.

## Main results

* `TauCeti.LevelHierarchy.IsSymmetricSmoother.posSemidef_sub_conjTranspose_smoother_pow_mul`: the
  smoothing estimate `(S ^ m)ᴴ (A + 2 m A W⁻¹ A) S ^ m ≤ A` for positive semidefinite `A`.
* `TauCeti.LevelHierarchy.posSemidef_mul_multigridMatrix` and
  `TauCeti.LevelHierarchy.posSemidef_smul_sub_mul_multigridMatrix`: the two-sided bound
  `0 ≤ A_ℓ M_ℓ ≤ C / (C + 2 m) A_ℓ`. The lower bound holds for any number of coarse cycles.
* `TauCeti.LevelHierarchy.vCycle_energyOpNorm_le`: the energy norm of `M_ℓ` is at most
  `C / (C + 2 m)` at every level, if `C ≥ 0`.
* `TauCeti.LevelHierarchy.vCycle_energyOpNorm`: **V-cycle convergence**.
* `TauCeti.LevelHierarchy.energyNorm_iterate_vCycle_sub_le`: `k` V-cycles reduce the energy norm of
  the error by the factor `(C / (C + 2 m)) ^ k`.
* `TauCeti.LevelHierarchy.vCycle_energyOpNorm_le_richardson`: the bound `C / (C + 2 m)` for
  Richardson smoothing `N = Λ⁻¹ I`, under `‖A‖ ≤ Λ` and `Λ ‖A⁻¹ - p A_c⁻¹ r‖ ≤ C`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.59, pp. 310–311.
* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Texts in
  Applied Mathematics 15, Springer, 2008, Theorem 6.6.12, p. 169, for the finite element form.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.LevelHierarchy

section Field

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] {H : LevelHierarchy K}
  {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K} {ℓ : ℕ}

/-- **The smoothing estimate in the Loewner order.** For a symmetric smoother `S = 1 - W⁻¹ A` at the
level `ℓ + 1`, if `A` is positive semidefinite, then `(S ^ m)ᴴ (A + 2 m A W⁻¹ A) S ^ m ≤ A`. -/
theorem IsSymmetricSmoother.posSemidef_sub_conjTranspose_smoother_pow_mul [AddLeftMono K]
    (hW : H.IsSymmetricSmoother W ℓ) (hA : (H.A (ℓ + 1)).PosSemidef) (m : ℕ) :
    (H.A (ℓ + 1) - (H.smoother (ℓ + 1) ^ m)ᴴ *
      (H.A (ℓ + 1) + (2 * m) • (H.A (ℓ + 1) * (W (ℓ + 1))⁻¹ * H.A (ℓ + 1))) *
        H.smoother (ℓ + 1) ^ m).PosSemidef := by
  set S := H.smoother (ℓ + 1)
  have hcomm : Commute (1 + (2 * m) • (1 - S)) S :=
    (Commute.one_left _).add_left (((Commute.one_left _).sub_left (Commute.refl S)).smul_left _)
  have h : H.A (ℓ + 1) + (2 * m) • (H.A (ℓ + 1) * (1 - S)) =
      H.A (ℓ + 1) * (1 + (2 * m) • (1 - S)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [hW.mul_inv_weight_mul, h, hW.conjTranspose_smoother_pow_mul_mul hcomm m]
  exact hA.sub_mul_pow_mul_one_add_nsmul (hW.posSemidef_mul_smoother hA) (2 * m)

/-- At a Galerkin level with a symmetric smoother, the recursion for the matrix `M_ℓ` of the
symmetric multigrid cycle with `γ` coarse cycles, in the energy form:
`A_{ℓ+1} M_{ℓ+1} = (S ^ m)ᴴ (A_{ℓ+1} K + Yᴴ (A_ℓ M_ℓ ^ γ) Y) S ^ m`, where `K` is the coarse-grid
correction and `Y = A_ℓ⁻¹ r A_{ℓ+1}`. -/
theorem IsGalerkinLevel.mul_multigridMatrix_succ (hG : H.IsGalerkinLevel ℓ)
    (hW : H.IsSymmetricSmoother W ℓ) (m γ : ℕ) :
    H.A (ℓ + 1) * H.multigridMatrix m m γ (ℓ + 1) =
      (H.smoother (ℓ + 1) ^ m)ᴴ * (H.A (ℓ + 1) * H.coarseCorrection ℓ +
        ((H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1))ᴴ * (H.A ℓ * H.multigridMatrix m m γ ℓ ^ γ) *
          ((H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1))) * H.smoother (ℓ + 1) ^ m := by
  have hP := hW.conjTranspose_smoother_pow_mul m
  have hdet : IsUnit (H.A ℓ).det := (isUnit_iff_isUnit_det _).1 hG.isUnit_coarse
  rw [multigridMatrix_succ_eq_twoGridMatrix_add, twoGridMatrix_def]
  simp only [Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, hG.restr_eq,
    conjTranspose_conjTranspose, hG.posDef_fine.isHermitian.eq,
    hG.posDef_coarse.isHermitian.inv.eq, ← Matrix.mul_assoc, hP]
  simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hdet]

/-- With symmetric smoothers on Galerkin levels, `A_ℓ M_ℓ = Bᴴ A_ℓ B` for some `B`, where `M_ℓ` is
the matrix of the cycle with `m` pre- and `m` post-smoothing steps and `γ` coarse cycles. -/
theorem exists_mul_multigridMatrix_eq_conjTranspose_mul_mul (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hW : ∀ ℓ, H.IsSymmetricSmoother W ℓ) (m γ ℓ : ℕ) :
    ∃ B : Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K,
      H.A ℓ * H.multigridMatrix m m γ ℓ = Bᴴ * H.A ℓ * B := by
  induction ℓ with
  | zero => exact ⟨0, by simp⟩
  | succ ℓ ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C, hC⟩ :=
      (hG ℓ).posDef_coarse.isHermitian.exists_mul_pow_eq_conjTranspose_mul_mul hB γ
    set Y := (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) with hY
    refine ⟨(H.coarseCorrection ℓ + H.prol ℓ * (C * Y)) * H.smoother (ℓ + 1) ^ m, ?_⟩
    have hCY : Yᴴ * (Cᴴ * H.A ℓ * C) * Y = (C * Y)ᴴ * H.A ℓ * (C * Y) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [(hG ℓ).mul_multigridMatrix_succ (hW ℓ), hC, ← hY, hCY,
      ← (hG ℓ).conjTranspose_coarseCorrection_add_mul_mul]
    simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Positivity of the symmetric multigrid cycle.** With symmetric smoothers on Galerkin levels,
`A_ℓ M_ℓ` is positive semidefinite at every level for the matrix `M_ℓ` of the cycle with `m` pre-
and `m` post-smoothing steps and any number `γ` of coarse cycles. -/
theorem posSemidef_mul_multigridMatrix (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hW : ∀ ℓ, H.IsSymmetricSmoother W ℓ) (m γ ℓ : ℕ) :
    (H.A ℓ * H.multigridMatrix m m γ ℓ).PosSemidef := by
  obtain ⟨B, hB⟩ := exists_mul_multigridMatrix_eq_conjTranspose_mul_mul hG hW m γ ℓ
  rw [hB]
  exact (hG ℓ).posDef_coarse.posSemidef.conjTranspose_mul_mul_same B

end Field

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}
  {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜} {ℓ m : ℕ} {C : ℝ}

/-- At a Galerkin level with a symmetric smoother, the bound `A_ℓ M_ℓ ≤ C / (C + 2 m) A_ℓ` for the
symmetric V-cycle matrix `M_ℓ` passes to the level `ℓ + 1`, if the weighted approximation property
holds there with constant `C`. -/
theorem IsGalerkinLevel.posSemidef_smul_sub_mul_multigridMatrix_succ (hG : H.IsGalerkinLevel ℓ)
    (hW : H.IsSymmetricSmoother W ℓ)
    (hC : (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef)
    (hM : ((C / (C + 2 * m)) • H.A ℓ - H.A ℓ * H.multigridMatrix m m 1 ℓ).PosSemidef) :
    ((C / (C + 2 * m)) • H.A (ℓ + 1) -
      H.A (ℓ + 1) * H.multigridMatrix m m 1 (ℓ + 1)).PosSemidef := by
  rcases Nat.eq_zero_or_pos (H.size (ℓ + 1)) with h0 | hsize
  · have : IsEmpty (Fin (H.size (ℓ + 1))) := by rw [h0]; infer_instance
    rw [Subsingleton.elim (_ - _) 0]
    exact .zero
  have hC0 : 0 ≤ C := hG.nonneg_of_posSemidef_smul_inv_sub hW hC hsize
  set ρ := C / (C + 2 * m) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : 0 ≤ 1 - ρ := sub_nonneg.2 (div_le_one_of_le₀ (by simp) (by positivity))
  have hρC : (1 - ρ) * C = ρ * (2 * m) := by
    rcases hC0.eq_or_lt with rfl | hpos
    · simp [hρ]
    · rw [hρ]; field_simp; ring
  set Y := (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)
  set E := H.A (ℓ + 1) * (W (ℓ + 1))⁻¹ * H.A (ℓ + 1)
  -- Before smoothing, the new error form is at most `ρ (A + 2 m A W⁻¹ A)`.
  have hbefore : (ρ • (H.A (ℓ + 1) + (2 * m) • E) - (H.A (ℓ + 1) * H.coarseCorrection ℓ +
      Yᴴ * (H.A ℓ * H.multigridMatrix m m 1 ℓ) * Y)).PosSemidef := by
    convert ((posSemidef_smul_sub_mul_coarseCorrection hG.posDef_fine.isHermitian
      hG.posDef_fine.isUnit hC).smul hρ1).add (hM.conjTranspose_mul_mul_same Y) using 1
    rw [smul_sub (1 - ρ), smul_smul (1 - ρ), hρC, hG.mul_coarseCorrection_eq_sub, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    module
  convert ((hW.posSemidef_sub_conjTranspose_smoother_pow_mul hG.posDef_fine.posSemidef m).smul
    hρ0).add (hbefore.conjTranspose_mul_mul_same (H.smoother (ℓ + 1) ^ m)) using 1
  rw [hG.mul_multigridMatrix_succ hW, pow_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  module

/-- **The V-cycle bound in the Loewner order.** With symmetric smoothers on Galerkin levels and the
weighted approximation property with constant `C`, the symmetric V-cycle matrix `M_ℓ` satisfies
`A_ℓ M_ℓ ≤ C / (C + 2 m) A_ℓ` at every level. -/
theorem posSemidef_smul_sub_mul_multigridMatrix (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hW : ∀ ℓ, H.IsSymmetricSmoother W ℓ)
    (hC : ∀ ℓ, (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef) (m ℓ : ℕ) :
    ((C / (C + 2 * m)) • H.A ℓ - H.A ℓ * H.multigridMatrix m m 1 ℓ).PosSemidef := by
  induction ℓ with
  | zero =>
    rcases Nat.eq_zero_or_pos (H.size 0) with h0 | hsize
    · have : IsEmpty (Fin (H.size 0)) := by rw [h0]; infer_instance
      rw [Subsingleton.elim (_ - _) 0]
      exact .zero
    have hC0 : 0 ≤ C := (hG 0).nonneg_of_posSemidef_smul_inv_sub (hW 0) (hC 0)
      (hsize.trans_le (hG 0).size_le)
    simpa using (hG 0).posDef_coarse.posSemidef.smul (by positivity : 0 ≤ C / (C + 2 * m))
  | succ ℓ ih => exact (hG ℓ).posSemidef_smul_sub_mul_multigridMatrix_succ (hW ℓ) (hC ℓ) ih

/-- **The V-cycle bound in the energy norm.** Suppose that every level is Galerkin and has a
symmetric smoother with weight `W`, and that `A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r ≤ C W_{ℓ+1}⁻¹` in the Loewner
order at every level, with `C ≥ 0`. Then the symmetric V-cycle with `m` pre- and `m` post-smoothing
steps has energy norm at most `C / (C + 2 m)` at every level, including the empty ones. -/
theorem vCycle_energyOpNorm_le (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hW : ∀ ℓ, H.IsSymmetricSmoother W ℓ) (hC0 : 0 ≤ C)
    (hC : ∀ ℓ, (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef) (m ℓ : ℕ) :
    energyOpNorm (H.A ℓ) (H.multigridMatrix m m 1 ℓ) ≤ C / (C + 2 * m) := by
  have hρ : 0 ≤ C / (C + 2 * m) := by positivity
  exact energyOpNorm_le_of_posSemidef hρ
    (((hG ℓ).posDef_coarse.posSemidef.smul hρ).add (posSemidef_mul_multigridMatrix hG hW m 1 ℓ))
    (posSemidef_smul_sub_mul_multigridMatrix hG hW hC m ℓ)

/-- **V-cycle convergence** (Hackbusch, Theorem 11.59). Suppose that every level is Galerkin and has
a symmetric smoother with weight `W`, and that `A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r ≤ C W_{ℓ+1}⁻¹` in the Loewner
order at every level. Then at every nonempty level the energy norm of the iteration matrix of the
symmetric V-cycle with `m` pre- and `m` post-smoothing steps is its spectral radius, and it is at
most `C / (C + 2 m)`. For `m = 0` the bound is `1`, or `0` if `C = 0`. -/
theorem vCycle_energyOpNorm (hG : ∀ ℓ, H.IsGalerkinLevel ℓ) (hW : ∀ ℓ, H.IsSymmetricSmoother W ℓ)
    (hC : ∀ ℓ, (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef)
    (hsize : 0 < H.size ℓ) :
    IsGreatest ((fun μ : 𝕜 ↦ ‖μ‖) '' spectrum 𝕜 (H.multigridMatrix m m 1 ℓ))
        (energyOpNorm (H.A ℓ) (H.multigridMatrix m m 1 ℓ)) ∧
      energyOpNorm (H.A ℓ) (H.multigridMatrix m m 1 ℓ) ≤ C / (C + 2 * m) := by
  have : Nonempty (Fin (H.size ℓ)) := Fin.pos_iff_nonempty.1 hsize
  have hC0 : 0 ≤ C := (hG ℓ).nonneg_of_posSemidef_smul_inv_sub (hW ℓ) (hC ℓ)
    (hsize.trans_le (hG ℓ).size_le)
  exact ⟨(hG ℓ).posDef_coarse.isGreatest_energyOpNorm
    (posSemidef_mul_multigridMatrix hG hW m 1 ℓ).isHermitian,
    vCycle_energyOpNorm_le hG hW hC0 hC m ℓ⟩

/-- Under the hypotheses of `TauCeti.LevelHierarchy.vCycle_energyOpNorm`, `k` symmetric V-cycles
with `m` pre- and `m` post-smoothing steps for `A_ℓ x = b` reduce the energy norm of the error by
the factor `(C / (C + 2 m)) ^ k`. -/
theorem energyNorm_iterate_vCycle_sub_le (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hW : ∀ ℓ, H.IsSymmetricSmoother W ℓ)
    (hC : ∀ ℓ, (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef)
    (k : ℕ) (b x : Fin (H.size ℓ) → 𝕜) :
    energyNorm (H.A ℓ) ((H.multigridIterate m m 1 ℓ b)^[k] x - (H.A ℓ)⁻¹ *ᵥ b) ≤
      (C / (C + 2 * m)) ^ k * energyNorm (H.A ℓ) (x - (H.A ℓ)⁻¹ *ᵥ b) := by
  rcases Nat.eq_zero_or_pos (H.size ℓ) with h0 | hsize
  · have : IsEmpty (Fin (H.size ℓ)) := by rw [h0]; infer_instance
    simp [Subsingleton.elim _ (0 : Fin (H.size ℓ) → 𝕜)]
  rw [H.iterate_multigridIterate_sub_eq m m 1 fun ℓ ↦ (hG ℓ).posDef_fine.isUnit]
  exact ((hG ℓ).posDef_coarse.energyNorm_pow_mulVec_le _ k _).trans <|
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (energyOpNorm_nonneg _ _) (vCycle_energyOpNorm hG hW hC hsize).2 k)
      (energyNorm_nonneg _ _)

open scoped Matrix.Norms.L2Operator in
/-- **V-cycle convergence with Richardson smoothing.** Suppose that every level is Galerkin, that
`N_{ℓ+1} = Λ_{ℓ+1}⁻¹ I` with `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}`, and that
`Λ_{ℓ+1} ‖A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r‖ ≤ C` at every level, in the Euclidean operator norm. Then the
symmetric V-cycle with `m` pre- and `m` post-smoothing steps has energy norm at most `C / (C + 2 m)`
at every level. -/
theorem vCycle_energyOpNorm_le_richardson {Λ : ℕ → ℝ} (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hΛ : ∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) (hN : ∀ ℓ, H.N (ℓ + 1) = (Λ (ℓ + 1))⁻¹ • 1)
    (hC : ∀ ℓ, Λ (ℓ + 1) *
      ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C) (m ℓ : ℕ) :
    energyOpNorm (H.A ℓ) (H.multigridMatrix m m 1 ℓ) ≤ C / (C + 2 * m) := by
  have hΛ0 (ℓ) : 0 ≤ Λ (ℓ + 1) := (norm_nonneg _).trans (hΛ ℓ)
  have hW (ℓ) : H.IsSymmetricSmoother (fun ℓ ↦ Λ ℓ • 1) ℓ :=
    isSymmetricSmoother_richardson
      (Matrix.le_iff.1 ((hG ℓ).posDef_fine.isHermitian.le_smul_one_of_l2_opNorm_le (hΛ ℓ))) (hN ℓ)
  refine vCycle_energyOpNorm_le hG hW ((mul_nonneg (hΛ0 0) (norm_nonneg _)).trans (hC 0))
    (fun ℓ ↦ ?_) m ℓ
  refine ((hW ℓ).posDef_weight (hG ℓ).posDef_fine).posSemidef_smul_inv_sub_of_norm_mul_le
    (posSemidef_inv_sub_coarse (hG ℓ)).isHermitian ((mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _)).trans (hC ℓ))
  let : NormedAlgebra ℝ (Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) 𝕜) :=
    Matrix.l2OpNormedAlgebraReal
  rw [norm_smul, Real.norm_of_nonneg (hΛ0 ℓ)]
  exact mul_le_of_le_one_right (hΛ0 ℓ) l2_opNorm_one_le

end RCLike

end TauCeti.LevelHierarchy
