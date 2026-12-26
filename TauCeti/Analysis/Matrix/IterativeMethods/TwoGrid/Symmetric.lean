/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
public import TauCeti.Analysis.Matrix.IterativeMethods.WeightedApproximation
import TauCeti.LinearAlgebra.Matrix.PosSemidef.WeightedPower

/-!
# Symmetric two-grid convergence in the energy norm

At a Galerkin level with a symmetric smoother `S = 1 - W⁻¹ A`, `A ≤ W`, the two-grid matrix
`M = S ^ m K S ^ m` with `m` pre- and `m` post-smoothing steps is self-adjoint and positive for the
energy inner product of the fine matrix `A`. So its energy norm is its spectral radius. If the
weighted approximation property `A⁻¹ - p A_c⁻¹ r ≤ C W⁻¹` holds, then with `ν = 2 m`

`‖M‖_A ≤ C η₀(ν)` if `C ≤ 1 + ν`, and `‖M‖_A ≤ (1 - 1 / C) ^ ν` otherwise,

where `η₀` is `TauCeti.richardsonEta`. The bound is less than one for `m ≥ 1`, whatever the
constant `C`, so the two-grid method converges at a rate that depends only on `C` and `m`.

The estimate is proved in the Loewner order. The energy-orthogonal projection `A K` is bounded by
both `A` and `C A W⁻¹ A`, hence by every convex combination `α A + (1 - α) C A W⁻¹ A`. Since
`W⁻¹ A = 1 - S`, conjugating by `S ^ m` gives `A M ≤ A S ^ ν (α + (1 - α) C (1 - S))`. The
right-hand side is bounded by `Matrix.PosSemidef.sub_mul_pow_mul_one_add_nsmul` for the scaled
smoother `c⁻¹ S`, that is, by `A S ^ ν (1 + ν (1 - c⁻¹ S)) ≤ c ^ ν A` for `c > 0`. For `C ≤ 1 + ν`
take `α = 0` and `c = ν / (ν + 1)`, where the left-hand side is `(ν + 1) A S ^ ν (1 - S)`. For
`C > 1 + ν` take `α = 1 - ν / (C - 1)` and `c = 1 - 1 / C`, where the two linear factors agree.

## Main results

* `TauCeti.LevelHierarchy.IsGalerkinLevel.posSemidef_mul_twoGridMatrix`: `0 ≤ A M`.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.posSemidef_smul_sub_mul_twoGridMatrix`: the two-grid
  bound in the Loewner order, `A M ≤ ρ A`.
* `TauCeti.LevelHierarchy.symmetricTwoGrid_energyOpNorm`: **symmetric two-grid convergence**.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.55, (11.86), p. 309.
* B. J. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), `NASC/Multilevel.lean` at commit
  `609a366`: `NASC.norm_symmetricTwoGrid_le` is an earlier formalization, in operator form, of the
  bound `C η₀(2 m)` for a positive smoother.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.LevelHierarchy

section Field

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] {H : LevelHierarchy K}
  {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K} {ℓ : ℕ}

/-- For a symmetric smoother `S`, the two-grid matrix in the energy form:
`A M^TG(m, m) = (S ^ m)ᴴ (A K) S ^ m`, where `K` is the coarse-grid correction. -/
theorem IsSymmetricSmoother.mul_twoGridMatrix (hW : H.IsSymmetricSmoother W ℓ) (m : ℕ) :
    H.A (ℓ + 1) * H.twoGridMatrix m m ℓ =
      (H.smoother (ℓ + 1) ^ m)ᴴ * (H.A (ℓ + 1) * H.coarseCorrection ℓ) *
        H.smoother (ℓ + 1) ^ m := by
  rw [twoGridMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← hW.conjTranspose_smoother_pow_mul m, Matrix.mul_assoc _ (H.A (ℓ + 1))]

/-- **Positivity of the symmetric two-grid matrix.** At a Galerkin level with a symmetric smoother,
`A M^TG(m, m)` is positive semidefinite: the two-grid matrix with `m` pre- and `m` post-smoothing
steps is self-adjoint and positive for the energy inner product. -/
theorem IsGalerkinLevel.posSemidef_mul_twoGridMatrix (hG : H.IsGalerkinLevel ℓ)
    (hW : H.IsSymmetricSmoother W ℓ) (m : ℕ) :
    (H.A (ℓ + 1) * H.twoGridMatrix m m ℓ).PosSemidef := by
  rw [hW.mul_twoGridMatrix m]
  exact hG.posSemidef_mul_coarseCorrection.conjTranspose_mul_mul_same _

end Field

section Smoothing

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A S : Matrix n n 𝕜}

/-- The smoothing estimate `Matrix.PosSemidef.sub_mul_pow_mul_one_add_nsmul` for the scaled matrix
`c⁻¹ S`: `A S ^ ν (1 + ν (1 - c⁻¹ S)) ≤ c ^ ν A` for `c > 0`. -/
private theorem posSemidef_pow_smul_sub_mul_pow_mul (hA : A.PosSemidef)
    (hS : (A * S).PosSemidef) {c : ℝ} (hc : 0 < c) (ν : ℕ) :
    (c ^ ν • A - A * S ^ ν * (1 + ν • (1 - c⁻¹ • S))).PosSemidef := by
  have hcS : (A * (c⁻¹ • S)).PosSemidef := by
    rw [Matrix.mul_smul]
    exact hS.smul (inv_pos.2 hc).le
  convert (hA.sub_mul_pow_mul_one_add_nsmul hcS ν).smul (pow_nonneg hc.le ν) using 1
  rw [smul_sub (c ^ ν), smul_pow, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_pow,
    mul_inv_cancel₀ hc.ne', one_pow, one_smul]

/-- The smoothing estimate `A S ^ ν (1 - S) ≤ η₀(ν) A`, if `A` and `A S` are positive
semidefinite. -/
private theorem posSemidef_richardsonEta_smul_sub_mul_pow_mul (hA : A.PosSemidef)
    (hS : (A * S).PosSemidef) (ν : ℕ) :
    (richardsonEta ν • A - A * S ^ ν * (1 - S)).PosSemidef := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν0
  · simpa [Matrix.mul_sub] using hS
  -- Take `c = ν / (ν + 1)`: then `1 + ν (1 - c⁻¹ S) = (ν + 1) (1 - S)`.
  have hν : (0 : ℝ) < ν := Nat.cast_pos.2 hν0
  have hν1 : (0 : ℝ) < (ν : ℝ) + 1 := by positivity
  have hlin : (1 : Matrix n n 𝕜) + ν • (1 - ((ν : ℝ) / (ν + 1))⁻¹ • S) =
      ((ν : ℝ) + 1) • (1 - S) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    match_scalars <;> field_simp
    ring
  convert (posSemidef_pow_smul_sub_mul_pow_mul hA hS (div_pos hν hν1) ν).smul
    (inv_pos.2 hν1).le using 1
  have hη : richardsonEta ν = ((ν : ℝ) + 1)⁻¹ * ((ν : ℝ) / (ν + 1)) ^ ν := by
    rw [richardsonEta_def, div_pow, pow_succ]
    field_simp
  rw [hlin, Matrix.mul_smul, smul_sub (_⁻¹), smul_smul, inv_smul_smul₀ hν1.ne', hη]

end Smoothing

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}
  {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜} {ℓ m : ℕ} {C : ℝ}

/-- At a Galerkin level with a symmetric smoother `S` and the weighted approximation property with
constant `C`, `A M^TG(m, m) ≤ A S ^ (2 m) (α + (1 - α) C (1 - S))` for `0 ≤ α ≤ 1`. -/
private theorem IsGalerkinLevel.posSemidef_mul_smoother_pow_mul_sub_mul_twoGridMatrix
    (hG : H.IsGalerkinLevel ℓ) (hW : H.IsSymmetricSmoother W ℓ)
    (hC : (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ (2 * m) *
        (α • 1 + ((1 - α) * C) • (1 - H.smoother (ℓ + 1))) -
      H.A (ℓ + 1) * H.twoGridMatrix m m ℓ).PosSemidef := by
  have hA := hG.posDef_fine
  have hP := hW.conjTranspose_smoother_pow_mul m
  rw [hW.mul_twoGridMatrix m]
  set A := H.A (ℓ + 1)
  set S := H.smoother (ℓ + 1) with hS
  set T := α • (1 : Matrix _ _ 𝕜) + ((1 - α) * C) • (1 - S) with hT
  have hAS : A * (W (ℓ + 1))⁻¹ * A = A * (1 - S) := by
    rw [hS, smoother_def, hW.N_eq, sub_sub_cancel, Matrix.mul_assoc]
  -- `A K ≤ A T`, a convex combination of `A K ≤ A` and `A K ≤ C A W⁻¹ A`.
  have hK : (A * T - A * H.coarseCorrection ℓ).PosSemidef := by
    have h1 : (A - A * H.coarseCorrection ℓ).PosSemidef := by
      rw [hG.mul_coarseCorrection_eq_sub, sub_sub_cancel]
      exact hG.posDef_coarse.posSemidef.conjTranspose_mul_mul_same _
    have h2 := posSemidef_smul_sub_mul_coarseCorrection hA.isHermitian hA.isUnit hC
    convert (h1.smul hα0).add (h2.smul (sub_nonneg.2 hα1)) using 1
    rw [hAS, hT, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    module
  -- Conjugate by `S ^ m`, which commutes with `T`.
  have hcomm : Commute T (S ^ m) :=
    ((Commute.one_left _).smul_left α).add_left
      (((Commute.one_left _).sub_left (Commute.self_pow S m)).smul_left _)
  have h : (S ^ m)ᴴ * (A * T) * S ^ m = A * S ^ (2 * m) * T := by
    rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc _ T, hcomm.eq, two_mul, pow_add]
    simp only [Matrix.mul_assoc]
  convert hK.conjTranspose_mul_mul_same (S ^ m) using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, h]

/-- **The symmetric two-grid bound in the Loewner order.** At a Galerkin level with a symmetric
smoother, if `A⁻¹ - p A_c⁻¹ r ≤ C W⁻¹`, then `A M^TG(m, m) ≤ ρ A` for the two-grid matrix with `m`
pre- and `m` post-smoothing steps, where `ρ = C η₀(2 m)` if `C ≤ 1 + 2 m` and
`ρ = (1 - 1 / C) ^ (2 m)` otherwise. -/
theorem IsGalerkinLevel.posSemidef_smul_sub_mul_twoGridMatrix (hG : H.IsGalerkinLevel ℓ)
    (hW : H.IsSymmetricSmoother W ℓ)
    (hC : (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef) (m : ℕ) :
    ((if C ≤ 1 + 2 * m then C * richardsonEta (2 * m) else (1 - 1 / C) ^ (2 * m)) • H.A (ℓ + 1) -
      H.A (ℓ + 1) * H.twoGridMatrix m m ℓ).PosSemidef := by
  rcases Nat.eq_zero_or_pos (H.size (ℓ + 1)) with h0 | hsize
  · have : IsEmpty (Fin (H.size (ℓ + 1))) := by rw [h0]; infer_instance
    rw [Subsingleton.elim (_ - _) 0]
    exact .zero
  have hC0 : 0 ≤ C := hG.nonneg_of_posSemidef_smul_inv_sub hW hC hsize
  have hA := hG.posDef_fine.posSemidef
  have hAS := hW.posSemidef_mul_smoother hA
  split_ifs with h
  · -- `α = 0`: use `A S ^ ν (1 - S) ≤ η₀(ν) A`.
    convert ((posSemidef_richardsonEta_smul_sub_mul_pow_mul hA hAS (2 * m)).smul hC0).add
      (hG.posSemidef_mul_smoother_pow_mul_sub_mul_twoGridMatrix hW hC (m := m) le_rfl
        zero_le_one) using 1
    rw [zero_smul, zero_add, sub_zero, one_mul, Matrix.mul_smul, smul_sub, smul_smul]
    abel
  · -- `α = 1 - ν / (C - 1)` and `c = 1 - 1 / C`: the two linear factors agree.
    have hCν : ((2 * m : ℕ) : ℝ) + 1 < C := by push_cast; linarith
    have hC1 : 0 < C - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)]
    have hCpos : 0 < C := by linarith
    have hc : 1 - 1 / C = (C - 1) / C := by field_simp
    have hα0 : 0 ≤ 1 - ((2 * m : ℕ) : ℝ) / (C - 1) := by
      rw [sub_nonneg, div_le_one hC1]
      linarith
    have hα1 : 1 - ((2 * m : ℕ) : ℝ) / (C - 1) ≤ 1 := sub_le_self _ (by positivity)
    convert (posSemidef_pow_smul_sub_mul_pow_mul hA hAS (div_pos hC1 hCpos) (2 * m)).add
      (hG.posSemidef_mul_smoother_pow_mul_sub_mul_twoGridMatrix hW hC (m := m) hα0 hα1) using 1
    have hlin : (1 : Matrix _ _ 𝕜) + (2 * m) • (1 - ((C - 1) / C)⁻¹ • H.smoother (ℓ + 1)) =
        (1 - ((2 * m : ℕ) : ℝ) / (C - 1)) • 1 +
          ((1 - (1 - ((2 * m : ℕ) : ℝ) / (C - 1))) * C) • (1 - H.smoother (ℓ + 1)) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      match_scalars <;> field_simp <;> ring
    rw [hlin, hc]
    abel

/-- **Symmetric two-grid convergence** (Hackbusch, Theorem 11.55). At a nonempty Galerkin fine
level with a symmetric smoother with weight `W`, suppose that `A⁻¹ - p A_c⁻¹ r ≤ C_A W⁻¹` in the
Loewner order. Then the two-grid matrix with `m ≥ 1` pre- and `m` post-smoothing steps has energy
norm equal to its spectral radius; with `ν = 2 m` this norm is at most `C_A η₀(ν)` if
`C_A ≤ 1 + ν` and at most `(1 - 1 / C_A) ^ ν` otherwise, and this bound is less than one. -/
theorem symmetricTwoGrid_energyOpNorm {C_A : ℝ} (hm : 1 ≤ m) (hsize : 0 < H.size (ℓ + 1))
    (hG : H.IsGalerkinLevel ℓ) (hW : H.IsSymmetricSmoother W ℓ)
    (hA : (C_A • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef) :
    IsGreatest ((fun μ : 𝕜 ↦ ‖μ‖) '' spectrum 𝕜 (H.twoGridMatrix m m ℓ))
        (energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix m m ℓ)) ∧
      energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix m m ℓ) ≤
        (if C_A ≤ 1 + 2 * m then C_A * richardsonEta (2 * m) else (1 - 1 / C_A) ^ (2 * m)) ∧
      (if C_A ≤ 1 + 2 * m then C_A * richardsonEta (2 * m) else (1 - 1 / C_A) ^ (2 * m)) < 1 := by
  have : Nonempty (Fin (H.size (ℓ + 1))) := Fin.pos_iff_nonempty.1 hsize
  have hC0 : 0 ≤ C_A := hG.nonneg_of_posSemidef_smul_inv_sub hW hA hsize
  have hm2 : 2 * m ≠ 0 := by omega
  have hlower := hG.posSemidef_mul_twoGridMatrix hW m
  have hρ0 : 0 ≤ (if C_A ≤ 1 + 2 * m then C_A * richardsonEta (2 * m)
      else (1 - 1 / C_A) ^ (2 * m)) := by
    split_ifs with h
    · exact mul_nonneg hC0 (richardsonEta_pos _).le
    · exact pow_nonneg (sub_nonneg.2 ((div_le_one₀ (by linarith)).2 (by linarith))) _
  refine ⟨hG.posDef_fine.isGreatest_energyOpNorm hlower.isHermitian,
    energyOpNorm_le_of_posSemidef hρ0 ((hG.posDef_fine.posSemidef.smul hρ0).add hlower)
      (hG.posSemidef_smul_sub_mul_twoGridMatrix hW hA m), ?_⟩
  split_ifs with h
  · -- `(1 + ν) η₀(ν) = (1 - 1 / (ν + 1)) ^ ν < 1`.
    have hν : (0 : ℝ) < ((2 * m : ℕ) : ℝ) + 1 := by positivity
    calc
      C_A * richardsonEta (2 * m) ≤ (((2 * m : ℕ) : ℝ) + 1) * richardsonEta (2 * m) := by
        refine mul_le_mul_of_nonneg_right ?_ (richardsonEta_pos _).le
        push_cast
        linarith
      _ = (1 - (((2 * m : ℕ) : ℝ) + 1)⁻¹) ^ (2 * m) := by
        rw [richardsonEta_eq_inv_mul_one_sub_inv_pow, ← mul_assoc, mul_inv_cancel₀ hν.ne',
          one_mul]
      _ < 1 := pow_lt_one₀ (sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp)))
        (sub_lt_self _ (inv_pos.2 hν)) hm2
  · have hC1 : 1 < C_A := by
      linarith [not_le.1 h, Nat.cast_nonneg (α := ℝ) m]
    exact pow_lt_one₀ (sub_nonneg.2 ((div_le_one₀ (by linarith)).2 hC1.le))
      (sub_lt_self _ (by positivity)) hm2

end TauCeti.LevelHierarchy
