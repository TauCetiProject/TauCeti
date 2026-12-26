/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
public import TauCeti.Analysis.Matrix.IterativeMethods.WeightedApproximation
import TauCeti.Analysis.Matrix.PosSemidef.WeightedBound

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
both `A` and `C A W⁻¹ A`, hence by every convex combination `α A + (1 - α) C A W⁻¹ A`. Conjugating
by `S ^ m` turns that combination into `A q(W⁻¹ A)` for the polynomial
`q(y) = (α + (1 - α) C y) (1 - y) ^ ν`, which is at most its maximum on `[0, 1]` because `W⁻¹ A`
lies between `0` and `1` in the energy order (`Matrix.PosDef.posSemidef_smul_sub_mul_aeval`). The
choice `α = 0` gives `C η₀(ν)`, and for `C > 1 + ν` the choice `α = 1 - ν / (C - 1)` places the
maximum of `q` at `y = 1 / C`, where `q` equals `(1 - 1 / C) ^ ν`.

## Main results

* `TauCeti.LevelHierarchy.IsGalerkinLevel.posSemidef_mul_twoGridMatrix`: `0 ≤ A M`.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.posSemidef_smul_sub_mul_twoGridMatrix`: the two-grid
  bound in the Loewner order, `A M ≤ ρ A`.
* `TauCeti.LevelHierarchy.symmetricTwoGrid_energyOpNorm`: **symmetric two-grid convergence**.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.55, (11.86), p. 309.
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

/-- For `ν + 1 < C` and `0 ≤ y ≤ 1`, the polynomial `(α + (1 - α) C y) (1 - y) ^ ν` with
`α = 1 - ν / (C - 1)` is at most `(1 - 1 / C) ^ ν`, its value at `y = 1 / C`. -/
private theorem add_mul_mul_one_sub_pow_le {ν : ℕ} {C y : ℝ} (hC : (ν : ℝ) + 1 < C)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - ν / (C - 1)) + (1 - (1 - ν / (C - 1))) * C * y) * (1 - y) ^ ν ≤ (1 - 1 / C) ^ ν := by
  have hC1 : 0 < C - 1 := by linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hC0 : 0 < C := by linarith
  set c := 1 - 1 / C with hc_def
  have hc : 0 < c := by
    rw [hc_def, sub_pos, div_lt_one hC0]
    linarith
  -- With `1 - y = c t`, the polynomial is `c ^ ν t ^ ν (1 + ν (1 - t))`.
  set t := (1 - y) / c with ht_def
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hy.2) hc.le
  have hu : 1 - y = c * t := by rw [ht_def, mul_div_cancel₀ _ hc.ne']
  have hlin : (1 - ν / (C - 1)) + (1 - (1 - ν / (C - 1))) * C * y = 1 + ν * (1 - t) := by
    rw [show y = 1 - c * t by linarith, hc_def]
    field_simp
    ring
  have key (k : ℕ) : t ^ k * (1 + k * (1 - t)) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : t ^ (k + 1) * (1 + (k + 1 : ℕ) * (1 - t)) =
          t ^ k * (1 + k * (1 - t)) - (k + 1) * t ^ k * (1 - t) ^ 2 := by
        push_cast
        ring
      have : 0 ≤ ((k : ℝ) + 1) * t ^ k * (1 - t) ^ 2 := by positivity
      rw [h]
      linarith
  calc
    _ = c ^ ν * (t ^ ν * (1 + ν * (1 - t))) := by rw [hlin, hu, mul_pow]; ring
    _ ≤ c ^ ν := mul_le_of_le_one_right (pow_nonneg hc.le ν) (key ν)

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}
  {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜} {ℓ m : ℕ} {C : ℝ}

/-- At a Galerkin level with a symmetric smoother and the weighted approximation property with
constant `C`, for `0 ≤ α ≤ 1`, `A M^TG(m, m) ≤ ρ A` whenever `(α + (1 - α) C y) (1 - y) ^ (2 m) ≤ ρ`
for all `y ∈ [0, 1]`. -/
private theorem IsGalerkinLevel.posSemidef_smul_sub_mul_twoGridMatrix_of_forall_le
    (hG : H.IsGalerkinLevel ℓ) (hW : H.IsSymmetricSmoother W ℓ)
    (hC : (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef)
    {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : ∀ y ∈ Set.Icc (0 : ℝ) 1, (α + (1 - α) * C * y) * (1 - y) ^ (2 * m) ≤ ρ) :
    (ρ • H.A (ℓ + 1) - H.A (ℓ + 1) * H.twoGridMatrix m m ℓ).PosSemidef := by
  have hA := hG.posDef_fine
  set A := H.A (ℓ + 1)
  set S := H.smoother (ℓ + 1) with hS_def
  set Z := (W (ℓ + 1))⁻¹ * A with hZ_def
  set β := (1 - α) * C
  -- `A K ≤ α A + β A Z`, a convex combination of `A K ≤ A` and `A K ≤ C A W⁻¹ A`.
  have hK : (α • A + β • (A * Z) - A * H.coarseCorrection ℓ).PosSemidef := by
    have h1 : (A - A * H.coarseCorrection ℓ).PosSemidef := by
      rw [hG.mul_coarseCorrection_eq_sub, sub_sub_cancel]
      exact hG.posDef_coarse.posSemidef.conjTranspose_mul_mul_same _
    have h2 := posSemidef_smul_sub_mul_coarseCorrection hA.isHermitian hA.isUnit hC
    convert (h1.smul hα0).add (h2.smul (sub_nonneg.2 hα1)) using 1
    simp only [β, Z, smul_sub, smul_smul, Matrix.mul_assoc]
    module
  -- `W⁻¹ A` lies between `0` and `1` in the energy order.
  have hZ0 : (A * Z).PosSemidef := by
    simpa only [Z, hA.isHermitian.eq, Matrix.mul_assoc] using
      (hW.posDef_weight hA).inv.posSemidef.conjTranspose_mul_mul_same A
  have hS : S = 1 - Z := by rw [hS_def, smoother_def, hW.N_eq, hZ_def]
  have hZ1 : (A * (1 - Z)).PosSemidef := hS ▸ hW.posSemidef_mul_smoother hA.posSemidef
  set q : Polynomial ℝ := (1 - Polynomial.X) ^ m *
    (Polynomial.C α + Polynomial.C β * Polynomial.X) * (1 - Polynomial.X) ^ m
  have hq := hA.posSemidef_smul_sub_mul_aeval hZ0 hZ1 (p := q) (ρ := ρ) fun y hy ↦ by
    convert hρ y hy using 1
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
    ring
  -- Conjugating by `S ^ m` turns `α A + β A Z` into `A q(Z)`.
  have heq : (S ^ m)ᴴ * (α • A + β • (A * Z)) * S ^ m = A * Polynomial.aeval Z q := by
    have hAZ : α • A + β • (A * Z) = A * (α • 1 + β • Z) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    simp only [q, map_mul, map_pow, map_sub, map_one, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, ← hS]
    have hP : (S ^ m)ᴴ * A = A * S ^ m := hW.conjTranspose_smoother_pow_mul m
    rw [hAZ, ← Matrix.mul_assoc, hP]
    simp only [Matrix.mul_assoc]
  convert hq.add (hK.conjTranspose_mul_mul_same (S ^ m)) using 1
  rw [hW.mul_twoGridMatrix m, ← heq, Matrix.mul_sub, Matrix.sub_mul]
  abel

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
  split_ifs with h
  · -- `α = 0`: the maximum of `C y (1 - y) ^ (2 m)` on `[0, 1]` is `C η₀(2 m)`.
    refine hG.posSemidef_smul_sub_mul_twoGridMatrix_of_forall_le hW hC le_rfl zero_le_one
      fun y hy ↦ ?_
    rw [zero_add, sub_zero, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_one_sub_pow_le_richardsonEta hy.2 _) hC0
  · -- `α = 1 - 2 m / (C - 1)`: the maximum is attained at `y = 1 / C`.
    have hCν : ((2 * m : ℕ) : ℝ) + 1 < C := by push_cast; linarith
    have hC1 : 0 < C - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)]
    refine hG.posSemidef_smul_sub_mul_twoGridMatrix_of_forall_le hW hC
      (α := 1 - ((2 * m : ℕ) : ℝ) / (C - 1)) ?_ (sub_le_self _ (by positivity)) fun y hy ↦ ?_
    · rw [sub_nonneg, div_le_one hC1]
      linarith
    · exact add_mul_mul_one_sub_pow_le hCν hy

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
