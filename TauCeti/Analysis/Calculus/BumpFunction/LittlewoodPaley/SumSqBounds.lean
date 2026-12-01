/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Sums of squares of Littlewood–Paley cutoffs for a narrow bump function

Let `φ` be a bump function with `φ.rOut ≤ 2 φ.rIn`, such as a radial bump equal to `1` on the unit
ball and supported in the ball of radius `2`. Then at each point `ξ ≠ 0` at most two consecutive
Littlewood–Paley cutoffs `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` are nonzero: if
`2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, then `ψⱼ ξ = φ (2^{-j} ξ)` and `ψ_{j+1} ξ = 1 - φ (2^{-j} ξ)`.
Both are nonnegative and they sum to `1`, so the sum of squares `Ψ ξ = ∑ⱼ ψⱼ ξ ²`
(`ContDiffBump.sumSqLittlewoodPaley`) satisfies

`1/2 ≤ Ψ ξ ≤ 1`

(`ContDiffBump.inv_two_le_sumSqLittlewoodPaley`, `ContDiffBump.sumSqLittlewoodPaley_le_one`), and
both bounds are attained: `Ψ = 1` on the spheres of radius `2^j φ.rIn`
(`ContDiffBump.sumSqLittlewoodPaley_eq_one_of_norm_eq`), and `Ψ = 1/2` where `φ = 1/2`
(`ContDiffBump.exists_rIn_lt_norm_and_sumSqLittlewoodPaley_eq_inv_two`). The same bounds hold for
the inhomogeneous partition `ψ₀ = φ, ψ₁, ψ₂, …`, whose sum of squares is `1` on the closed ball of
radius `φ.rIn` and agrees with `Ψ` outside it
(`ContDiffBump.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley`).

By Plancherel's theorem, `1/2` and `1` are then the optimal constants in the `L²` Littlewood–Paley
inequality `‖f‖₂² / 2 ≤ ∑ⱼ ‖Pⱼ f‖₂² ≤ ‖f‖₂²`
(`TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction`): the cutoffs sum to `1`, but their
squares do not. Without `φ.rOut ≤ 2 φ.rIn` more than two cutoffs may overlap, and a cutoff may
take negative values.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.1.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open Metric Set TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  (φ : ContDiffBump (0 : E))

/-- If `φ.rOut ≤ 2 φ.rIn`, every cutoff `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` is nonnegative: where
`φ (2^{1-j} ξ) ≠ 0`, the point `2^{-j} ξ` lies in the closed ball of radius `φ.rIn`, on which
`φ = 1`. -/
theorem littlewoodPaley_nonneg (hφ : φ.rOut ≤ 2 * φ.rIn) (j : ℤ) (ξ : E) :
    0 ≤ φ.littlewoodPaley j ξ := by
  have h2 : (2 : ℝ) ^ (j - 1) * 2 = 2 ^ j := by
    rw [zpow_sub_one₀ two_ne_zero, inv_mul_cancel_right₀ two_ne_zero]
  rw [littlewoodPaley_apply, sub_nonneg]
  by_cases h : φ.rOut ≤ ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖
  · rw [φ.zero_of_le_dist (by rwa [dist_zero_right])]
    exact φ.nonneg
  · rw [φ.one_of_mem_closedBall (x := ((2 : ℝ) ^ j)⁻¹ • ξ)]
    · exact φ.le_one
    rw [not_le, norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
      div_lt_iff₀ (zpow_pos two_pos _)] at h
    rw [mem_closedBall_zero_iff, norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
      div_le_iff₀ (zpow_pos two_pos _), ← h2]
    nlinarith [zpow_pos (two_pos (α := ℝ)) (j - 1)]

/-- If `φ.rOut ≤ 2 φ.rIn` and `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, then `ψⱼ ξ = φ (2^{-j} ξ)` and
`ψ_{j+1} ξ = 1 - φ (2^{-j} ξ)`: the outer terms `φ (2^{1-j} ξ)` and `φ (2^{-j-1} ξ)` are `0`
and `1`. -/
private theorem littlewoodPaley_eq_and_littlewoodPaley_add_one_eq (hφ : φ.rOut ≤ 2 * φ.rIn)
    {j : ℤ} {ξ : E} (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.littlewoodPaley j ξ = φ (((2 : ℝ) ^ j)⁻¹ • ξ) ∧
      φ.littlewoodPaley (j + 1) ξ = 1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  have h2 : (2 : ℝ) ^ (j - 1) * 2 = 2 ^ j := by
    rw [zpow_sub_one₀ two_ne_zero, inv_mul_cancel_right₀ two_ne_zero]
  have hout : φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ) = 0 := by
    refine φ.zero_of_le_dist ?_
    rw [dist_zero_right, norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
      le_div_iff₀ (zpow_pos two_pos _)]
    calc φ.rOut * 2 ^ (j - 1) ≤ 2 * φ.rIn * 2 ^ (j - 1) := by gcongr
      _ = 2 ^ j * φ.rIn := by rw [← h2]; ring
      _ ≤ ‖ξ‖ := h₁
  have hin : φ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) = 1 := by
    refine φ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
      div_le_iff₀ (zpow_pos two_pos _), mul_comm]
    exact h₂
  refine ⟨by rw [littlewoodPaley_apply, hout, sub_zero], ?_⟩
  rw [littlewoodPaley_apply, add_sub_cancel_right, hin]

/-- If `φ.rOut ≤ 2 φ.rIn` and `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, then only the cutoffs `ψⱼ` and
`ψ_{j+1}` can be nonzero at `ξ`. -/
theorem littlewoodPaley_eq_zero_of_ne_of_ne_add_one (hφ : φ.rOut ≤ 2 * φ.rIn) {j k : ℤ} {ξ : E}
    (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (hk : k ≠ j)
    (hk' : k ≠ j + 1) : φ.littlewoodPaley k ξ = 0 := by
  have h2 : (2 : ℝ) ^ (j - 1) * 2 = 2 ^ j := by
    rw [zpow_sub_one₀ two_ne_zero, inv_mul_cancel_right₀ two_ne_zero]
  refine φ.littlewoodPaley_eq_zero_of_notMem_Ioc (a := j - 1) ?_ h₂ ?_
  · calc 2 ^ (j - 1) * φ.rOut ≤ 2 ^ (j - 1) * (2 * φ.rIn) := by gcongr
      _ = 2 ^ j * φ.rIn := by rw [← h2]; ring
      _ ≤ ‖ξ‖ := h₁
  · rw [Finset.mem_Ioc]
    omega

/-- If `φ.rOut ≤ 2 φ.rIn` and `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, the two cutoffs `ψⱼ` and `ψ_{j+1}`
that can be nonzero at `ξ` sum to `1` there. -/
theorem littlewoodPaley_add_littlewoodPaley_add_one (hφ : φ.rOut ≤ 2 * φ.rIn) {j : ℤ} {ξ : E}
    (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.littlewoodPaley j ξ + φ.littlewoodPaley (j + 1) ξ = 1 := by
  obtain ⟨hj, hj'⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ h₁ h₂
  rw [hj, hj', add_sub_cancel]

/-- If `φ.rOut ≤ 2 φ.rIn` and `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, the sum of squares of the cutoffs
at `ξ` has the two terms `ψⱼ ξ ²` and `ψ_{j+1} ξ ²`. -/
theorem sumSqLittlewoodPaley_eq_sq_add_sq (hφ : φ.rOut ≤ 2 * φ.rIn) {j : ℤ} {ξ : E}
    (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.sumSqLittlewoodPaley ξ = φ.littlewoodPaley j ξ ^ 2 + φ.littlewoodPaley (j + 1) ξ ^ 2 := by
  rw [φ.sumSqLittlewoodPaley_eq_sum (s := {j, j + 1}) fun k hk ↦
      φ.littlewoodPaley_eq_zero_of_ne_of_ne_add_one hφ h₁ h₂ (by simp_all) (by simp_all),
    Finset.sum_pair (by omega)]

omit [NormedSpace ℝ E] [HasContDiffBump E] in
/-- Some `j` has `2^j φ.rIn ≤ ‖ξ‖ < 2^{j+1} φ.rIn`, for `ξ ≠ 0`. -/
private theorem exists_two_zpow_mul_rIn_le_norm {ξ : E} (hξ : ξ ≠ 0) :
    ∃ j : ℤ, 2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 ^ (j + 1) * φ.rIn := by
  obtain ⟨j, hj₁, hj₂⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.2 hξ) φ.rIn_pos)
    (one_lt_two (α := ℝ))
  exact ⟨j, (le_div_iff₀ φ.rIn_pos).1 hj₁, (div_lt_iff₀ φ.rIn_pos).1 hj₂⟩

/-- If `φ.rOut ≤ 2 φ.rIn`, the sum of squares of the cutoffs is at most `1`: at each point at most
two of them are nonzero, both nonnegative and summing to `1`. -/
theorem sumSqLittlewoodPaley_le_one (hφ : φ.rOut ≤ 2 * φ.rIn) (ξ : E) :
    φ.sumSqLittlewoodPaley ξ ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [φ.sumSqLittlewoodPaley_eq_sum (s := ∅) fun j _ ↦ φ.littlewoodPaley_apply_zero j,
      Finset.sum_empty]
    exact zero_le_one
  obtain ⟨j, h₁, h₂⟩ := φ.exists_two_zpow_mul_rIn_le_norm hξ
  replace h₂ := h₂.le
  have := φ.littlewoodPaley_add_littlewoodPaley_add_one hφ h₁ h₂
  have := φ.littlewoodPaley_nonneg hφ j ξ
  have := φ.littlewoodPaley_nonneg hφ (j + 1) ξ
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂]
  nlinarith

/-- If `φ.rOut ≤ 2 φ.rIn`, the sum of squares of the cutoffs is at least `1/2` away from the
origin: at each point at most two of them are nonzero, and they sum to `1`. -/
theorem inv_two_le_sumSqLittlewoodPaley (hφ : φ.rOut ≤ 2 * φ.rIn) {ξ : E} (hξ : ξ ≠ 0) :
    2⁻¹ ≤ φ.sumSqLittlewoodPaley ξ := by
  obtain ⟨j, h₁, h₂⟩ := φ.exists_two_zpow_mul_rIn_le_norm hξ
  replace h₂ := h₂.le
  have := φ.littlewoodPaley_add_littlewoodPaley_add_one hφ h₁ h₂
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂]
  nlinarith [sq_nonneg (φ.littlewoodPaley j ξ - φ.littlewoodPaley (j + 1) ξ)]

/-- If `φ.rOut ≤ 2 φ.rIn`, the sum of squares of the cutoffs is `1` on each sphere of radius
`2^j φ.rIn`, where `ψⱼ = 1` is the only nonzero cutoff. -/
theorem sumSqLittlewoodPaley_eq_one_of_norm_eq (hφ : φ.rOut ≤ 2 * φ.rIn) {j : ℤ} {ξ : E}
    (hξ : ‖ξ‖ = 2 ^ j * φ.rIn) : φ.sumSqLittlewoodPaley ξ = 1 := by
  have h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn := by
    rw [hξ, zpow_add_one₀ two_ne_zero]
    nlinarith [zpow_pos (two_pos (α := ℝ)) j, φ.rIn_pos]
  have hone : φ (((2 : ℝ) ^ j)⁻¹ • ξ) = 1 := by
    refine φ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
      div_le_iff₀ (zpow_pos two_pos _), mul_comm, hξ]
  obtain ⟨hj, hj'⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ hξ.ge h₂
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ hξ.ge h₂, hj, hj', hone]
  norm_num

/-- If `φ.rOut ≤ 2 φ.rIn`, on a nontrivial space the sum of squares of the cutoffs takes the value
`1/2`, at a point of norm greater than `φ.rIn`: where `φ = 1/2`, on the annulus
`φ.rIn < ‖ξ‖ < φ.rOut`, the two nonzero cutoffs are both `1/2`. -/
theorem exists_rIn_lt_norm_and_sumSqLittlewoodPaley_eq_inv_two [Nontrivial E]
    (hφ : φ.rOut ≤ 2 * φ.rIn) : ∃ ξ : E, φ.rIn < ‖ξ‖ ∧ φ.sumSqLittlewoodPaley ξ = 2⁻¹ := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖t • v‖ = t := fun t ht ↦ by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht]
  have hφrIn : φ (φ.rIn • v) = 1 :=
    φ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hnorm _ φ.rIn_pos.le])
  -- Along the ray through `v`, `φ` passes from `1` at `φ.rIn` to `0` at `φ.rOut`.
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ : ∃ t ∈ Icc φ.rIn φ.rOut, φ (t • v) = 2⁻¹ := by
    refine intermediate_value_Icc' (f := fun t : ℝ ↦ φ (t • v)) φ.rIn_lt_rOut.le
      (φ.continuous.comp (continuous_id.smul continuous_const)).continuousOn ⟨?_, ?_⟩
    · rw [φ.zero_of_le_dist (by rw [dist_zero_right, hnorm _ φ.rOut_pos.le])]
      norm_num
    · rw [hφrIn]
      norm_num
  have ht₀ : 0 ≤ t := φ.rIn_pos.le.trans ht₁
  have hlt : φ.rIn < t := lt_of_le_of_ne ht₁ fun h ↦ by
    rw [← h, hφrIn] at ht
    norm_num at ht
  have h₁ : 2 ^ (0 : ℤ) * φ.rIn ≤ ‖t • v‖ := by
    rw [hnorm t ht₀, zpow_zero, one_mul]
    exact ht₁
  have h₂ : ‖t • v‖ ≤ 2 ^ ((0 : ℤ) + 1) * φ.rIn := by
    rw [hnorm t ht₀, zero_add, zpow_one]
    exact ht₂.trans hφ
  obtain ⟨h0, h1⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ h₁ h₂
  rw [zpow_zero, inv_one, one_smul, ht] at h0 h1
  refine ⟨t • v, by rwa [hnorm t ht₀], ?_⟩
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂, h0, h1]
  norm_num

/-- If `φ.rOut ≤ 2 φ.rIn` and `φ.rIn ≤ ‖ξ‖`, the squares of the pieces of the inhomogeneous
partition sum at `ξ` to the sum of squares `Ψ ξ` of the homogeneous cutoffs: the low-frequency
piece `φ` agrees there with `ψ₀`, and the cutoffs `ψⱼ` with `j < 0` vanish. -/
theorem tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley (hφ : φ.rOut ≤ 2 * φ.rIn)
    {ξ : E} (hξ : φ.rIn ≤ ‖ξ‖) :
    ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 = φ.sumSqLittlewoodPaley ξ := by
  obtain ⟨j, h₁, h₂⟩ := φ.exists_two_zpow_mul_rIn_le_norm (norm_pos_iff.1 (φ.rIn_pos.trans_le hξ))
  -- The scale `j` is nonnegative, since `2^{j+1} φ.rIn ≥ ‖ξ‖ ≥ φ.rIn`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := by
    refine Int.eq_ofNat_of_zero_le ?_
    by_contra! hj
    have : (2 : ℝ) ^ (j + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    nlinarith [φ.rIn_pos]
  replace h₂ := h₂.le
  obtain ⟨hn, -⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ h₁ h₂
  -- Only the pieces of indices `n` and `n + 1` can be nonzero, and they are `ψₙ` and `ψ_{n+1}`.
  have hpiece : φ.inhomogeneousLittlewoodPaley n ξ = φ.littlewoodPaley n ξ := by
    rcases n with _ | n
    · rw [inhomogeneousLittlewoodPaley_zero, hn]
      simp
    · rw [inhomogeneousLittlewoodPaley_succ]
  have hzero : ∀ k ∉ ({n, n + 1} : Finset ℕ), φ.inhomogeneousLittlewoodPaley k ξ = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases k with _ | k
    · -- Here `n ≥ 1`, so `‖ξ‖ ≥ 2 φ.rIn ≥ φ.rOut`, where `φ` vanishes.
      have h2n : (2 : ℝ) ≤ 2 ^ (n : ℤ) := by
        rw [zpow_natCast]
        exact le_self_pow₀ one_le_two (by omega)
      rw [inhomogeneousLittlewoodPaley_zero, φ.zero_of_le_dist]
      rw [dist_zero_right]
      nlinarith [φ.rIn_pos]
    · rw [inhomogeneousLittlewoodPaley_succ]
      exact φ.littlewoodPaley_eq_zero_of_ne_of_ne_add_one hφ h₁ h₂ (by omega) (by omega)
  rw [tsum_eq_sum (s := {n, n + 1}) fun k hk ↦ by rw [hzero k hk, sq, zero_mul],
    Finset.sum_pair (by omega), hpiece, inhomogeneousLittlewoodPaley_succ,
    φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂, Nat.cast_add, Nat.cast_one]

/-- On the closed ball of radius `φ.rIn` the squares of the pieces of the inhomogeneous partition
sum to `1`: there the low-frequency piece `φ` is `1` and every other piece vanishes. -/
theorem tsum_inhomogeneousLittlewoodPaley_sq_eq_one {ξ : E} (hξ : ‖ξ‖ ≤ φ.rIn) :
    ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 = 1 := by
  rw [tsum_eq_single 0 fun j hj ↦ by
      rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le (N := 0) (by omega)
        (by simpa using hξ), sq, zero_mul],
    inhomogeneousLittlewoodPaley_zero, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ),
    one_pow]

/-- If `φ.rOut ≤ 2 φ.rIn`, the squares of the pieces of the inhomogeneous partition sum to at most
`1` at every point. -/
theorem tsum_inhomogeneousLittlewoodPaley_sq_le_one (hφ : φ.rOut ≤ 2 * φ.rIn) (ξ : E) :
    ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 ≤ 1 := by
  rcases le_total ‖ξ‖ φ.rIn with hξ | hξ
  · exact (φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_one hξ).le
  · rw [φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley hφ hξ]
    exact φ.sumSqLittlewoodPaley_le_one hφ ξ

/-- If `φ.rOut ≤ 2 φ.rIn`, the squares of the pieces of the inhomogeneous partition sum to at least
`1/2` at every point. -/
theorem inv_two_le_tsum_inhomogeneousLittlewoodPaley_sq (hφ : φ.rOut ≤ 2 * φ.rIn) (ξ : E) :
    2⁻¹ ≤ ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
  rcases le_total ‖ξ‖ φ.rIn with hξ | hξ
  · rw [φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_one hξ]
    norm_num
  · rw [φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley hφ hξ]
    exact φ.inv_two_le_sumSqLittlewoodPaley hφ (norm_pos_iff.1 (φ.rIn_pos.trans_le hξ))

end ContDiffBump
