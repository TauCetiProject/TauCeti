/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Data.Nat.Interval

/-!
# Enlarged Littlewood–Paley cutoffs

For a smooth bump function `φ : E → ℝ` and its inhomogeneous Littlewood–Paley partition
`ψ₀ = φ, ψ₁, ψ₂, …` (`ContDiffBump.inhomogeneousLittlewoodPaley`), the **enlarged Littlewood–Paley
cutoff** of width `L` at scale `j` is the sum

`Ψⱼ = ∑_{j + 1 - L ≤ k < j + L} ψₖ`

of the pieces whose indices lie within `L` of `j`. When pieces whose indices differ by at least `L`
have disjoint supports, `Ψⱼ` is a smooth cutoff equal to `1` on the support of `ψⱼ` (and even on a
neighbourhood of the annulus carrying `ψⱼ`, for a slightly larger width), supported in a slightly
larger ball or annulus, taking values in `[-1, 1]`, with bounded sums of squares and the same
rescaled derivative bounds `O(2^{-jk})`. It localizes Fourier multipliers and pseudodifferential
operators to the frequencies of a single block.

## Main declarations

* `ContDiffBump.enlargedLittlewoodPaley`: the enlarged cutoffs `Ψⱼ`, sums of the neighbouring
  pieces.
* `ContDiffBump.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley`: `Ψⱼ ψⱼ = ψⱼ`.
* `ContDiffBump.enlargedLittlewoodPaley_eq_one` and
  `ContDiffBump.exists_tsupport_enlargedLittlewoodPaley_sub_one_subset`: for a width depending only
  on `φ`, `Ψⱼ` is `1` on a neighbourhood of the annulus carrying `ψⱼ`.
* `ContDiffBump.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley` and
  `ContDiffBump.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_enlargedLittlewoodPaley`: on the
  support of `Ψⱼ`, `1 + ‖ξ‖ ^ 2` is comparable to `4^j` uniformly in `j`.
* `ContDiffBump.abs_enlargedLittlewoodPaley_le_one` and
  `ContDiffBump.exists_sum_sq_enlargedLittlewoodPaley_le`: the enlarged cutoffs take values in
  `[-1, 1]` and have bounded sums of squares.
* `ContDiffBump.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le`: the uniform rescaled
  derivative bounds for the enlarged cutoffs.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open Metric Set TauCeti
open scoped ContDiff

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section HasContDiffBump

variable [HasContDiffBump E] (φ : ContDiffBump (0 : E))

/-- The **enlarged Littlewood–Paley cutoff** `Ψⱼ = ∑_{j + 1 - L ≤ k < j + L} ψₖ`, the sum of the
pieces of the inhomogeneous partition whose indices are within `L` of `j`. It is supported in the
ball of radius `2^{j+L} φ.rOut`, and for `j ≥ L` outside the ball of radius `2^{j-L} φ.rIn`. When
the pieces whose indices differ by at least `L` have disjoint supports, as for the `L` of
`exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ`, it equals `1` on the support of `ψⱼ`
(`enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley`), so that the Fourier multiplier
`Δ'ⱼ` by `Ψⱼ` satisfies `Δ'ⱼ Δⱼ = Δⱼ`. -/
noncomputable def enlargedLittlewoodPaley (L j : ℕ) (ξ : E) : ℝ :=
  ∑ k ∈ Finset.Ico (j + 1 - L) (j + L), φ.inhomogeneousLittlewoodPaley k ξ

/-- Unfolding `ContDiffBump.enlargedLittlewoodPaley`. -/
theorem enlargedLittlewoodPaley_apply (L j : ℕ) (ξ : E) :
    φ.enlargedLittlewoodPaley L j ξ =
      ∑ k ∈ Finset.Ico (j + 1 - L) (j + L), φ.inhomogeneousLittlewoodPaley k ξ :=
  (rfl)

/-- **The enlarged cutoff is `1` on the support of `ψⱼ`.** If the pieces of the inhomogeneous
partition whose indices differ by at least `L` have disjoint supports, then `Ψⱼ ψⱼ = ψⱼ`. -/
theorem enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) (ξ : E) :
    φ.enlargedLittlewoodPaley L j ξ * φ.inhomogeneousLittlewoodPaley j ξ =
      φ.inhomogeneousLittlewoodPaley j ξ := by
  rw [enlargedLittlewoodPaley_apply]
  refine sum_mul_eq_right_of_mul_eq_zero (e := Nat.cast)
    (fun j k h ↦ hL j k (by exact_mod_cast h) ξ)
    (fun _ ↦ φ.hasSum_inhomogeneousLittlewoodPaley ξ) fun k hk ↦ ?_
  rw [abs_sub_lt_iff] at hk
  rw [Finset.mem_Ico]
  omega

/-- Each enlarged cutoff is smooth. -/
@[fun_prop]
theorem contDiff_enlargedLittlewoodPaley {n : ℕ∞} (L j : ℕ) :
    ContDiff ℝ n (φ.enlargedLittlewoodPaley L j) := by
  simp_rw [funext (φ.enlargedLittlewoodPaley_apply L j)]
  exact ContDiff.sum fun k _ ↦ φ.contDiff_inhomogeneousLittlewoodPaley k

/-- The enlarged cutoff `Ψⱼ` vanishes outside the open ball of radius `2^{j+L} φ.rOut`. -/
theorem enlargedLittlewoodPaley_eq_zero_of_le_norm {L j : ℕ} {ξ : E}
    (hξ : 2 ^ (j + L) * φ.rOut ≤ ‖ξ‖) : φ.enlargedLittlewoodPaley L j ξ = 0 := by
  rw [enlargedLittlewoodPaley_apply]
  refine Finset.sum_eq_zero fun k hk ↦ φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm ?_
  refine le_trans ?_ hξ
  gcongr
  · exact φ.rOut_pos.le
  · exact one_le_two
  · exact (Finset.mem_Ico.1 hk).2.le

/-- For `j ≥ L`, the enlarged cutoff `Ψⱼ` vanishes on the closed ball of radius
`2^{j-L} φ.rIn`. -/
theorem enlargedLittlewoodPaley_eq_zero_of_norm_le {L j : ℕ} (hLj : L ≤ j) {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ (j - L) * φ.rIn) : φ.enlargedLittlewoodPaley L j ξ = 0 := by
  rw [enlargedLittlewoodPaley_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
    Nat.exists_eq_add_one.2 (by have := (Finset.mem_Ico.1 hk).1; omega)
  refine φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (hξ.trans ?_)
  gcongr
  · exact φ.rIn_pos.le
  · exact one_le_two
  · have := (Finset.mem_Ico.1 hk).1
    omega

/-- The enlarged cutoff `Ψⱼ` is supported in the closed ball of radius `2^{j+L} φ.rOut`. -/
theorem tsupport_enlargedLittlewoodPaley_subset (L j : ℕ) :
    tsupport (φ.enlargedLittlewoodPaley L j) ⊆ closedBall 0 (2 ^ (j + L) * φ.rOut) :=
  closure_minimal (fun _ hξ ↦ mem_closedBall_zero_iff.2 (not_lt.1 fun h ↦
    hξ (φ.enlargedLittlewoodPaley_eq_zero_of_le_norm h.le))) isClosed_closedBall

/-- For `j ≥ L`, the enlarged cutoff `Ψⱼ` is supported where `2^{j-L} φ.rIn ≤ ‖ξ‖`. -/
theorem tsupport_enlargedLittlewoodPaley_subset_of_le {L j : ℕ} (hLj : L ≤ j) :
    tsupport (φ.enlargedLittlewoodPaley L j) ⊆ {ξ | 2 ^ (j - L) * φ.rIn ≤ ‖ξ‖} :=
  closure_minimal (fun _ hξ ↦ not_lt.1 fun h ↦
    hξ (φ.enlargedLittlewoodPaley_eq_zero_of_norm_le hLj h.le))
    (isClosed_le continuous_const continuous_norm)

/-- The enlarged cutoff `Ψₖ` of width `L₀ + 3` is `1` on the annulus
`2^k φ.rIn / 4 < ‖ξ‖ < 2^{k+1} φ.rOut` (on the ball `‖ξ‖ < 2 φ.rOut` for `k = 0`), as soon as
`φ.rOut < 2^{L₀} φ.rIn`. -/
theorem enlargedLittlewoodPaley_eq_one {L₀ : ℕ} (hL₀ : φ.rOut < 2 ^ L₀ * φ.rIn) {k : ℕ}
    {ξ : E} (hup : ‖ξ‖ < 2 ^ (k + 1) * φ.rOut)
    (hlow : k ≠ 0 → 2 ^ k * φ.rIn / 4 < ‖ξ‖) : φ.enlargedLittlewoodPaley (L₀ + 3) k ξ = 1 := by
  have hrIn := φ.rIn_pos
  have hφ1 : φ (((2 : ℝ) ^ (k + L₀ + 2))⁻¹ • ξ) = 1 := by
    refine φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_le_iff₀ (by positivity)]
    calc ‖ξ‖ ≤ 2 ^ (k + 1) * φ.rOut := hup.le
      _ ≤ 2 ^ (k + 1) * (2 ^ L₀ * φ.rIn) := by gcongr
      _ ≤ 2 * (2 ^ (k + 1) * (2 ^ L₀ * φ.rIn)) := le_mul_of_one_le_left (by positivity) one_le_two
      _ = 2 ^ (k + L₀ + 2) * φ.rIn := by ring
  rw [enlargedLittlewoodPaley_apply, Finset.sum_Ico_eq_sub _ (by omega),
    show k + (L₀ + 3) = (k + L₀ + 2) + 1 by omega, φ.sum_inhomogeneousLittlewoodPaley_range, hφ1]
  rcases le_or_gt k (L₀ + 2) with hk | hk
  · simp [show k + 1 - (L₀ + 3) = 0 by omega]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + L₀ + 3 := ⟨k - (L₀ + 3), by omega⟩
  rw [show j + L₀ + 3 + 1 - (L₀ + 3) = j + 1 by omega, φ.sum_inhomogeneousLittlewoodPaley_range,
    φ.zero_of_le_dist, sub_zero]
  rw [dist_zero_right, norm_smul, norm_inv, norm_pow, Real.norm_two,
    le_inv_mul_iff₀ (by positivity)]
  calc 2 ^ j * φ.rOut ≤ 2 ^ j * (2 ^ L₀ * φ.rIn) := by gcongr
    _ ≤ 2 * (2 ^ j * (2 ^ L₀ * φ.rIn)) := le_mul_of_one_le_left (by positivity) one_le_two
    _ = 2 ^ (j + L₀ + 3) * φ.rIn / 4 := by ring
    _ ≤ ‖ξ‖ := (hlow (by omega)).le

/-- **The enlarged cutoff is `1` near the support of `ψₖ`**, for a width `L` depending only on
`φ`: `Ψₖ - 1` is supported in the union of the complement of the closed ball of radius
`2^k φ.rOut` and, for `k ≥ 1`, the open ball of radius `2^k φ.rIn / 2`. -/
theorem exists_tsupport_enlargedLittlewoodPaley_sub_one_subset :
    ∃ L : ℕ, ∀ k, tsupport (fun ξ ↦ φ.enlargedLittlewoodPaley L k ξ - 1) ⊆
      (closedBall 0 (2 ^ k * φ.rOut))ᶜ ∪ {ξ | k ≠ 0 ∧ ‖ξ‖ < 2 ^ k * φ.rIn / 2} := by
  obtain ⟨L₀, hL₀⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  have hrIn := φ.rIn_pos
  have hrOut := φ.rOut_pos
  refine ⟨L₀ + 3, fun k ↦ ?_⟩
  set U : Set E := ball 0 (2 ^ (k + 1) * φ.rOut) ∩
    (if k = 0 then univ else (closedBall 0 (2 ^ k * φ.rIn / 4))ᶜ)
  have hU : IsOpen U := isOpen_ball.inter (by split_ifs <;> simp [isOpen_univ, isClosed_closedBall])
  -- The enlarged cutoff is `1` on `U`.
  have h1 (ξ : E) (hξ : ξ ∈ U) : φ.enlargedLittlewoodPaley (L₀ + 3) k ξ = 1 :=
    φ.enlargedLittlewoodPaley_eq_one hL₀ (mem_ball_zero_iff.1 hξ.1) fun hk ↦ by
      have h := hξ.2
      rw [ite_eq_right hk] at h
      simpa using h
  -- `U` contains the support of `ψₖ`.
  have h2 : Uᶜ ⊆ (closedBall 0 (2 ^ k * φ.rOut))ᶜ ∪ {ξ | k ≠ 0 ∧ ‖ξ‖ < 2 ^ k * φ.rIn / 2} := by
    intro ξ hξ
    simp only [U, mem_compl_iff, mem_inter_iff, not_and_or, mem_ball_zero_iff, not_lt] at hξ
    rcases hξ with hξ | hξ
    · left
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      calc 2 ^ k * φ.rOut < 2 ^ (k + 1) * φ.rOut := by
            rw [pow_succ]
            nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
        _ ≤ ‖ξ‖ := hξ
    · rcases eq_or_ne k 0 with rfl | hk
      · simp at hξ
      · rw [ite_eq_right hk, mem_compl_iff, not_not, mem_closedBall_zero_iff] at hξ
        have : 0 < 2 ^ k * φ.rIn := by positivity
        exact Or.inr ⟨hk, by linarith⟩
  refine (closure_minimal (fun ξ hξ ↦ ?_) hU.isClosed_compl).trans h2
  intro hξU
  exact hξ (by simp [h1 ξ hξU])

/-- On the support of the enlarged cutoff `Ψⱼ`, the Japanese bracket is comparable to `2^j`:
`a 4^j ≤ 1 + ‖ξ‖ ^ 2 ≤ b 4^j` with `a > 0` and `b` independent of `j`. -/
theorem exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley (L : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℕ), ∀ ξ ∈ tsupport (φ.enlargedLittlewoodPaley L j),
      a * (2 ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * (2 ^ j) ^ 2 := by
  refine ⟨min 1 (φ.rIn ^ 2) / (2 ^ L) ^ 2, 1 + (2 ^ L * φ.rOut) ^ 2,
    div_pos (lt_min one_pos (pow_pos φ.rIn_pos 2)) (by positivity), fun j ξ hξ ↦ ⟨?_, ?_⟩⟩
  · rcases lt_or_ge j L with hjL | hLj
    · -- Low frequencies: `a 4^j ≤ 4^(j - L) ≤ 1`.
      have : min 1 (φ.rIn ^ 2) / (2 ^ L) ^ 2 * (2 ^ j) ^ 2 ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        calc min 1 (φ.rIn ^ 2) * (2 ^ j) ^ 2 ≤ 1 * (2 ^ L) ^ 2 := by
              gcongr
              · exact min_le_left _ _
              · exact one_le_two
          _ = (2 ^ L) ^ 2 := one_mul _
      nlinarith [sq_nonneg ‖ξ‖]
    · -- High frequencies: `‖ξ‖ ≥ 2^(j - L) φ.rIn` on the support.
      have hξ' : 2 ^ (j - L) * φ.rIn ≤ ‖ξ‖ := φ.tsupport_enlargedLittlewoodPaley_subset_of_le hLj hξ
      have hj : (2 : ℝ) ^ j = 2 ^ (j - L) * 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hLj]
      calc min 1 (φ.rIn ^ 2) / (2 ^ L) ^ 2 * (2 ^ j) ^ 2
          ≤ φ.rIn ^ 2 / (2 ^ L) ^ 2 * (2 ^ j) ^ 2 := by
            gcongr
            exact min_le_right _ _
        _ = (2 ^ (j - L) * φ.rIn) ^ 2 := by
            rw [hj]
            field_simp
        _ ≤ ‖ξ‖ ^ 2 := by
            gcongr
            exact mul_nonneg (by positivity) φ.rIn_pos.le
        _ ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_left zero_le_one
  · have hξ' := mem_closedBall_zero_iff.1 (φ.tsupport_enlargedLittlewoodPaley_subset L j hξ)
    have h1 : (1 : ℝ) ≤ (2 ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
    calc 1 + ‖ξ‖ ^ 2 ≤ (2 ^ j) ^ 2 + (2 ^ (j + L) * φ.rOut) ^ 2 := by gcongr
      _ = (1 + (2 ^ L * φ.rOut) ^ 2) * (2 ^ j) ^ 2 := by
          rw [pow_add]
          ring

/-- On the support of the enlarged cutoff `Ψⱼ`, every power `(1 + ‖ξ‖ ^ 2) ^ (t / 2)` is bounded by
a constant independent of `j` times `(2^j) ^ t`, as on the support of `ψⱼ`
(`exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley`). -/
theorem exists_one_add_norm_sq_rpow_le_of_mem_tsupport_enlargedLittlewoodPaley (L : ℕ) (t : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (j : ℕ) (ξ : E), ξ ∈ tsupport (φ.enlargedLittlewoodPaley L j) →
      (1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ c * ((2 : ℝ) ^ j) ^ t := by
  obtain ⟨a, b, ha, hab⟩ := φ.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley L
  refine ⟨max (a ^ (t / 2)) (b ^ (t / 2)), le_max_of_le_left (Real.rpow_nonneg ha.le _),
    fun j ξ hξ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hab j ξ hξ
  have hN : (0 : ℝ) < (2 ^ j) ^ 2 := by positivity
  have hb : 0 < b := pos_of_mul_pos_left ((mul_pos ha hN).trans_le (h1.trans h2)) hN.le
  -- `((2^j)^2)^{t/2} = (2^j)^t`.
  have hpow : ((2 : ℝ) ^ j) ^ t = (((2 : ℝ) ^ j) ^ 2) ^ (t / 2) := by
    rw [← Real.rpow_natCast (_ ^ j), ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hpow]
  rcases le_total 0 t with ht | ht
  · calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ (b * (2 ^ j) ^ 2) ^ (t / 2) :=
          Real.rpow_le_rpow (by positivity) h2 (by linarith)
      _ = b ^ (t / 2) * ((2 ^ j) ^ 2) ^ (t / 2) := Real.mul_rpow hb.le hN.le
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ (a * (2 ^ j) ^ 2) ^ (t / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = a ^ (t / 2) * ((2 ^ j) ^ 2) ^ (t / 2) := Real.mul_rpow ha.le hN.le
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- Every enlarged cutoff `Ψⱼ` takes values in `[-1, 1]`: it is the difference
`φ (2^{1-j-L} ξ) - φ (2^{L-j} ξ)` of two values of `φ`, the second one absent for `j < L`. -/
theorem abs_enlargedLittlewoodPaley_le_one (L j : ℕ) (ξ : E) :
    |φ.enlargedLittlewoodPaley L j ξ| ≤ 1 := by
  -- The partial sums `∑_{k < N} ψₖ` of the partition take values in `[0, 1]`.
  have hrange : ∀ N, 0 ≤ ∑ k ∈ Finset.range N, φ.inhomogeneousLittlewoodPaley k ξ ∧
      ∑ k ∈ Finset.range N, φ.inhomogeneousLittlewoodPaley k ξ ≤ 1 := by
    rintro (_ | N)
    · simp
    · rw [φ.sum_inhomogeneousLittlewoodPaley_range]
      exact ⟨φ.nonneg, φ.le_one⟩
  rw [enlargedLittlewoodPaley_apply]
  by_cases hL : j + 1 - L ≤ j + L
  · rw [Finset.sum_Ico_eq_sub _ hL, abs_sub_le_iff]
    obtain ⟨h₁, h₂⟩ := hrange (j + L)
    obtain ⟨h₃, h₄⟩ := hrange (j + 1 - L)
    constructor <;> linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact zero_le_one

/-- **Bounded sum of squares of the enlarged cutoffs.** For every width `L` there is `L'` with
`∑ⱼ Ψⱼ ξ ² ≤ L'` for every `ξ`, over any finite set of indices: if the pieces whose indices differ
by at least `L₀` have disjoint supports, then `Ψⱼ Ψₖ = 0` for `k ≥ j + 2L + L₀`, and every `Ψⱼ`
lies in `[-1, 1]`. -/
theorem exists_sum_sq_enlargedLittlewoodPaley_le (L : ℕ) :
    ∃ L' : ℕ, ∀ (s : Finset ℕ) (ξ : E), ∑ j ∈ s, φ.enlargedLittlewoodPaley L j ξ ^ 2 ≤ L' := by
  obtain ⟨L₀, hL₀⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  refine ⟨2 * L + L₀, fun s ξ ↦ sum_sq_le_of_mul_eq_zero (e := Nat.cast) Nat.cast_injective
    (fun j k hjk ↦ ?_) (φ.abs_enlargedLittlewoodPaley_le_one L · ξ) s⟩
  simp only [enlargedLittlewoodPaley_apply, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ hL₀ a b ?_ ξ
  rw [Finset.mem_Ico] at ha hb
  have : (j : ℤ) + (2 * L + L₀ : ℕ) ≤ k := hjk
  omega

end HasContDiffBump

section FiniteDimensional

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E))

/-- Each enlarged cutoff is compactly supported. -/
theorem hasCompactSupport_enlargedLittlewoodPaley (L j : ℕ) :
    HasCompactSupport (φ.enlargedLittlewoodPaley L j) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (φ.tsupport_enlargedLittlewoodPaley_subset L j)

/-- Each enlarged cutoff has temperate growth, so it is a Fourier multiplier on Schwartz functions
and on tempered distributions. -/
@[fun_prop]
theorem hasTemperateGrowth_enlargedLittlewoodPaley (L j : ℕ) :
    (φ.enlargedLittlewoodPaley L j).HasTemperateGrowth :=
  (φ.hasCompactSupport_enlargedLittlewoodPaley L j).hasTemperateGrowth
    (φ.contDiff_enlargedLittlewoodPaley L j)

/-- The enlarged cutoffs, viewed as complex-valued symbols, have temperate growth, so they are
Fourier multipliers on Schwartz functions and on tempered distributions. -/
theorem hasTemperateGrowth_ofReal_enlargedLittlewoodPaley (L j : ℕ) :
    (fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- **Derivative bounds for the enlarged cutoffs.** The `k`-th derivative of `Ψⱼ` is bounded by
`B / 2^{jk}`, with `B` independent of `j`. -/
theorem exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le (L k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (φ.enlargedLittlewoodPaley L j) ξ‖ ≤ B / (2 ^ j) ^ k := by
  obtain ⟨B, hB0, hB⟩ := φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le k
  refine ⟨2 * L * (B * (2 ^ L) ^ k), by positivity, fun j ξ ↦ ?_⟩
  -- Each of the at most `2L` pieces `ψₘ` has index `m ≥ j + 1 - L`, so `2^{-mk} ≤ 2^{Lk} 2^{-jk}`.
  have hterm : ∀ m ∈ Finset.Ico (j + 1 - L) (j + L),
      ‖iteratedFDeriv ℝ k (φ.inhomogeneousLittlewoodPaley m) ξ‖ ≤
        B * (2 ^ L) ^ k / (2 ^ j) ^ k := by
    intro m hm
    refine (hB m ξ).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow, ← pow_add]
    gcongr
    · exact one_le_two
    · have := (Finset.mem_Ico.1 hm).1
      omega
  have hcard : ((Finset.Ico (j + 1 - L) (j + L)).card : ℝ) ≤ 2 * L :=
    mod_cast Nat.card_Ico_add_le_two_mul_of_sub_le j L
      (Nat.sub_le_sub_right (Nat.le_add_right j 1) L)
  rw [funext (φ.enlargedLittlewoodPaley_apply L j), iteratedFDeriv_fun_sum_apply fun m _ ↦
    (φ.contDiff_inhomogeneousLittlewoodPaley m).contDiffAt]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end FiniteDimensional

end ContDiffBump
