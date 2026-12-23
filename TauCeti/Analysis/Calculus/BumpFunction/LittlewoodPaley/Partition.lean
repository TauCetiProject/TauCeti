/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.SumSqBounds

/-!
# Smooth nonnegative dyadic partitions of unity

A function `ψ : E → ℝ` on a real normed space is a *smooth dyadic partition*
(`TauCeti.IsSmoothDyadicPartition ψ`) when it is smooth and nonnegative, vanishes outside the
annulus `1/2 ≤ ‖ξ‖ ≤ 2`, and its dyadic dilates `ξ ↦ ψ (2 ^ (-k) • ξ)`, `k ∈ ℤ`, sum to `1` at
every `ξ ≠ 0`. These are the frequency cutoffs of the smooth Littlewood–Paley decomposition
`f = ∑ₖ ψ (2 ^ (-k) D) f`.

Nonnegativity makes every cutoff at most `1`, and continuity gives vanishing on the boundary of
the annulus, so `ψ (2 ^ (-k) • ξ) ≠ 0` only for `2 ^ (k - 1) < ‖ξ‖ < 2 ^ (k + 1)`. Hence two
cutoffs whose scales differ by at least `2` have disjoint supports, and on the support of the
cutoff at scale `k` the three cutoffs at scales `k - 1, k, k + 1` sum to `1`. That sum is the
companion cutoff used for duality arguments:
`ψ (2 ^ (-k) • ξ) * ∑ l ∈ [k - 1, k + 1], ψ (2 ^ (-l) • ξ) = ψ (2 ^ (-k) • ξ)`.

Such partitions exist on every real normed space with smooth bump functions: subtracting from a
bump function `φ` equal to `1` on the unit ball and supported in the ball of radius `2` its dilate
`φ (2 ξ)` gives an even smooth dyadic partition, the Littlewood–Paley cutoff
`ContDiffBump.littlewoodPaley φ 0`.

## Main declarations

* `TauCeti.IsSmoothDyadicPartition`: smooth nonnegative dyadic partitions of unity.
* `TauCeti.IsSmoothDyadicPartition.apply_eq_zero_of_norm_le`,
  `TauCeti.IsSmoothDyadicPartition.apply_eq_zero_of_le_norm`: vanishing on and outside the
  boundary of the annulus.
* `TauCeti.IsSmoothDyadicPartition.lt_norm_and_norm_lt_of_apply_two_zpow_smul_ne_zero`: the
  cutoff at scale `k` is supported in `2 ^ (k - 1) < ‖ξ‖ < 2 ^ (k + 1)`.
* `TauCeti.IsSmoothDyadicPartition.apply_two_zpow_smul_mul_apply_two_zpow_smul_eq_zero`: finite
  overlap of the cutoffs.
* `TauCeti.IsSmoothDyadicPartition.sum_apply_two_zpow_smul_eq_one`: every finite set containing
  the scales of the nonzero cutoffs at `ξ ≠ 0` gives the sum `1`.
* `TauCeti.IsSmoothDyadicPartition.apply_two_zpow_smul_mul_sum_Icc_eq`: the companion cutoff is
  `1` on the support of each cutoff.
* `TauCeti.exists_isSmoothDyadicPartition_and_even`: existence of an even smooth dyadic partition
  on every real normed space with smooth bump functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 5.5 (smooth Littlewood–Paley decompositions, pp. 445–448).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.1.
-/

public section

open Set Metric
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **smooth dyadic partition** `ψ` is smooth and nonnegative, vanishes outside the annulus
`1/2 ≤ ‖ξ‖ ≤ 2`, and its dyadic dilates `ξ ↦ ψ (2 ^ (-k) • ξ)` sum to `1` at every `ξ ≠ 0`. -/
structure IsSmoothDyadicPartition (ψ : E → ℝ) : Prop where
  /-- A smooth dyadic partition is smooth. -/
  contDiff : ContDiff ℝ ∞ ψ
  /-- A smooth dyadic partition is nonnegative. -/
  nonneg (ξ : E) : 0 ≤ ψ ξ
  /-- A smooth dyadic partition vanishes outside the annulus `1/2 ≤ ‖ξ‖ ≤ 2`. -/
  le_norm_and_norm_le_of_ne_zero {ξ : E} : ψ ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2
  /-- The dyadic dilates of a smooth dyadic partition sum to `1` away from the origin. -/
  hasSum {ξ : E} : ξ ≠ 0 → HasSum (fun k : ℤ ↦ ψ ((2 : ℝ) ^ (-k) • ξ)) 1

namespace IsSmoothDyadicPartition

variable {ψ : E → ℝ} (hψ : IsSmoothDyadicPartition ψ)
include hψ

/-- A smooth dyadic partition is continuous. -/
theorem continuous : Continuous ψ :=
  hψ.contDiff.continuous

/-- A smooth dyadic partition vanishes on the closed ball of radius `1/2`. -/
theorem apply_eq_zero_of_norm_le {ξ : E} (hξ : ‖ξ‖ ≤ 1 / 2) : ψ ξ = 0 := by
  have hball : EqOn ψ 0 (ball (0 : E) (1 / 2)) := fun η hη ↦ by
    by_contra h
    have := (hψ.le_norm_and_norm_le_of_ne_zero h).1
    rw [mem_ball_zero_iff] at hη
    linarith
  have hcl := hball.closure hψ.continuous continuous_const
  rw [closure_ball (0 : E) (by norm_num)] at hcl
  exact hcl (mem_closedBall_zero_iff.2 hξ)

/-- A smooth dyadic partition vanishes outside the open ball of radius `2`. -/
theorem apply_eq_zero_of_le_norm {ξ : E} (hξ : 2 ≤ ‖ξ‖) : ψ ξ = 0 := by
  have hout : EqOn ψ 0 (closedBall (0 : E) 2)ᶜ := fun η hη ↦ by
    by_contra h
    have := (hψ.le_norm_and_norm_le_of_ne_zero h).2
    rw [mem_compl_iff, mem_closedBall_zero_iff] at hη
    linarith
  have hcl := hout.closure hψ.continuous continuous_const
  rw [closure_compl, interior_closedBall (0 : E) two_ne_zero] at hcl
  exact hcl (by simpa using hξ)

/-- A smooth dyadic partition is nonzero only on the open annulus `1/2 < ‖ξ‖ < 2`. -/
theorem lt_norm_and_norm_lt_of_ne_zero {ξ : E} (h : ψ ξ ≠ 0) : 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 :=
  ⟨lt_of_not_ge fun h' ↦ h (hψ.apply_eq_zero_of_norm_le h'),
    lt_of_not_ge fun h' ↦ h (hψ.apply_eq_zero_of_le_norm h')⟩

/-- A smooth dyadic partition vanishes at the origin. -/
theorem apply_zero : ψ 0 = 0 :=
  hψ.apply_eq_zero_of_norm_le (by norm_num)

/-- A smooth dyadic partition is at most `1`; it is nonnegative by the field `nonneg`. -/
theorem apply_le_one (ξ : E) : ψ ξ ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [hψ.apply_zero]
    exact zero_le_one
  · simpa using le_hasSum (hψ.hasSum hξ) 0 fun k _ ↦ hψ.nonneg _

/-- The cutoff at scale `k` is nonzero only on the open annulus
`2 ^ (k - 1) < ‖ξ‖ < 2 ^ (k + 1)`. -/
theorem lt_norm_and_norm_lt_of_apply_two_zpow_smul_ne_zero {k : ℤ} {ξ : E}
    (h : ψ ((2 : ℝ) ^ (-k) • ξ) ≠ 0) :
    (2 : ℝ) ^ (k - 1) < ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨h₁, h₂⟩ := hψ.lt_norm_and_norm_lt_of_ne_zero h
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div] at h₁ h₂
  rw [zpow_sub_one₀ two_ne_zero, zpow_add_one₀ two_ne_zero]
  constructor
  · rw [lt_div_iff₀ hk] at h₁
    linarith
  · rw [div_lt_iff₀ hk] at h₂
    linarith

/-- **Finite overlap.** Cutoffs whose scales differ by at least `2` have disjoint supports. -/
theorem apply_two_zpow_smul_mul_apply_two_zpow_smul_eq_zero {k l : ℤ} (hkl : 2 ≤ |k - l|)
    (ξ : E) : ψ ((2 : ℝ) ^ (-k) • ξ) * ψ ((2 : ℝ) ^ (-l) • ξ) = 0 := by
  by_contra h
  obtain ⟨hk, hl⟩ := mul_ne_zero_iff.1 h
  obtain ⟨hk₁, hk₂⟩ := hψ.lt_norm_and_norm_lt_of_apply_two_zpow_smul_ne_zero hk
  obtain ⟨hl₁, hl₂⟩ := hψ.lt_norm_and_norm_lt_of_apply_two_zpow_smul_ne_zero hl
  have h₁ : k - 1 < l + 1 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 (hk₁.trans hl₂)
  have h₂ : l - 1 < k + 1 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 (hl₁.trans hk₂)
  rw [le_abs'] at hkl
  omega

/-- At `ξ ≠ 0`, the cutoffs over any finite set of scales containing those of all nonzero
cutoffs at `ξ` sum to `1`. -/
theorem sum_apply_two_zpow_smul_eq_one {ξ : E} (hξ : ξ ≠ 0) {s : Finset ℤ}
    (hs : ∀ k ∉ s, ψ ((2 : ℝ) ^ (-k) • ξ) = 0) :
    ∑ k ∈ s, ψ ((2 : ℝ) ^ (-k) • ξ) = 1 :=
  (hasSum_sum_of_ne_finset_zero hs).unique (hψ.hasSum hξ)

/-- **The companion cutoff.** On the support of the cutoff at scale `k`, the three cutoffs at
scales `k - 1`, `k` and `k + 1` sum to `1`. -/
theorem apply_two_zpow_smul_mul_sum_Icc_eq (k : ℤ) (ξ : E) :
    ψ ((2 : ℝ) ^ (-k) • ξ) * ∑ l ∈ Finset.Icc (k - 1) (k + 1), ψ ((2 : ℝ) ^ (-l) • ξ) =
      ψ ((2 : ℝ) ^ (-k) • ξ) := by
  rw [mul_comm]
  refine sum_mul_eq_right_of_mul_eq_zero (f := fun l ↦ ψ ((2 : ℝ) ^ (-l) • ξ)) (e := id) (L := 2)
    (fun i l h ↦ hψ.apply_two_zpow_smul_mul_apply_two_zpow_smul_eq_zero (by
      rw [le_abs']; push_cast [id] at h; omega) ξ)
    (fun h ↦ hψ.hasSum fun h0 ↦ h (by rw [h0, smul_zero, hψ.apply_zero])) fun l hl ↦ ?_
  rw [id, id, abs_sub_lt_iff] at hl
  rw [Finset.mem_Icc]
  omega

/-- On a proper space, a smooth dyadic partition has compact support. -/
theorem hasCompactSupport [ProperSpace E] : HasCompactSupport ψ :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun _ hξ ↦
    hψ.apply_eq_zero_of_le_norm (by rw [mem_closedBall_zero_iff, not_le] at hξ; exact hξ.le)

end IsSmoothDyadicPartition

section Existence

/-- **Existence of smooth dyadic partitions.** Every real normed space with smooth bump functions,
such as a real inner product space or a finite-dimensional space, carries an even smooth dyadic
partition: the Littlewood–Paley cutoff `ξ ↦ φ ξ - φ (2 • ξ)` of a bump function `φ` equal to `1`
on the unit ball and supported in the ball of radius `2` (`ContDiffBump.littlewoodPaley`). -/
theorem exists_isSmoothDyadicPartition_and_even (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [HasContDiffBump F] :
    ∃ ψ : F → ℝ, IsSmoothDyadicPartition ψ ∧ ψ.Even := by
  let φ : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : φ.rOut ≤ 2 * φ.rIn := by norm_num [φ]
  refine ⟨φ.littlewoodPaley 0, ⟨φ.contDiff_littlewoodPaley (n := ⊤) 0,
    φ.littlewoodPaley_nonneg hφ 0, fun {ξ} hξ ↦ ⟨?_, ?_⟩, fun hξ ↦ ?_⟩, fun ξ ↦ ?_⟩
  · by_contra h
    exact hξ (φ.littlewoodPaley_eq_zero_of_norm_le (by norm_num [φ] at h ⊢; linarith))
  · by_contra h
    exact hξ (φ.littlewoodPaley_eq_zero_of_le_norm (by norm_num [φ] at h ⊢; linarith))
  · convert φ.hasSum_littlewoodPaley hξ using 2 with k
    rw [φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply k, zpow_neg]
  · simp only [ContDiffBump.littlewoodPaley_apply, smul_neg, φ.neg]

end Existence

end TauCeti
