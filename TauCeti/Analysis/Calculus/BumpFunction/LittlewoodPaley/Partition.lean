/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial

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

Such partitions exist on every real inner product space: subtracting from the radial low-pass
cutoff `φ ξ = s (4/3 - ‖ξ‖² / 3)`, with `s = Real.smoothTransition`, its dilate `φ (2 ξ)` gives a
radial, hence even, smooth dyadic partition.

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
* `TauCeti.exists_isSmoothDyadicPartition_and_isRadial`: existence of a radial smooth dyadic
  partition on every real inner product space.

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

/-- A smooth dyadic partition takes values in `[0, 1]`. -/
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
  by_cases hk : ψ ((2 : ℝ) ^ (-k) • ξ) = 0
  · rw [hk, zero_mul]
  have hξ : ξ ≠ 0 := by
    rintro rfl
    exact hk (by rw [smul_zero, hψ.apply_zero])
  rw [hψ.sum_apply_two_zpow_smul_eq_one hξ fun l hl ↦ ?_, mul_one]
  have hkl : 2 ≤ |k - l| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl
    rw [le_abs']
    omega
  exact (mul_eq_zero.1 (hψ.apply_two_zpow_smul_mul_apply_two_zpow_smul_eq_zero hkl ξ)).resolve_left
    hk

/-- On a proper space, a smooth dyadic partition has compact support. -/
theorem hasCompactSupport [ProperSpace E] : HasCompactSupport ψ :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun _ hξ ↦
    hψ.apply_eq_zero_of_le_norm (by rw [mem_closedBall_zero_iff, not_le] at hξ; exact hξ.le)

end IsSmoothDyadicPartition

section Existence

/-- The radial low-pass cutoff `ξ ↦ s (4/3 - ‖ξ‖² / 3)`, equal to `1` on the unit ball and `0`
outside the ball of radius `2`. -/
private noncomputable def lowPass (ξ : E) : ℝ :=
  Real.smoothTransition (4 / 3 + (-1 / 3) * ‖ξ - 0‖ ^ 2)

omit [NormedSpace ℝ E] in
private theorem lowPass_eq_one {ξ : E} (hξ : ‖ξ‖ ≤ 1) : lowPass ξ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [sub_zero]
  nlinarith [norm_nonneg ξ]

omit [NormedSpace ℝ E] in
private theorem lowPass_eq_zero {ξ : E} (hξ : 2 ≤ ‖ξ‖) : lowPass ξ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_zero]
  nlinarith [norm_nonneg ξ]

omit [NormedSpace ℝ E] in
private theorem lowPass_le_lowPass {ξ η : E} (h : ‖ξ‖ ≤ ‖η‖) : lowPass η ≤ lowPass ξ := by
  refine Real.smoothTransition.monotone ?_
  rw [sub_zero, sub_zero]
  nlinarith [norm_nonneg ξ, mul_le_mul h h (norm_nonneg ξ) (norm_nonneg η)]

/-- The low-pass cutoff at the dilated point `2 ^ (-k) • ξ`, as a function of the scale `k`, is
`1` at large scales and `0` at small scales. -/
private theorem exists_lowPass_two_zpow_smul {ξ : E} (hξ : ξ ≠ 0) :
    ∃ a b : ℤ, a ≤ b ∧ (∀ k ≤ a, lowPass ((2 : ℝ) ^ (-k) • ξ) = 0) ∧
      ∀ k, b ≤ k → lowPass ((2 : ℝ) ^ (-k) • ξ) = 1 := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hnorm (k : ℤ) : ‖(2 : ℝ) ^ (-k) • ξ‖ = ‖ξ‖ / 2 ^ k := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ one_lt_two
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / ‖ξ‖) one_lt_two
  refine ⟨-M, N, by omega, fun k hk ↦ lowPass_eq_zero ?_, fun k hk ↦ lowPass_eq_one ?_⟩
  · rw [hnorm, le_div_iff₀ (zpow_pos two_pos _)]
    calc 2 * 2 ^ k ≤ 2 * 2 ^ (-(M : ℤ)) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two hk) zero_le_two
      _ ≤ ‖ξ‖ := by
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos two_pos _)]
          rw [div_lt_iff₀ hpos] at hM
          linarith
  · rw [hnorm, div_le_one (zpow_pos two_pos _)]
    calc ‖ξ‖ ≤ 2 ^ (N : ℤ) := by rw [zpow_natCast]; exact hN.le
      _ ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hk

/-- The dyadic dilates of `lowPass - lowPass (2 •)` telescope to `1` at every `ξ ≠ 0`. -/
private theorem hasSum_lowPass_sub {ξ : E} (hξ : ξ ≠ 0) :
    HasSum (fun k : ℤ ↦
      lowPass ((2 : ℝ) ^ (-k) • ξ) - lowPass ((2 : ℝ) • (2 : ℝ) ^ (-k) • ξ)) 1 := by
  set f : ℤ → ℝ := fun k ↦ lowPass ((2 : ℝ) ^ (-k) • ξ)
  have hshift (k : ℤ) : lowPass ((2 : ℝ) • (2 : ℝ) ^ (-k) • ξ) = f (k - 1) := by
    simp only [f, smul_smul]
    rw [show -(k - 1) = 1 + -k by ring, zpow_add₀ two_ne_zero, zpow_one]
  simp only [hshift]
  obtain ⟨a, b, hab, ha, hb⟩ := exists_lowPass_two_zpow_smul hξ
  have hfin : ∀ k ∉ Finset.Ioc a b, f k - f (k - 1) = 0 := fun k hk ↦ by
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hk
    rcases hk with hk | hk
    · rw [show f k = 0 from ha k hk, show f (k - 1) = 0 from ha (k - 1) (by omega), sub_self]
    · rw [show f k = 1 from hb k hk.le, show f (k - 1) = 1 from hb (k - 1) (by omega), sub_self]
  have h : HasSum (fun k ↦ f k - f (k - 1)) _ := hasSum_sum_of_ne_finset_zero hfin
  rwa [Finset.sum_Ioc_sub_sub_one f hab, show f b = 1 from hb b le_rfl,
    show f a = 0 from ha a le_rfl, sub_zero] at h

/-- **Existence of smooth dyadic partitions.** Every real inner product space carries a radial,
hence even, smooth dyadic partition. -/
theorem exists_isSmoothDyadicPartition_and_isRadial (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    ∃ ψ : F → ℝ, IsSmoothDyadicPartition ψ ∧ ψ.IsRadial := by
  refine ⟨fun ξ ↦ lowPass ξ - lowPass ((2 : ℝ) • ξ), ⟨?_, fun ξ ↦ ?_, fun {ξ} hξ ↦ ?_,
    fun hξ ↦ hasSum_lowPass_sub hξ⟩, ?_⟩
  · have h := Real.smoothTransition.contDiff_add_mul_norm_sub_sq (n := ⊤) (0 : F) (4 / 3) (-1 / 3)
    exact h.sub (h.comp (contDiff_const_smul 2))
  · refine sub_nonneg.2 (lowPass_le_lowPass ?_)
    rw [norm_smul, Real.norm_two]
    linarith [norm_nonneg ξ]
  · have h2 : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by rw [norm_smul, Real.norm_two]
    constructor
    · by_contra h
      rw [lowPass_eq_one (by linarith), lowPass_eq_one (by rw [h2]; linarith), sub_self] at hξ
      exact hξ rfl
    · by_contra h
      rw [lowPass_eq_zero (by linarith), lowPass_eq_zero (by rw [h2]; linarith), sub_self] at hξ
      exact hξ rfl
  · rw [Function.isRadial_def]
    intro ξ η h
    simp only [lowPass, sub_zero, norm_smul, h]

end Existence

end TauCeti
