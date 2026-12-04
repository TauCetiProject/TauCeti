/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Data.Nat.Interval

/-!
# Littlewood–Paley cutoffs

Let `φ : E → ℝ` be a smooth bump function on a real normed space, equal to `1` on
`closedBall 0 φ.rIn` and supported in `ball 0 φ.rOut`. Its dyadic differences

`ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ)`, `j ∈ ℤ`,

form a smooth **Littlewood–Paley partition of unity** of `E \ {0}`: each `ψⱼ` is supported in the
annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`, the partial sums telescope,
`∑_{a < j ≤ b} ψⱼ ξ = φ (2^{-b} ξ) - φ (2^{-a} ξ)`, and `∑ⱼ ψⱼ ξ = 1` for every `ξ ≠ 0`, with
only finitely many nonzero terms. In finite dimension, the `k`-th derivative of `ψⱼ` is
`O(2^{-jk})` uniformly in `j`.

Keeping `φ` itself as a low-frequency piece and discarding the cutoffs with `j ≤ 0` gives the
**inhomogeneous** partition `ψ₀ = φ, ψ₁, ψ₂, …`, which sums to `1` on all of `E`. Its partial sums
are `∑_{j ≤ N} ψⱼ = φ (2^{-N} ·)`, each `ψ_{j+1}` is the rescaling `ψ₁ (2^{-j} ·)`, and pieces whose
indices differ by at least a fixed `L` have disjoint supports, so that `∑ⱼ ψⱼ ξ ²` is bounded
independently of `ξ`. The same holds for the pieces of the partitions of two different
bump functions, so the two partitions differ only between pieces of nearby index. This is the
partition used to decompose a tempered distribution into frequency blocks for Besov and
Bessel-potential spaces.
The sum `Ψⱼ` of the pieces with indices within `L` of `j` is then a smooth cutoff, equal to `1` on
the support of `ψⱼ` and supported in a slightly larger ball or annulus, with the same rescaled
derivative bounds; it localizes operators to the frequencies of a single block.

## Main declarations

* `TauCeti.mul_eq_zero_of_dyadic_support`: if `f` vanishes where `2 ^ a * R ≤ ρ ξ`, `g` vanishes
  where `ρ ξ ≤ 2 ^ (b - 1) * r`, and `R ≤ 2 ^ n * r` with `0 ≤ r`, then `f` and `g` have disjoint
  supports once `a + n + 1 ≤ b`.
* `ContDiffBump.exists_rOut_lt_two_pow_mul_rIn`: `φ.rOut < 2^N φ.rIn` for some `N`.
* `ContDiffBump.littlewoodPaley`: the dyadic cutoff `ψⱼ`.
* `ContDiffBump.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply`: `ψⱼ` is the rescaling
  `ψ₀ (2^{-j} ·)`.
* `ContDiffBump.littlewoodPaley_apply_zero`: `ψⱼ 0 = 0`.
* `ContDiffBump.sum_littlewoodPaley_Ioc`: the telescoping partial sums.
* `ContDiffBump.littlewoodPaley_eq_zero_of_notMem_Ioc`: if `2^a φ.rOut ≤ ‖ξ‖ ≤ 2^b φ.rIn`, only
  the cutoffs `ψⱼ` with `a < j ≤ b` can be nonzero at `ξ`, and
  `ContDiffBump.exists_finset_eventually_littlewoodPaley_eq_zero`: near every `ξ₀ ≠ 0` only
  finitely many cutoffs are nonzero.
* `ContDiffBump.hasSum_littlewoodPaley`: `∑ⱼ ψⱼ ξ = 1` for `ξ ≠ 0`.
* `ContDiffBump.exists_apply_zpow_inv_smul_mul_littlewoodPaley_eq_zero`: the low-pass symbol
  `φ (2^{-j} ·)` misses the cutoffs `ψ'ₖ` with `k ≥ j + L`.
* `ContDiffBump.exists_littlewoodPaley_mul_eq_zero`: finite overlap of the cutoffs, also between
  the cutoffs of two bump functions, so that `ContDiffBump.exists_sum_sq_littlewoodPaley_le`:
  `∑ⱼ ψⱼ ξ ²` is bounded uniformly in `ξ` and in the set of indices, and
  `ContDiffBump.sum_littlewoodPaley_mul_littlewoodPaley`: the cutoffs near `ψⱼ` sum to `1` on its
  support.
* `ContDiffBump.sumSqLittlewoodPaley`: the sum `Ψ = ∑ⱼ ψⱼ²` of the squares of the cutoffs
  (`ContDiffBump.hasSum_sq_littlewoodPaley`), positive
  (`ContDiffBump.sumSqLittlewoodPaley_pos`) and smooth
  (`ContDiffBump.contDiffAt_sumSqLittlewoodPaley`) away from the origin, and invariant under the
  dilations by powers of `2` (`ContDiffBump.sumSqLittlewoodPaley_two_zpow_inv_smul`), which shift
  the cutoffs (`ContDiffBump.littlewoodPaley_two_zpow_inv_smul`,
  `ContDiffBump.littlewoodPaley_two_zpow_smul`).
* `ContDiffBump.exists_littlewoodPaley_pos`: on a nontrivial space each cutoff `ψⱼ` takes a
  positive value.
* `ContDiffBump.hasTemperateGrowth_littlewoodPaley`: each cutoff is a Fourier multiplier.
* `ContDiffBump.exists_norm_iteratedFDeriv_littlewoodPaley_le`: `‖D^k ψⱼ‖ ≤ B 2^{-jk}`.
* `ContDiffBump.integral_comp_littlewoodPaley` and `ContDiffBump.integral_littlewoodPaley`: against
  an additive Haar measure, `∫ g ∘ ψₖ = 2^{kn} ∫ g ∘ ψ₀`, and
  `ContDiffBump.integral_littlewoodPaley_zero_pos`, `ContDiffBump.integral_littlewoodPaley_pos`:
  `0 < ∫ ψₖ` for every `k` on a nonzero space, because `∫ ψ₀ = (1 - 2^{-n}) ∫ φ`.
* `ContDiffBump.inhomogeneousLittlewoodPaley`: the inhomogeneous partition `ψ₀ = φ, ψ₁, ψ₂, …`.
* `ContDiffBump.hasSum_inhomogeneousLittlewoodPaley`: `∑ⱼ ψⱼ ξ = 1` for every `ξ`, so that
  `ContDiffBump.inhomogeneousLittlewoodPaley_mul_one_sub_sum_range`: the tail `1 - ∑_{i ≤ N} ψᵢ`
  of the partition is the finite sum `∑_{N < i < k + L} ψᵢ` on the support of `ψₖ`.
* `ContDiffBump.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le` and
  `ContDiffBump.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le`: on the ball of radius
  `2^N φ.rIn`, `∑_{j ≤ N} ψⱼ = 1` and `ψⱼ = 0` for `j > N`; outside the ball of radius
  `2^N φ.rOut`, `∑_{j ≤ N} ψⱼ = 0`
  (`ContDiffBump.sum_inhomogeneousLittlewoodPaley_range_eq_zero_of_le_norm`).
* `ContDiffBump.inhomogeneousLittlewoodPaley_eq_ite_of_norm_eq_two_pow`: if `1 ≤ φ.rIn` and
  `φ.rOut ≤ 2`, then at a point of norm `2^j` the piece `ψⱼ` is `1` and all others vanish.
* `ContDiffBump.inhomogeneousLittlewoodPaley_neg`: the pieces `ψⱼ` are even.
* `ContDiffBump.inhomogeneousLittlewoodPaley_dilate`: the partition of the dilation
  `ContDiffBump.dilate` of `φ` is the dilation of the partition of `φ`.
* `ContDiffBump.exists_inhomogeneousLittlewoodPaley_pos`: on a nontrivial space no piece `ψⱼ`
  is identically zero.
* `ContDiffBump.littlewoodPaleyOverlap`, `ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero`,
  and `ContDiffBump.exists_inhomogeneousLittlewoodPaley_mul_eq_zero`: explicit overlap width and
  finite overlap of the pieces, also between the partitions of two bump functions.
* `ContDiffBump.sum_Ico_inhomogeneousLittlewoodPaley_mul` and
  `ContDiffBump.mul_one_sub_sum_range_eq_sum_Ico`: with the overlap width `L`, only the pieces
  `ψᵢ` with `k - L ≤ i < k + L` meet `ψₖ`, so `∑_{k - L ≤ i < k + L} ψₖ ψᵢ = ψₖ`, and the tail
  `ψₖ (1 - ∑_{i < N} ψᵢ)` is the sum of the products `ψₖ ψᵢ` over that window with `N ≤ i`.
* `ContDiffBump.two_pow_le_of_inhomogeneousLittlewoodPaley_add_ne_zero`: a piece `ψⱼ` translated
  by `θ` meets only pieces `ψₖ` with `2^j ≤ c (1 + ‖θ‖) 2^k`, so that
  `ContDiffBump.inhomogeneousLittlewoodPaley_add_mul_eq_zero`: the product `ψⱼ (ζ + θ) ψₖ ζ`
  vanishes unless `2^|j - k| ≤ c (1 + ‖θ‖)`.
* `ContDiffBump.hasCompactSupport_inhomogeneousLittlewoodPaley_comp_add_right` and
  `ContDiffBump.contDiff_inhomogeneousLittlewoodPaley_comp_add_right`: the translates
  `ψⱼ (· + θ)` are compactly supported and smooth.
* `ContDiffBump.exists_card_filter_inhomogeneousLittlewoodPaley_ne_zero_le`: at each `ξ` at most a
  fixed number of pieces are nonzero.
* `ContDiffBump.exists_sum_sq_inhomogeneousLittlewoodPaley_le`: `∑ⱼ ψⱼ ξ ²` is bounded uniformly
  in `ξ` and in the set of indices, so that it is summable
  (`ContDiffBump.summable_inhomogeneousLittlewoodPaley_sq`) with uniformly bounded sum
  (`ContDiffBump.exists_tsum_inhomogeneousLittlewoodPaley_sq_le`), and
  `ContDiffBump.exists_one_le_mul_sum_sq_inhomogeneousLittlewoodPaley`: it is bounded below by a
  positive constant.
* `ContDiffBump.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley`: on
  the support of `ψⱼ`, `(1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ c (2^j) ^ t` with `c` independent of `j`.
* `ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le`: the uniform rescaled
  derivative bounds for the inhomogeneous partition, and
  `ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_le`: their weighted
  form `‖D^k ψⱼ ξ‖ (1 + ‖ξ‖) ^ k ≤ B`, so the pieces form a bounded family of symbols of order
  zero; `ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le` is the
  same bound with the Japanese bracket weight `(1 + ‖ξ‖ ^ 2) ^ (k / 2)`.
* `ContDiffBump.enlargedLittlewoodPaley`: the enlarged cutoffs `Ψⱼ`, sums of the neighbouring
  pieces.
* `ContDiffBump.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley`: `Ψⱼ ψⱼ = ψⱼ`.
* `ContDiffBump.enlargedLittlewoodPaley_eq_one` and
  `ContDiffBump.exists_tsupport_enlargedLittlewoodPaley_sub_one_subset`: for a width depending only
  on `φ`, `Ψⱼ` is `1` on a neighbourhood of the annulus carrying `ψⱼ`.
* `ContDiffBump.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le`: the uniform rescaled
  derivative bounds for the enlarged cutoffs.
* `ContDiffBump.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley` and
  `ContDiffBump.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_enlargedLittlewoodPaley`: on the
  support of `Ψⱼ`, `1 + ‖ξ‖ ^ 2` is comparable to `4^j` uniformly in `j`.
* `ContDiffBump.abs_enlargedLittlewoodPaley_le_one` and
  `ContDiffBump.exists_sum_sq_enlargedLittlewoodPaley_le`: the enlarged cutoffs take values in
  `[-1, 1]` and have bounded sums of squares.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.2 (proof of Theorem 6.2.7).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV,
  Section 3.
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2 (the
  inhomogeneous partition).
-/

public section

open Metric Set TauCeti
open scoped ContDiff Topology

namespace TauCeti

/-- **Disjoint supports of dyadically supported functions.** Let `f` vanish where
`2 ^ a * R ≤ ρ ξ` and `g` vanish where `ρ ξ ≤ 2 ^ (b - 1) * r`, with `0 ≤ r` and
`R ≤ 2 ^ n * r`. Then `f` and `g` have disjoint supports whenever `a + n + 1 ≤ b`. -/
theorem mul_eq_zero_of_dyadic_support {α : Type*} {f g ρ : α → ℝ} {a b : ℤ} {R r : ℝ} {n : ℕ}
    (hr : 0 ≤ r) (hn : R ≤ 2 ^ n * r) (hf : ∀ ξ, 2 ^ a * R ≤ ρ ξ → f ξ = 0)
    (hg : ∀ ξ, ρ ξ ≤ 2 ^ (b - 1) * r → g ξ = 0) (hab : a + n + 1 ≤ b) (ξ : α) :
    f ξ * g ξ = 0 := by
  rcases le_or_gt (ρ ξ) (2 ^ (b - 1) * r) with hξ | hξ
  · rw [hg ξ hξ, mul_zero]
  · refine mul_eq_zero_of_left (hf ξ (le_trans ?_ hξ.le)) _
    calc (2 : ℝ) ^ a * R ≤ 2 ^ a * (2 ^ n * r) :=
          mul_le_mul_of_nonneg_left hn (zpow_nonneg zero_le_two _)
      _ = 2 ^ (a + n) * r := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
      _ ≤ 2 ^ (b - 1) * r :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hr

end TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling by `2^{-j}` shrinks a vector at least as much as rescaling by `2^{1-j}`. -/
private lemma norm_two_zpow_inv_smul_le_sub_one (j : ℤ) (ξ : E) :
    ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ≤ ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖ := by
  rw [norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
    norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (zpow_pos two_pos _)
    (zpow_le_zpow_right₀ one_le_two (by omega))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Some dyadic dilate `2^N φ.rIn` of the inner radius exceeds the outer radius. -/
theorem exists_rOut_lt_two_pow_mul_rIn {c : E} (φ : ContDiffBump c) :
    ∃ N : ℕ, φ.rOut < 2 ^ N * φ.rIn := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) one_lt_two
  exact ⟨N, (div_lt_iff₀ φ.rIn_pos).1 hN⟩

section HasContDiffBump

variable [HasContDiffBump E] (φ : ContDiffBump (0 : E))

/-- The **Littlewood–Paley cutoff** at scale `2^j` built from the bump function `φ`:
`ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ)`. It is supported in the annulus
`2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`, and these cutoffs sum to `1` on `E \ {0}`. -/
noncomputable def littlewoodPaley (j : ℤ) (ξ : E) : ℝ :=
  φ (((2 : ℝ) ^ j)⁻¹ • ξ) - φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ)

/-- Unfolding `ContDiffBump.littlewoodPaley`. -/
@[simp]
theorem littlewoodPaley_apply (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j ξ = φ (((2 : ℝ) ^ j)⁻¹ • ξ) - φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ) :=
  (rfl)

/-- Each Littlewood–Paley cutoff is smooth. -/
theorem contDiff_littlewoodPaley {n : ℕ∞} (j : ℤ) : ContDiff ℝ n (φ.littlewoodPaley j) :=
  (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ j)⁻¹)).sub
    (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ (j - 1))⁻¹))

/-- Each Littlewood–Paley cutoff, viewed as a complex-valued symbol, is smooth. -/
theorem contDiff_ofReal_littlewoodPaley {n : ℕ∞} (j : ℤ) :
    ContDiff ℝ n (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (φ.contDiff_littlewoodPaley j)

/-- The cutoff `ψⱼ` vanishes on the closed ball of radius `2^{j-1} φ.rIn`, where both terms
are `1`. -/
theorem littlewoodPaley_eq_zero_of_norm_le {j : ℤ} {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ (j - 1) * φ.rIn) : φ.littlewoodPaley j ξ = 0 := by
  have h1 : ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖ ≤ φ.rIn := (norm_inv_smul_le_iff (zpow_pos two_pos _)).2 hξ
  have h2 := (norm_two_zpow_inv_smul_le_sub_one j ξ).trans h1
  rw [littlewoodPaley_apply, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1),
    φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), sub_self]

/-- Every cutoff `ψⱼ` vanishes at the origin. -/
theorem littlewoodPaley_apply_zero (j : ℤ) : φ.littlewoodPaley j 0 = 0 :=
  φ.littlewoodPaley_eq_zero_of_norm_le
    (by rw [norm_zero]; exact (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le)

/-- The cutoff `ψⱼ` vanishes outside the open ball of radius `2^j φ.rOut`, where both terms
are `0`. -/
theorem littlewoodPaley_eq_zero_of_le_norm {j : ℤ} {ξ : E}
    (hξ : 2 ^ j * φ.rOut ≤ ‖ξ‖) : φ.littlewoodPaley j ξ = 0 := by
  have h1 : φ.rOut ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 hξ
  have h2 := h1.trans (norm_two_zpow_inv_smul_le_sub_one j ξ)
  rw [littlewoodPaley_apply, φ.zero_of_le_dist (by rwa [dist_zero_right]),
    φ.zero_of_le_dist (by rwa [dist_zero_right]), sub_self]

/-- Every cutoff `ψⱼ` takes values in `[-1, 1]`, as a difference of two values of `φ`. -/
theorem abs_littlewoodPaley_le_one (j : ℤ) (ξ : E) : |φ.littlewoodPaley j ξ| ≤ 1 := by
  have := φ.nonneg (x := ((2 : ℝ) ^ j)⁻¹ • ξ)
  have := φ.le_one (x := ((2 : ℝ) ^ j)⁻¹ • ξ)
  have := φ.nonneg (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ)
  have := φ.le_one (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- On a nontrivial space each cutoff `ψⱼ` takes a positive value: at a point `ξ` with
`‖ξ‖ = 2^{j-1} φ.rOut`, `ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ) = φ (2^{-j} ξ) > 0`. -/
theorem exists_littlewoodPaley_pos [Nontrivial E] (j : ℤ) : ∃ ξ, 0 < φ.littlewoodPaley j ξ := by
  obtain ⟨ξ, hξ⟩ := exists_norm_eq E (mul_pos (zpow_pos two_pos (j - 1)) φ.rOut_pos).le
  refine ⟨ξ, ?_⟩
  have h1 : φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ) = 0 :=
    φ.zero_of_le_dist (by
      rw [dist_zero_right]; exact (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 hξ.ge)
  rw [littlewoodPaley_apply, h1, sub_zero]
  refine φ.pos_of_mem_ball (mem_ball_zero_iff.2 ?_)
  rw [norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _), hξ, zpow_sub_one₀ two_ne_zero,
    div_lt_iff₀ (zpow_pos two_pos _)]
  nlinarith [φ.rOut_pos, zpow_pos (two_pos : (0 : ℝ) < 2) j]

/-- The cutoff `ψⱼ` is supported in the closed annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. -/
theorem tsupport_littlewoodPaley_subset (j : ℤ) :
    tsupport (φ.littlewoodPaley j) ⊆
      {ξ | 2 ^ (j - 1) * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ j * φ.rOut} := by
  refine closure_minimal (fun ξ hξ ↦ ⟨?_, ?_⟩) ?_
  · by_contra h
    exact hξ (φ.littlewoodPaley_eq_zero_of_norm_le (not_le.1 h).le)
  · by_contra h
    exact hξ (φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 h).le)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

/-- The cutoff `ψⱼ` vanishes near the origin: `0` is not in its topological support. -/
theorem zero_notMem_tsupport_littlewoodPaley (j : ℤ) : (0 : E) ∉ tsupport (φ.littlewoodPaley j) :=
  fun h ↦ by
    have := (φ.tsupport_littlewoodPaley_subset j h).1
    rw [norm_zero] at this
    exact not_le.2 (mul_pos (zpow_pos two_pos _) φ.rIn_pos) this

/-- The cutoff `ψⱼ`, viewed as a complex-valued symbol, vanishes near the origin. -/
theorem zero_notMem_tsupport_ofReal_littlewoodPaley (j : ℤ) :
    (0 : E) ∉ tsupport (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) := fun h ↦
  φ.zero_notMem_tsupport_littlewoodPaley j (tsupport_comp_subset Complex.ofReal_zero _ h)

/-- **Scaling of the dyadic cutoffs.** Each `ψⱼ` is `ψ₀` rescaled to frequency `2^j`:
`ψⱼ ξ = ψ₀ (2^{-j} ξ)`. -/
theorem littlewoodPaley_apply_eq_littlewoodPaley_zero_apply (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j ξ = φ.littlewoodPaley 0 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  have h : ((2 : ℝ) ^ ((0 : ℤ) - 1))⁻¹ * ((2 : ℝ) ^ j)⁻¹ = ((2 : ℝ) ^ (j - 1))⁻¹ := by
    rw [← mul_inv, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  simp only [littlewoodPaley_apply, zpow_zero, inv_one, smul_smul, h, one_mul]

/-- The partial sums of the Littlewood–Paley cutoffs telescope:
`∑_{a < j ≤ b} ψⱼ ξ = φ (2^{-b} ξ) - φ (2^{-a} ξ)`. -/
theorem sum_littlewoodPaley_Ioc {a b : ℤ} (hab : a ≤ b) (ξ : E) :
    ∑ j ∈ Finset.Ioc a b, φ.littlewoodPaley j ξ =
      φ (((2 : ℝ) ^ b)⁻¹ • ξ) - φ (((2 : ℝ) ^ a)⁻¹ • ξ) := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← Order.succ_eq_add_one, ← Finset.insert_Ioc_right_eq_Ioc_succ hab,
      Finset.sum_insert (by simp), ih, Order.succ_eq_add_one, littlewoodPaley_apply,
      add_sub_cancel_right]
    ring

/-- **Only finitely many cutoffs meet a dyadic annulus.** If `2^a φ.rOut ≤ ‖ξ‖ ≤ 2^b φ.rIn`, then
`ψⱼ ξ = 0` for every `j ∉ (a, b]`. -/
theorem littlewoodPaley_eq_zero_of_notMem_Ioc {a b j : ℤ} {ξ : E} (ha : 2 ^ a * φ.rOut ≤ ‖ξ‖)
    (hb : ‖ξ‖ ≤ 2 ^ b * φ.rIn) (hj : j ∉ Finset.Ioc a b) : φ.littlewoodPaley j ξ = 0 := by
  rcases le_or_gt j a with hja | hja
  · refine φ.littlewoodPaley_eq_zero_of_le_norm (le_trans ?_ ha)
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hja) φ.rOut_pos.le
  · have hjb : b < j := by
      by_contra h
      exact hj (Finset.mem_Ioc.2 ⟨hja, not_lt.1 h⟩)
    refine φ.littlewoodPaley_eq_zero_of_norm_le (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le

/-- **Local finiteness of the cutoffs away from the origin.** Near every `ξ₀ ≠ 0`, the cutoffs `ψⱼ`
with `j` outside a fixed finite set vanish identically. -/
theorem exists_finset_eventually_littlewoodPaley_eq_zero {ξ₀ : E} (hξ₀ : ξ₀ ≠ 0) :
    ∃ s : Finset ℤ, ∀ᶠ ξ in 𝓝 ξ₀, ∀ j ∉ s, φ.littlewoodPaley j ξ = 0 := by
  have hξ0 : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rIn_pos) one_lt_two
  have hb' : ‖ξ₀‖ < 2 ^ (b + 2) * φ.rIn := ((div_le_iff₀ φ.rIn_pos).1 hb).trans_lt
    (mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ one_lt_two (by omega)) φ.rIn_pos)
  refine ⟨Finset.Ioc a (b + 2), ?_⟩
  filter_upwards [(continuous_norm.tendsto ξ₀).eventually_mem
    (Ioo_mem_nhds ((lt_div_iff₀ φ.rOut_pos).1 ha) hb')] with ξ hξ j hj
  exact φ.littlewoodPaley_eq_zero_of_notMem_Ioc hξ.1.le hξ.2.le hj

/-- For `ξ ≠ 0`, only the cutoffs `ψⱼ` with `a < j ≤ b` can be nonzero at `ξ`, for suitable
`a ≤ b`, and on that range they sum to `1`. -/
private lemma exists_Ioc_littlewoodPaley {ξ : E} (hξ : ξ ≠ 0) :
    ∃ a b : ℤ, a ≤ b ∧ (∀ j ∉ Finset.Ioc a b, φ.littlewoodPaley j ξ = 0) ∧
      φ (((2 : ℝ) ^ b)⁻¹ • ξ) = 1 ∧ φ (((2 : ℝ) ^ a)⁻¹ • ξ) = 0 := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rIn_pos) one_lt_two
  have ha' : 2 ^ a * φ.rOut ≤ ‖ξ‖ := (lt_div_iff₀ φ.rOut_pos).1 ha |>.le
  have hb' : ‖ξ‖ ≤ 2 ^ (b + 1) * φ.rIn := (div_le_iff₀ φ.rIn_pos).1 hb
  have hab : a ≤ b + 1 := by
    have h : (2 : ℝ) ^ a * φ.rOut < 2 ^ (b + 1) * φ.rOut := ha'.trans_lt (hb'.trans_lt
      (mul_lt_mul_of_pos_left φ.rIn_lt_rOut (zpow_pos two_pos _)))
    exact ((zpow_lt_zpow_iff_right₀ one_lt_two).1 (lt_of_mul_lt_mul_right h φ.rOut_pos.le)).le
  refine ⟨a, b + 1, hab, fun j hj ↦ φ.littlewoodPaley_eq_zero_of_notMem_Ioc ha' hb' hj, ?_, ?_⟩
  · exact φ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ((norm_inv_smul_le_iff (zpow_pos two_pos _)).2 hb'))
  · exact φ.zero_of_le_dist (by
      rw [dist_zero_right]; exact (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 ha')

/-- **The Littlewood–Paley partition of unity.** For `ξ ≠ 0`, `∑ⱼ ψⱼ ξ = 1`, the sum having
only finitely many nonzero terms. -/
theorem hasSum_littlewoodPaley {ξ : E} (hξ : ξ ≠ 0) :
    HasSum (fun j ↦ φ.littlewoodPaley j ξ) 1 := by
  obtain ⟨a, b, hab, hzero, hb, ha⟩ := φ.exists_Ioc_littlewoodPaley hξ
  have : HasSum (fun j ↦ φ.littlewoodPaley j ξ) _ := hasSum_sum_of_ne_finset_zero hzero
  rwa [φ.sum_littlewoodPaley_Ioc hab, hb, ha, sub_zero] at this

/-- **Low-pass symbols miss the high dyadic cutoffs.** For two bump functions `φ` and `φ'`, there
is `L` such that the low-pass symbol `φ (2^{-j} ·)` and the cutoff `ψ'ₖ` built from `φ'` have
disjoint supports whenever `j + L ≤ k`. -/
theorem exists_apply_zpow_inv_smul_mul_littlewoodPaley_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℤ, j + L ≤ k → ∀ ξ : E,
      φ (((2 : ℝ) ^ j)⁻¹ • ξ) * φ'.littlewoodPaley k ξ = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ'.rIn) (one_lt_two (α := ℝ))
  exact ⟨n + 1, fun j k hjk ↦ mul_eq_zero_of_dyadic_support (ρ := norm) φ'.rIn_pos.le
    ((div_lt_iff₀ φ'.rIn_pos).1 hn).le
    (fun _ ↦ φ.apply_inv_smul_eq_zero_of_le_norm (zpow_pos two_pos j))
    (fun _ ↦ φ'.littlewoodPaley_eq_zero_of_norm_le) (by push_cast at hjk; omega)⟩

/-- **Finite overlap of the dyadic cutoffs.** For two bump functions `φ` and `φ'`, there is `L`
such that the cutoff `ψⱼ` built from `φ` and the cutoff `ψ'ₖ` built from `φ'` have disjoint
supports whenever `j + L ≤ k`. For `φ' = φ` this is the finite overlap of a single partition. -/
theorem exists_littlewoodPaley_mul_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℤ, j + L ≤ k → ∀ ξ : E,
      φ.littlewoodPaley j ξ * φ'.littlewoodPaley k ξ = 0 := by
  obtain ⟨L, hL⟩ := φ.exists_apply_zpow_inv_smul_mul_littlewoodPaley_eq_zero φ'
  exact ⟨L, fun j k hjk ξ ↦ by
    rw [littlewoodPaley_apply, sub_mul, hL j k hjk, hL (j - 1) k (by omega), sub_self]⟩

/-- **Bounded overlap of the dyadic cutoffs.** There is `L`, depending only on `φ`, such that at
every `ξ` at most `L` cutoffs `ψⱼ` are nonzero, over any finite set of indices. -/
theorem exists_card_filter_littlewoodPaley_ne_zero_le :
    ∃ L : ℕ, ∀ (s : Finset ℤ) (ξ : E), (s.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0).card ≤ L := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  exact ⟨L, fun s ξ ↦ card_filter_ne_zero_le_of_mul_eq_zero Function.injective_id
    (fun j k h ↦ hL j k h ξ) s⟩

/-- **Bounded sum of squares of the dyadic cutoffs.** There is `L`, depending only on `φ`, with
`∑ⱼ ψⱼ ξ ² ≤ L` for every `ξ`, over any finite set of indices `j ∈ ℤ`. -/
theorem exists_sum_sq_littlewoodPaley_le :
    ∃ L : ℕ, ∀ (s : Finset ℤ) (ξ : E), ∑ j ∈ s, φ.littlewoodPaley j ξ ^ 2 ≤ L := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  exact ⟨L, fun s ξ ↦ sum_sq_le_of_mul_eq_zero Function.injective_id (fun j k h ↦ hL j k h ξ)
    (φ.abs_littlewoodPaley_le_one · ξ) s⟩

/-- **The neighbouring cutoffs sum to `1` on the support of `ψⱼ`.** If the cutoffs whose indices
differ by at least `L` have disjoint supports, as for the `L` of
`exists_littlewoodPaley_mul_eq_zero φ`, then `∑_{j - L < k < j + L} ψₖ ψⱼ = ψⱼ`. -/
theorem sum_littlewoodPaley_mul_littlewoodPaley {L : ℕ}
    (hL : ∀ j k : ℤ, j + L ≤ k → ∀ ξ : E, φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0)
    (j : ℤ) (ξ : E) :
    ∑ k ∈ Finset.Ioo (j - L) (j + L), φ.littlewoodPaley k ξ * φ.littlewoodPaley j ξ =
      φ.littlewoodPaley j ξ := by
  rw [← Finset.sum_mul]
  refine sum_mul_eq_right_of_mul_eq_zero (e := id) (fun j k h ↦ hL j k h ξ)
    (fun h ↦ φ.hasSum_littlewoodPaley ?_)
    fun k hk ↦ ?_
  · rintro rfl
    exact h (φ.littlewoodPaley_apply_zero j)
  · rw [id, id, abs_sub_lt_iff] at hk
    rw [Finset.mem_Ioo]
    omega

/-! ### The sum of the squares of the cutoffs -/

/-- The sum `Ψ ξ = ∑ⱼ ψⱼ ξ ²` of the squares of the Littlewood–Paley cutoffs. At each `ξ` only
finitely many terms are nonzero (`ContDiffBump.hasSum_sq_littlewoodPaley`). -/
noncomputable def sumSqLittlewoodPaley (ξ : E) : ℝ :=
  ∑' j : ℤ, φ.littlewoodPaley j ξ ^ 2

/-- If only the cutoffs indexed by `s` can be nonzero at `ξ`, then `Ψ ξ` is a finite sum. -/
theorem sumSqLittlewoodPaley_eq_sum {s : Finset ℤ} {ξ : E}
    (h : ∀ j ∉ s, φ.littlewoodPaley j ξ = 0) :
    φ.sumSqLittlewoodPaley ξ = ∑ j ∈ s, φ.littlewoodPaley j ξ ^ 2 :=
  tsum_eq_sum fun j hj ↦ by rw [h j hj, sq, zero_mul]

/-- The squares `ψⱼ ξ ²` sum to `Ψ ξ` at every `ξ`, with only finitely many nonzero terms. -/
theorem hasSum_sq_littlewoodPaley (ξ : E) :
    HasSum (fun j ↦ φ.littlewoodPaley j ξ ^ 2) (φ.sumSqLittlewoodPaley ξ) := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∀ j ∉ s, φ.littlewoodPaley j ξ = 0 := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · exact ⟨∅, fun j _ ↦ φ.littlewoodPaley_apply_zero j⟩
    · exact (φ.exists_finset_eventually_littlewoodPaley_eq_zero hξ).imp fun _ h ↦ h.self_of_nhds
  rw [φ.sumSqLittlewoodPaley_eq_sum hs]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by rw [hs j hj, sq, zero_mul]

/-- `Ψ` is positive away from the origin, where the cutoffs sum to `1`. -/
theorem sumSqLittlewoodPaley_pos {ξ : E} (hξ : ξ ≠ 0) : 0 < φ.sumSqLittlewoodPaley ξ := by
  obtain ⟨j, hj⟩ : ∃ j, φ.littlewoodPaley j ξ ≠ 0 := by
    by_contra! h
    have h0 : HasSum (fun j ↦ φ.littlewoodPaley j ξ) 0 := by
      simp only [h]
      exact hasSum_zero
    exact one_ne_zero ((φ.hasSum_littlewoodPaley hξ).unique h0)
  exact lt_of_lt_of_le (by positivity)
    (le_hasSum (φ.hasSum_sq_littlewoodPaley ξ) j fun i _ ↦ sq_nonneg _)

/-- `Ψ` is smooth away from the origin, where it is locally a finite sum. -/
theorem contDiffAt_sumSqLittlewoodPaley {n : ℕ∞} {ξ₀ : E} (hξ₀ : ξ₀ ≠ 0) :
    ContDiffAt ℝ n φ.sumSqLittlewoodPaley ξ₀ := by
  obtain ⟨s, hs⟩ := φ.exists_finset_eventually_littlewoodPaley_eq_zero hξ₀
  exact (ContDiff.contDiffAt (ContDiff.sum fun j _ ↦ (φ.contDiff_littlewoodPaley j).pow 2)
    ).congr_of_eventuallyEq (hs.mono fun ξ hξ ↦ φ.sumSqLittlewoodPaley_eq_sum hξ)

/-- Dilating by `2^l` shifts the cutoffs by `l`: `ψⱼ (2^{-l} ξ) = ψ_{j+l} ξ`. -/
theorem littlewoodPaley_two_zpow_inv_smul (j l : ℤ) (ξ : E) :
    φ.littlewoodPaley j (((2 : ℝ) ^ l)⁻¹ • ξ) = φ.littlewoodPaley (j + l) ξ := by
  rw [φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply, smul_smul, ← mul_inv,
    ← zpow_add₀ two_ne_zero, ← φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply]

/-- Scaling the argument by `2^l` shifts the cutoffs by `-l`: `ψⱼ (2^l ξ) = ψ_{j-l} ξ`. -/
theorem littlewoodPaley_two_zpow_smul (j l : ℤ) (ξ : E) :
    φ.littlewoodPaley j ((2 : ℝ) ^ l • ξ) = φ.littlewoodPaley (j - l) ξ := by
  simpa [sub_eq_add_neg] using φ.littlewoodPaley_two_zpow_inv_smul j (-l) ξ

/-- `Ψ` is invariant under the dilations by powers of `2`. -/
theorem sumSqLittlewoodPaley_two_zpow_inv_smul (l : ℤ) (ξ : E) :
    φ.sumSqLittlewoodPaley (((2 : ℝ) ^ l)⁻¹ • ξ) = φ.sumSqLittlewoodPaley ξ := by
  simp only [sumSqLittlewoodPaley, φ.littlewoodPaley_two_zpow_inv_smul]
  exact (Equiv.addRight l).tsum_eq fun j ↦ φ.littlewoodPaley j ξ ^ 2

/-! ### The inhomogeneous partition -/

/-- The **inhomogeneous Littlewood–Paley partition** built from the bump function `φ`: the
low-frequency piece `ψ₀ = φ`, and the dyadic cutoffs `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` for
`j ≥ 1`. The piece `ψ₀` is supported in the ball of radius `φ.rOut`, each `ψⱼ` with `j ≥ 1` in
the annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`, and these functions sum to `1` on all of `E`. -/
noncomputable def inhomogeneousLittlewoodPaley (j : ℕ) (ξ : E) : ℝ :=
  if j = 0 then φ ξ else φ.littlewoodPaley j ξ

/-- The low-frequency piece of the inhomogeneous partition is the bump function itself. -/
@[simp]
theorem inhomogeneousLittlewoodPaley_zero : φ.inhomogeneousLittlewoodPaley 0 = φ := by
  funext ξ
  simp [inhomogeneousLittlewoodPaley]

/-- Away from the low-frequency piece, the inhomogeneous partition consists of the dyadic
cutoffs `ψⱼ`. -/
theorem inhomogeneousLittlewoodPaley_of_ne_zero {j : ℕ} (hj : j ≠ 0) :
    φ.inhomogeneousLittlewoodPaley j = φ.littlewoodPaley j := by
  funext ξ
  simp [inhomogeneousLittlewoodPaley, hj]

/-- The pieces `ψ_{j+1}` of the inhomogeneous partition are the dyadic cutoffs. -/
@[simp]
theorem inhomogeneousLittlewoodPaley_succ (j : ℕ) :
    φ.inhomogeneousLittlewoodPaley (j + 1) = φ.littlewoodPaley ((j + 1 : ℕ) : ℤ) :=
  φ.inhomogeneousLittlewoodPaley_of_ne_zero j.succ_ne_zero

/-- The value of `ψ_{j+1}` in terms of the bump function, with natural-number powers. -/
theorem inhomogeneousLittlewoodPaley_succ_apply (j : ℕ) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley (j + 1) ξ =
      φ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - φ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  rw [inhomogeneousLittlewoodPaley_succ, littlewoodPaley_apply]
  push_cast
  simp [← zpow_natCast]

/-- **Scaling of the dyadic pieces.** Each `ψ_{j+1}` is the first dyadic piece rescaled to
frequency `2^j`: `ψ_{j+1} ξ = ψ₁ (2^{-j} ξ)`. -/
theorem inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply (j : ℕ) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley (j + 1) ξ =
      φ.inhomogeneousLittlewoodPaley 1 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  simp [inhomogeneousLittlewoodPaley_succ_apply, smul_smul, pow_succ, mul_comm]

/-- The pieces `ψⱼ` of the inhomogeneous partition are even functions, since the bump function `φ`
is radial. -/
@[simp]
theorem inhomogeneousLittlewoodPaley_neg (j : ℕ) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley j (-ξ) = φ.inhomogeneousLittlewoodPaley j ξ := by
  rcases j with _ | j
  · simp [ContDiffBump.neg]
  · simp [inhomogeneousLittlewoodPaley_succ_apply, smul_neg, ContDiffBump.neg]

/-- The pieces of the inhomogeneous partition of the dilation of `φ` by `c` are the pieces of the
partition of `φ` evaluated at `c⁻¹ • ξ`. -/
@[simp]
theorem inhomogeneousLittlewoodPaley_dilate {c : ℝ} (hc : 0 < c) (j : ℕ) (ξ : E) :
    (φ.dilate hc).inhomogeneousLittlewoodPaley j ξ =
      φ.inhomogeneousLittlewoodPaley j (c⁻¹ • ξ) := by
  rcases j with _ | j
  · simp
  · simp only [inhomogeneousLittlewoodPaley_succ_apply, dilate_apply, smul_comm c⁻¹]

/-- Each piece of the inhomogeneous partition is smooth. -/
@[fun_prop]
theorem contDiff_inhomogeneousLittlewoodPaley {n : ℕ∞} (j : ℕ) :
    ContDiff ℝ n (φ.inhomogeneousLittlewoodPaley j) := by
  rcases j with _ | j
  · rw [inhomogeneousLittlewoodPaley_zero]
    exact φ.contDiff
  · rw [inhomogeneousLittlewoodPaley_succ]
    exact φ.contDiff_littlewoodPaley _

/-- The translates `ζ ↦ ψⱼ (ζ + θ)` of the pieces of the inhomogeneous partition are smooth. -/
theorem contDiff_inhomogeneousLittlewoodPaley_comp_add_right {n : ℕ∞} (j : ℕ) (θ : E) :
    ContDiff ℝ n fun ζ ↦ φ.inhomogeneousLittlewoodPaley j (ζ + θ) :=
  (φ.contDiff_inhomogeneousLittlewoodPaley j).comp (contDiff_id.add contDiff_const)

/-- Every piece `ψⱼ` vanishes outside the open ball of radius `2^j φ.rOut`. -/
theorem inhomogeneousLittlewoodPaley_eq_zero_of_le_norm {j : ℕ} {ξ : E}
    (hξ : 2 ^ j * φ.rOut ≤ ‖ξ‖) : φ.inhomogeneousLittlewoodPaley j ξ = 0 := by
  rcases j with _ | j
  · rw [inhomogeneousLittlewoodPaley_zero]
    exact φ.zero_of_le_dist (by simpa using hξ)
  · rw [inhomogeneousLittlewoodPaley_succ]
    exact φ.littlewoodPaley_eq_zero_of_le_norm (by rwa [zpow_natCast])

/-- The piece `ψ_{j+1}` vanishes on the closed ball of radius `2^j φ.rIn`. -/
theorem inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le {j : ℕ} {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ j * φ.rIn) : φ.inhomogeneousLittlewoodPaley (j + 1) ξ = 0 := by
  rw [inhomogeneousLittlewoodPaley_succ]
  exact φ.littlewoodPaley_eq_zero_of_norm_le (by simpa using hξ)

/-- The piece `ψ_{j+1} = φ (2^{-(j+1)} ·) - φ (2^{-j} ·)` equals one where
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, since there its first term is `1` and its second is `0`. -/
theorem inhomogeneousLittlewoodPaley_succ_eq_one_of_le_norm_of_norm_le {j : ℕ} {ξ : E}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.inhomogeneousLittlewoodPaley (j + 1) ξ = 1 := by
  have h₁' : φ.rOut ≤ ‖((2 : ℝ) ^ (j : ℤ))⁻¹ • ξ‖ :=
    (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 (by simpa)
  have h₂' : ‖((2 : ℝ) ^ ((j + 1 : ℕ) : ℤ))⁻¹ • ξ‖ ≤ φ.rIn :=
    (norm_inv_smul_le_iff (zpow_pos two_pos _)).2 (by simpa)
  rw [zpow_natCast] at h₁' h₂'
  rw [inhomogeneousLittlewoodPaley_succ_apply,
    φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h₂'),
    φ.zero_of_le_dist (by rwa [dist_zero_right]), sub_zero]

/-- Where `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, the piece `ψ_{j+1}` equals one and every other piece
of the inhomogeneous partition vanishes. -/
theorem inhomogeneousLittlewoodPaley_eq_ite_of_le_norm_of_norm_le {j : ℕ} {ξ : E}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (k : ℕ) :
    φ.inhomogeneousLittlewoodPaley k ξ = if k = j + 1 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    exact φ.inhomogeneousLittlewoodPaley_succ_eq_one_of_le_norm_of_norm_le h₁ h₂
  · rcases le_or_gt k j with hkj | hkj
    · have hr : 0 < φ.rOut := φ.rOut_pos
      exact φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (le_trans (by gcongr; norm_num) h₁)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hr : 0 < φ.rIn := φ.rIn_pos
      exact φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (h₂.trans (by gcongr <;> first | omega | norm_num))

/-- **The partition at the dyadic points.** If `1 ≤ φ.rIn` and `φ.rOut ≤ 2`, then at a point of
norm `2^j` the piece `ψⱼ` equals `1` and every other piece vanishes: the inhomogeneous partition
selects exactly the index `j` at the frequencies of norm `2^j`. -/
theorem inhomogeneousLittlewoodPaley_eq_ite_of_norm_eq_two_pow (hIn : 1 ≤ φ.rIn)
    (hOut : φ.rOut ≤ 2) {j : ℕ} {ξ : E} (hξ : ‖ξ‖ = 2 ^ j) (i : ℕ) :
    φ.inhomogeneousLittlewoodPaley i ξ = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rcases i with _ | i
    · rw [inhomogeneousLittlewoodPaley_zero]
      exact φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by simpa [hξ] using hIn))
    · refine φ.inhomogeneousLittlewoodPaley_succ_eq_one_of_le_norm_of_norm_le ?_ ?_
      · calc 2 ^ i * φ.rOut ≤ 2 ^ i * 2 := by gcongr
          _ = ‖ξ‖ := by rw [hξ, pow_succ]
      · calc ‖ξ‖ = 2 ^ (i + 1) * 1 := by rw [hξ, mul_one]
          _ ≤ 2 ^ (i + 1) * φ.rIn := by gcongr
  rcases lt_or_gt_of_ne hij with hij | hij
  · refine φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm ?_
    calc 2 ^ i * φ.rOut ≤ 2 ^ i * 2 := by gcongr
      _ = 2 ^ (i + 1) := (pow_succ 2 i).symm
      _ ≤ ‖ξ‖ := hξ ▸ pow_le_pow_right₀ one_le_two hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_add_one.2 (j.zero_le.trans_lt hij)
    refine φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le ?_
    calc ‖ξ‖ = 2 ^ j * 1 := by rw [hξ, mul_one]
      _ ≤ 2 ^ k * φ.rIn := by
        gcongr
        · exact one_le_two
        · omega

/-- On a nontrivial space no piece `ψⱼ` of the inhomogeneous partition is identically zero:
`ψ₀ = φ` is positive at the origin, and `ψⱼ`, `j ≥ 1`, is a dyadic cutoff. -/
theorem exists_inhomogeneousLittlewoodPaley_pos [Nontrivial E] (j : ℕ) :
    ∃ ξ, 0 < φ.inhomogeneousLittlewoodPaley j ξ := by
  rcases j with _ | j
  · exact ⟨0, by simpa using φ.pos_of_mem_ball (mem_ball_self φ.rOut_pos)⟩
  · rw [inhomogeneousLittlewoodPaley_succ]
    exact φ.exists_littlewoodPaley_pos _

/-- The low-frequency piece `ψ₀` is supported in the closed ball of radius `φ.rOut`. -/
theorem tsupport_inhomogeneousLittlewoodPaley_zero_subset :
    tsupport (φ.inhomogeneousLittlewoodPaley 0) ⊆ closedBall 0 φ.rOut := by
  rw [inhomogeneousLittlewoodPaley_zero, φ.tsupport_eq]

/-- The piece `ψ_{j+1}` is supported in the closed annulus
`2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rOut`. -/
theorem tsupport_inhomogeneousLittlewoodPaley_succ_subset (j : ℕ) :
    tsupport (φ.inhomogeneousLittlewoodPaley (j + 1)) ⊆
      {ξ | 2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rOut} := by
  rw [inhomogeneousLittlewoodPaley_succ]
  refine (φ.tsupport_littlewoodPaley_subset _).trans fun ξ hξ ↦ ?_
  simpa [← zpow_natCast] using hξ

/-- Every piece `ψⱼ` of the inhomogeneous partition is supported in the closed ball of radius
`2^j φ.rOut`. -/
theorem tsupport_inhomogeneousLittlewoodPaley_subset_closedBall (j : ℕ) :
    tsupport (φ.inhomogeneousLittlewoodPaley j) ⊆ closedBall 0 (2 ^ j * φ.rOut) := by
  rcases j with _ | j
  · simpa using φ.tsupport_inhomogeneousLittlewoodPaley_zero_subset
  · exact (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j).trans fun ξ hξ ↦
      mem_closedBall_zero_iff.2 hξ.2

/-- On the support of `ψⱼ`, the Japanese bracket `(1 + ‖ξ‖ ^ 2) ^ (1 / 2)` is comparable to `2^j`,
so every power `(1 + ‖ξ‖ ^ 2) ^ (t / 2)` is bounded by a constant independent of `j` times
`(2^j) ^ t`. -/
theorem exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley (t : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (j : ℕ) (ξ : E), ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j) →
      (1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ c * ((2 : ℝ) ^ j) ^ t := by
  set c₁ := min 1 (φ.rIn / 2)
  set c₂ := 1 + φ.rOut
  have hc₁ : 0 < c₁ := lt_min one_pos (half_pos φ.rIn_pos)
  have hc₂ : 0 < c₂ := by linarith [φ.rOut_pos]
  refine ⟨max (c₁ ^ t) (c₂ ^ t), by positivity, fun j ξ hξ ↦ ?_⟩
  set s := Real.sqrt (1 + ‖ξ‖ ^ 2)
  have hs : (1 + ‖ξ‖ ^ 2) ^ (t / 2) = s ^ t := Real.rpow_div_two_eq_sqrt t (by positivity)
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  -- upper bound `s ≤ c₂ 2^j`
  have hupper : s ≤ c₂ * 2 ^ j := by
    have hξ' : ‖ξ‖ ≤ 2 ^ j * φ.rOut :=
      mem_closedBall_zero_iff.1 (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j hξ)
    have h1 : s ≤ 1 + ‖ξ‖ := sqrt_one_add_norm_sq_le ξ
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    nlinarith
  -- lower bound `c₁ 2^j ≤ s`
  have hlower : c₁ * 2 ^ j ≤ s := by
    have hnorm : ‖ξ‖ ≤ s := (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
    have hone : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg ξ])
    rcases j with _ | j
    · simp only [pow_zero, mul_one]
      exact (min_le_left _ _).trans hone
    · have hξ' := (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j hξ).1
      calc c₁ * 2 ^ (j + 1) ≤ φ.rIn / 2 * 2 ^ (j + 1) := by gcongr; exact min_le_right _ _
        _ = 2 ^ j * φ.rIn := by ring
        _ ≤ s := hξ'.trans hnorm
  rw [hs]
  rcases le_total 0 t with ht | ht
  · calc s ^ t ≤ (c₂ * 2 ^ j) ^ t := Real.rpow_le_rpow (by positivity) hupper ht
      _ = c₂ ^ t * ((2 : ℝ) ^ j) ^ t := Real.mul_rpow hc₂.le h2.le
      _ ≤ max (c₁ ^ t) (c₂ ^ t) * ((2 : ℝ) ^ j) ^ t := by gcongr; exact le_max_right _ _
  · calc s ^ t ≤ (c₁ * 2 ^ j) ^ t := Real.rpow_le_rpow_of_nonpos (by positivity) hlower ht
      _ = c₁ ^ t * ((2 : ℝ) ^ j) ^ t := Real.mul_rpow hc₁.le h2.le
      _ ≤ max (c₁ ^ t) (c₂ ^ t) * ((2 : ℝ) ^ j) ^ t := by gcongr; exact le_max_left _ _

/-- The partial sums of the inhomogeneous partition telescope:
`∑_{j ≤ N} ψⱼ ξ = φ (2^{-N} ξ)`. -/
theorem sum_inhomogeneousLittlewoodPaley_range (N : ℕ) (ξ : E) :
    ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley j ξ =
      φ (((2 : ℝ) ^ N)⁻¹ • ξ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, inhomogeneousLittlewoodPaley_succ_apply]
    ring

/-- **Finite cutoff.** On the closed ball of radius `2^N φ.rIn`, the partial sum
`∑_{j ≤ N} ψⱼ` is one. -/
theorem sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le {N : ℕ} {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ N * φ.rIn) :
    ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley j ξ = 1 := by
  rw [φ.sum_inhomogeneousLittlewoodPaley_range, φ.one_of_mem_closedBall]
  rw [mem_closedBall_zero_iff, norm_inv_smul_of_nonneg (pow_nonneg zero_le_two _),
    div_le_iff₀ (pow_pos two_pos _), mul_comm]
  exact hξ

/-- **Finite cutoff.** Outside the open ball of radius `2^N φ.rOut`, the partial sum
`∑_{j ≤ N} ψⱼ` vanishes. -/
theorem sum_inhomogeneousLittlewoodPaley_range_eq_zero_of_le_norm {N : ℕ} {ξ : E}
    (hξ : 2 ^ N * φ.rOut ≤ ‖ξ‖) :
    ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley j ξ = 0 := by
  rw [φ.sum_inhomogeneousLittlewoodPaley_range, φ.zero_of_le_dist]
  rw [dist_zero_right, norm_inv_smul_of_nonneg (pow_nonneg zero_le_two _),
    le_div_iff₀ (pow_pos two_pos _), mul_comm]
  exact hξ

/-- **Finite cutoff.** On the closed ball of radius `2^N φ.rIn`, every piece `ψⱼ` with `N < j`
vanishes. -/
theorem inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le {N j : ℕ} (hj : N < j) {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ N * φ.rIn) : φ.inhomogeneousLittlewoodPaley j ξ = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := Nat.exists_eq_add_one.2 (by omega)
  exact φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (hξ.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le))

/-- **The inhomogeneous Littlewood–Paley partition of unity.** For every `ξ`, `∑ⱼ ψⱼ ξ = 1`, the
sum having only finitely many nonzero terms. -/
theorem hasSum_inhomogeneousLittlewoodPaley (ξ : E) :
    HasSum (fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖ξ‖ / φ.rIn) (one_lt_two (α := ℝ))
  have hN' : ‖ξ‖ ≤ 2 ^ N * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hN).le
  rw [← φ.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le hN']
  exact hasSum_sum_of_ne_finset_zero fun j hj =>
    φ.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le (by simpa using hj) hN'

/-- **The tail of the partition.** If `ψₖ ξ ψᵢ ξ = 0` for `i ≥ k + L`, then
`ψₖ ξ (1 - ∑_{i ≤ N} ψᵢ ξ) = ψₖ ξ ∑_{N < i < k + L} ψᵢ ξ`, since the pieces sum to one. -/
theorem inhomogeneousLittlewoodPaley_mul_one_sub_sum_range {L k : ℕ} {ξ : E}
    (hL : ∀ i, k + L ≤ i →
      φ.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley i ξ = 0)
    (N : ℕ) :
    φ.inhomogeneousLittlewoodPaley k ξ *
        (1 - ∑ i ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley i ξ) =
      φ.inhomogeneousLittlewoodPaley k ξ *
        ∑ i ∈ Finset.Ico (N + 1) (k + L), φ.inhomogeneousLittlewoodPaley i ξ := by
  -- `ψₖ = ∑_{i < M} ψₖ ψᵢ` for `M = max (N + 1) (k + L)`, the terms with `i ≥ M` vanishing.
  have hM : φ.inhomogeneousLittlewoodPaley k ξ =
      φ.inhomogeneousLittlewoodPaley k ξ *
        ∑ i ∈ Finset.range (max (N + 1) (k + L)), φ.inhomogeneousLittlewoodPaley i ξ := by
    rw [Finset.mul_sum]
    have h := (φ.hasSum_inhomogeneousLittlewoodPaley ξ).mul_left
      (φ.inhomogeneousLittlewoodPaley k ξ)
    rw [mul_one] at h
    exact h.unique (hasSum_sum_of_ne_finset_zero fun i hi ↦
      hL i (by simp only [Finset.mem_range, not_lt] at hi; omega))
  have hIco : Finset.Ico (N + 1) (max (N + 1) (k + L)) = Finset.Ico (N + 1) (k + L) := by
    rcases le_total (k + L) (N + 1) with h | h
    · rw [max_eq_left h, Finset.Ico_self, Finset.Ico_eq_empty_of_le h]
    · rw [max_eq_right h]
  rw [mul_sub, mul_one]
  nth_rw 1 [hM]
  rw [← Finset.sum_range_add_sum_Ico _ (le_max_left (N + 1) (k + L)), hIco, mul_add,
    add_sub_cancel_left]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] in
/-- Explicit overlap width between the inhomogeneous Littlewood–Paley partitions of `φ` and `φ'`:
the smallest `n + 1` with `φ.rOut ≤ 2 ^ n * φ'.rIn`, so pieces `ψⱼ` of `φ` and `ψ'ₖ` of `φ'` have
disjoint supports whenever `j + φ.littlewoodPaleyOverlap φ' ≤ k`
(`inhomogeneousLittlewoodPaley_mul_eq_zero`). -/
noncomputable def littlewoodPaleyOverlap {c : E} (φ φ' : ContDiffBump c) : ℕ :=
  Nat.clog 2 ⌈φ.rOut / φ'.rIn⌉₊ + 1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] in
/-- Unfolding `ContDiffBump.littlewoodPaleyOverlap`. -/
theorem littlewoodPaleyOverlap_def {c : E} (φ φ' : ContDiffBump c) :
    φ.littlewoodPaleyOverlap φ' = Nat.clog 2 ⌈φ.rOut / φ'.rIn⌉₊ + 1 :=
  (rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] in
/-- The Littlewood–Paley overlap width is always positive. -/
theorem littlewoodPaleyOverlap_pos {c : E} (φ φ' : ContDiffBump c) :
    0 < φ.littlewoodPaleyOverlap φ' :=
  Nat.succ_pos _

/-- **Explicit finite overlap.** For two bump functions `φ` and `φ'`, the piece `ψⱼ` of the
partition of `φ` and the piece `ψ'ₖ` of the partition of `φ'` have disjoint supports whenever
`j + φ.littlewoodPaleyOverlap φ' ≤ k`. For `φ' = φ` this is the finite overlap of a single
partition. -/
theorem inhomogeneousLittlewoodPaley_mul_eq_zero (φ' : ContDiffBump (0 : E)) {j k : ℕ}
    (hjk : j + φ.littlewoodPaleyOverlap φ' ≤ k) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 := by
  set n := Nat.clog 2 ⌈φ.rOut / φ'.rIn⌉₊
  have hn : φ.rOut ≤ 2 ^ n * φ'.rIn := by
    have hceil : φ.rOut / φ'.rIn ≤ (2 : ℝ) ^ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two ⌈φ.rOut / φ'.rIn⌉₊)
    exact (div_le_iff₀ φ'.rIn_pos).1 hceil
  rw [littlewoodPaleyOverlap_def] at hjk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
  exact mul_eq_zero_of_dyadic_support (a := j) (b := k + 1) (ρ := norm) φ'.rIn_pos.le hn
    (fun x h ↦ φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (ξ := x) (by simpa using h))
    (fun x h ↦ φ'.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (ξ := x) (by simpa using h))
    (by omega) ξ

/-- **Finite overlap.** For two bump functions `φ` and `φ'`, there is `L` such that the piece `ψⱼ`
of the partition of `φ` and the piece `ψ'ₖ` of the partition of `φ'` have disjoint supports
whenever `j + L ≤ k`. For `φ' = φ` this is the finite overlap of a single partition. -/
theorem exists_inhomogeneousLittlewoodPaley_mul_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 :=
  ⟨φ.littlewoodPaleyOverlap φ', fun _ _ hjk ξ ↦ φ.inhomogeneousLittlewoodPaley_mul_eq_zero φ' hjk ξ⟩

/-- **Finite overlap in a window.** The pieces `ψₖ` and `ψᵢ` of the partition have disjoint
supports unless `i` lies in the window `k - L ≤ i < k + L`, for the overlap width
`L = φ.littlewoodPaleyOverlap φ`. -/
theorem inhomogeneousLittlewoodPaley_mul_eq_zero_of_notMem_Ico {k i : ℕ}
    (hi : i ∉ Finset.Ico (k - φ.littlewoodPaleyOverlap φ) (k + φ.littlewoodPaleyOverlap φ))
    (ξ : E) : φ.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley i ξ = 0 := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
  rcases hi with hi | hi
  · rw [mul_comm]
    exact φ.inhomogeneousLittlewoodPaley_mul_eq_zero φ (by omega) ξ
  · exact φ.inhomogeneousLittlewoodPaley_mul_eq_zero φ hi ξ

/-- **The partition of unity seen by one piece.** `∑_{k - L ≤ i < k + L} ψₖ ψᵢ = ψₖ` for the overlap
width `L = φ.littlewoodPaleyOverlap φ`: the pieces sum to one, and only those in the window meet
`ψₖ`. -/
theorem sum_Ico_inhomogeneousLittlewoodPaley_mul (k : ℕ) (ξ : E) :
    ∑ i ∈ Finset.Ico (k - φ.littlewoodPaleyOverlap φ) (k + φ.littlewoodPaleyOverlap φ),
      φ.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley i ξ =
      φ.inhomogeneousLittlewoodPaley k ξ := by
  rw [← Finset.mul_sum, mul_comm]
  refine sum_mul_eq_right_of_mul_eq_zero (e := Nat.cast)
    (fun i j h ↦ φ.inhomogeneousLittlewoodPaley_mul_eq_zero φ (by exact_mod_cast h) ξ)
    (fun _ ↦ φ.hasSum_inhomogeneousLittlewoodPaley ξ) fun i hi ↦ ?_
  rw [abs_sub_lt_iff] at hi
  rw [Finset.mem_Ico]
  omega

/-- **The tail of the partition seen by one piece.** For the overlap width
`L = φ.littlewoodPaleyOverlap φ`, `ψₖ (1 - ∑_{i < N} ψᵢ) = ∑_{k - L ≤ i < k + L, N ≤ i} ψₖ ψᵢ`: the
pieces `ψᵢ` with `i` at least `L` away from `k` do not meet `ψₖ`. -/
theorem mul_one_sub_sum_range_eq_sum_Ico (k N : ℕ) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley k ξ *
        (1 - ∑ i ∈ Finset.range N, φ.inhomogeneousLittlewoodPaley i ξ) =
      ∑ i ∈ Finset.Ico (k - φ.littlewoodPaleyOverlap φ) (k + φ.littlewoodPaleyOverlap φ),
        if N ≤ i then φ.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley i ξ
        else 0 := by
  set W := Finset.Ico (k - φ.littlewoodPaleyOverlap φ) (k + φ.littlewoodPaleyOverlap φ)
  have hN : ∑ i ∈ Finset.range N,
      φ.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley i ξ =
      ∑ i ∈ W, if i < N then
        φ.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley i ξ else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun i hi ↦ ?_) fun i hi hi' ↦
      φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_notMem_Ico (fun hiW ↦ hi' ?_) ξ).symm
    · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact hi.2
    · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hiW, hi⟩
  rw [mul_sub, mul_one, Finset.mul_sum, hN]
  nth_rw 1 [← φ.sum_Ico_inhomogeneousLittlewoodPaley_mul k ξ]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> first | omega | ring

/-- **Translated pieces meet only pieces of comparable size.** If the translate `ψⱼ (· + θ)` and
the piece `ψₖ` are both nonzero at `ζ`, then `2^j ≤ c (1 + ‖θ‖) 2^k` with
`c = 2 (φ.rOut + 1) / φ.rIn`. Applied in both directions, a translation by `θ` moves the
frequencies of `ψⱼ` only to pieces `ψₖ` with `2^|j - k| ≤ c (1 + ‖θ‖)`. -/
theorem two_pow_le_of_inhomogeneousLittlewoodPaley_add_ne_zero {j k : ℕ} {ζ θ : E}
    (hj : φ.inhomogeneousLittlewoodPaley j (ζ + θ) ≠ 0)
    (hk : φ.inhomogeneousLittlewoodPaley k ζ ≠ 0) :
    (2 : ℝ) ^ j ≤ 2 * (φ.rOut + 1) / φ.rIn * (1 + ‖θ‖) * 2 ^ k := by
  have hrIn := φ.rIn_pos
  have hlt := φ.rIn_lt_rOut
  have hk' : ‖ζ‖ < 2 ^ k * φ.rOut :=
    lt_of_not_ge fun h ↦ hk (φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm h)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  rcases j with _ | j
  · have hc : 1 ≤ 2 * (φ.rOut + 1) / φ.rIn := by rw [le_div_iff₀ hrIn]; linarith
    calc (2 : ℝ) ^ 0 = 1 * 1 * 1 := by simp
      _ ≤ 2 * (φ.rOut + 1) / φ.rIn * (1 + ‖θ‖) * 2 ^ k := by
          gcongr
          exact le_add_of_nonneg_right (norm_nonneg _)
  · have hj' : 2 ^ j * φ.rIn < ‖ζ + θ‖ :=
      lt_of_not_ge fun h ↦ hj (φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le h)
    have h1 : 2 ^ j * φ.rIn < 2 ^ k * (φ.rOut + 1) * (1 + ‖θ‖) := by
      calc 2 ^ j * φ.rIn < ‖ζ‖ + ‖θ‖ := hj'.trans_le (norm_add_le _ _)
        _ ≤ 2 ^ k * φ.rOut + ‖θ‖ := by linarith
        _ ≤ 2 ^ k * (φ.rOut + 1) * (1 + ‖θ‖) := by
            nlinarith [norm_nonneg θ, φ.rOut_pos, mul_le_mul_of_nonneg_right h2k (norm_nonneg θ)]
    rw [pow_succ, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hrIn]
    nlinarith

/-- **Distant translated pieces are disjoint.** The product `ψⱼ (ζ + θ) ψₖ ζ` vanishes unless
`2^j ≤ c (1 + ‖θ‖) 2^k` and `2^k ≤ c (1 + ‖θ‖) 2^j`, with `c = 2 (φ.rOut + 1) / φ.rIn`. -/
theorem inhomogeneousLittlewoodPaley_add_mul_eq_zero {j k : ℕ} {θ : E}
    (h : ¬((2 : ℝ) ^ j ≤ 2 * (φ.rOut + 1) / φ.rIn * (1 + ‖θ‖) * 2 ^ k ∧
      (2 : ℝ) ^ k ≤ 2 * (φ.rOut + 1) / φ.rIn * (1 + ‖θ‖) * 2 ^ j)) (ζ : E) :
    φ.inhomogeneousLittlewoodPaley j (ζ + θ) * φ.inhomogeneousLittlewoodPaley k ζ = 0 := by
  by_contra h0
  obtain ⟨hj, hk⟩ := mul_ne_zero_iff.1 h0
  refine h ⟨φ.two_pow_le_of_inhomogeneousLittlewoodPaley_add_ne_zero hj hk, ?_⟩
  have hk' : φ.inhomogeneousLittlewoodPaley k (ζ + θ + -θ) ≠ 0 := by rwa [add_neg_cancel_right]
  simpa using φ.two_pow_le_of_inhomogeneousLittlewoodPaley_add_ne_zero hk' hj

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

/-- Every piece of the inhomogeneous partition takes values in `[-1, 1]`. -/
theorem abs_inhomogeneousLittlewoodPaley_le_one (j : ℕ) (ξ : E) :
    |φ.inhomogeneousLittlewoodPaley j ξ| ≤ 1 := by
  rcases j with _ | j
  · rw [inhomogeneousLittlewoodPaley_zero, abs_of_nonneg φ.nonneg]
    exact φ.le_one
  · rw [inhomogeneousLittlewoodPaley_succ]
    exact φ.abs_littlewoodPaley_le_one _ ξ

/-- **Bounded overlap.** There is `L`, depending only on `φ`, such that at every `ξ` at most `L`
pieces of the partition are nonzero, over any finite set of indices. -/
theorem exists_card_filter_inhomogeneousLittlewoodPaley_ne_zero_le :
    ∃ L : ℕ, ∀ (s : Finset ℕ) (ξ : E),
      (s.filter fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ ≠ 0).card ≤ L := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  exact ⟨L, fun s ξ ↦ card_filter_ne_zero_le_of_mul_eq_zero Nat.cast_injective
    (fun j k h ↦ hL j k (by exact_mod_cast h) ξ) s⟩

/-- **Bounded sum of squares.** There is `L`, depending only on `φ`, with `∑ⱼ ψⱼ ξ ² ≤ L` for every
`ξ`, over any finite set of indices: at each `ξ` at most `L` consecutive pieces are nonzero, and
each lies in `[-1, 1]`. -/
theorem exists_sum_sq_inhomogeneousLittlewoodPaley_le :
    ∃ L : ℕ, ∀ (s : Finset ℕ) (ξ : E), ∑ j ∈ s, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 ≤ L := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  exact ⟨L, fun s ξ ↦ sum_sq_le_of_mul_eq_zero Nat.cast_injective
    (fun j k h ↦ hL j k (by exact_mod_cast h) ξ) (φ.abs_inhomogeneousLittlewoodPaley_le_one · ξ) s⟩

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

/-- At every `ξ` the squares `ψⱼ ξ ²` of the pieces are summable over `j`. -/
theorem summable_inhomogeneousLittlewoodPaley_sq (ξ : E) :
    Summable fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_inhomogeneousLittlewoodPaley_le
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hL s ξ

/-- **Bounded sum of squares**, `tsum` form. There is `L`, depending only on `φ`, with
`∑' j, ψⱼ ξ ² ≤ L` for every `ξ`. -/
theorem exists_tsum_inhomogeneousLittlewoodPaley_sq_le :
    ∃ L : ℕ, ∀ ξ : E, ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 ≤ L := by
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_inhomogeneousLittlewoodPaley_le
  exact ⟨L, fun ξ ↦ Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hL s ξ⟩

/-- **Sum of squares bounded below.** There is `L > 0`, depending only on `φ`, with
`1 ≤ L ∑_{j ≤ N} ψⱼ ξ ²` whenever `‖ξ‖ ≤ 2^N φ.rIn`, that is, whenever the pieces of index at most
`N` already sum to `1` at `ξ`. Together with `exists_sum_sq_inhomogeneousLittlewoodPaley_le`, the
sum of squares of the pieces is comparable to `1`. -/
theorem exists_one_le_mul_sum_sq_inhomogeneousLittlewoodPaley :
    ∃ L : ℕ, 0 < L ∧ ∀ (N : ℕ) (ξ : E), ‖ξ‖ ≤ 2 ^ N * φ.rIn →
      1 ≤ L * ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
  obtain ⟨L, hL⟩ := φ.exists_card_filter_inhomogeneousLittlewoodPaley_ne_zero_le
  refine ⟨L + 1, L.succ_pos, fun N ξ hξ ↦ ?_⟩
  set s := Finset.range (N + 1)
  set t := s.filter fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ ≠ 0
  have hsum : ∑ j ∈ t, φ.inhomogeneousLittlewoodPaley j ξ = 1 := by
    rw [Finset.sum_filter_ne_zero, φ.sum_inhomogeneousLittlewoodPaley_range,
      φ.one_of_mem_closedBall]
    rw [mem_closedBall_zero_iff, norm_inv_smul_of_nonneg (pow_nonneg zero_le_two _),
      div_le_iff₀ (pow_pos two_pos _), mul_comm]
    exact hξ
  have hsq : ∑ j ∈ t, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 ≤
      ∑ j ∈ s, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  calc (1 : ℝ) = (∑ j ∈ t, φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := by rw [hsum, one_pow]
    _ ≤ t.card * ∑ j ∈ t, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (L + 1 : ℕ) * ∑ j ∈ s, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
        gcongr
        exact_mod_cast (hL s ξ).trans L.le_succ

end HasContDiffBump

section FiniteDimensional

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E))

/-- Each Littlewood–Paley cutoff `ψⱼ` is compactly supported. -/
theorem hasCompactSupport_littlewoodPaley (j : ℤ) : HasCompactSupport (φ.littlewoodPaley j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 ^ j * φ.rOut)) fun ξ hξ ↦
    φ.littlewoodPaley_eq_zero_of_le_norm
      (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le

/-- Each Littlewood–Paley cutoff, viewed as a complex-valued symbol, is compactly supported. -/
theorem hasCompactSupport_ofReal_littlewoodPaley (j : ℤ) :
    HasCompactSupport (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :=
  (φ.hasCompactSupport_littlewoodPaley j).comp_left Complex.ofReal_zero

/-- Each Littlewood–Paley cutoff `ψⱼ` has temperate growth, so it is a Fourier multiplier on
Schwartz functions and on tempered distributions. -/
@[fun_prop]
theorem hasTemperateGrowth_littlewoodPaley (j : ℤ) : (φ.littlewoodPaley j).HasTemperateGrowth :=
  (φ.hasCompactSupport_littlewoodPaley j).hasTemperateGrowth (φ.contDiff_littlewoodPaley j)

/-- The Littlewood–Paley cutoffs, viewed as complex-valued symbols, have temperate growth, so they
are Fourier multipliers on Schwartz functions and on tempered distributions. -/
theorem hasTemperateGrowth_ofReal_littlewoodPaley (j : ℤ) :
    (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- **Derivative bounds for the Littlewood–Paley cutoffs.** The `k`-th derivative of `ψⱼ` is
bounded by `B / 2^{jk}`, with `B` independent of `j`. -/
theorem exists_norm_iteratedFDeriv_littlewoodPaley_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℤ) (ξ : E),
      ‖iteratedFDeriv ℝ k (φ.littlewoodPaley j) ξ‖ ≤ B / (2 ^ j) ^ k := by
  obtain ⟨M, hM⟩ := (φ.contDiff.continuous_iteratedFDeriv (m := k) (mod_cast le_top)
    |>.norm).bounded_above_of_compact_support
    (φ.hasCompactSupport.iteratedFDeriv k).norm
  simp only [norm_norm] at hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- Each term `φ (c • ξ)` has `k`-th derivative of norm at most `|c|^k M`.
  have hterm : ∀ (c : ℝ) (ξ : E),
      ‖iteratedFDeriv ℝ k (fun y ↦ φ (c • y)) ξ‖ ≤ |c| ^ k * M := fun c ξ ↦ by
    rw [iteratedFDeriv_comp_const_smul c φ.contDiff, norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  refine ⟨(1 + 2 ^ k) * M, by positivity, fun j ξ ↦ ?_⟩
  have hsub : ‖iteratedFDeriv ℝ k (φ.littlewoodPaley j) ξ‖ ≤
      ‖iteratedFDeriv ℝ k (fun y ↦ φ (((2 : ℝ) ^ j)⁻¹ • y)) ξ‖ +
        ‖iteratedFDeriv ℝ k (fun y ↦ φ (((2 : ℝ) ^ (j - 1))⁻¹ • y)) ξ‖ := by
    unfold littlewoodPaley
    rw [fun_iteratedFDeriv_sub_apply (f := fun y ↦ φ (((2 : ℝ) ^ j)⁻¹ • y))
        (g := fun y ↦ φ (((2 : ℝ) ^ (j - 1))⁻¹ • y))
        ((φ.contDiff.comp (contDiff_const_smul _)).contDiffAt)
        ((φ.contDiff.comp (contDiff_const_smul _)).contDiffAt)]
    exact norm_sub_le _ _
  refine hsub.trans ((add_le_add (hterm _ ξ) (hterm _ ξ)).trans_eq ?_)
  rw [zpow_sub_one₀ two_ne_zero]
  simp only [abs_inv, abs_mul, abs_zpow, abs_two, inv_pow, mul_pow]
  field_simp

section Integral

open MeasureTheory Module

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The integral of `g ∘ ψₖ` against an additive Haar measure is `2^{kn}` times that of
`g ∘ ψ₀`, since `ψₖ = ψ₀ (2^{-k} ·)`. -/
theorem integral_comp_littlewoodPaley {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) (k : ℤ) :
    ∫ ξ, g (φ.littlewoodPaley k ξ) ∂μ =
      ((2 : ℝ) ^ k) ^ finrank ℝ E • ∫ ξ, g (φ.littlewoodPaley 0 ξ) ∂μ := by
  simp_rw [φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply k]
  exact Measure.integral_comp_inv_smul_of_nonneg μ (fun ξ ↦ g (φ.littlewoodPaley 0 ξ))
    (zpow_nonneg zero_le_two k)

/-- `∫ ψₖ = 2^{kn} ∫ ψ₀` against an additive Haar measure. -/
theorem integral_littlewoodPaley (k : ℤ) :
    ∫ ξ, φ.littlewoodPaley k ξ ∂μ =
      ((2 : ℝ) ^ k) ^ finrank ℝ E * ∫ ξ, φ.littlewoodPaley 0 ξ ∂μ :=
  φ.integral_comp_littlewoodPaley μ id k

/-- On a nonzero space `ψ₀` has positive integral against an additive Haar measure, because
`∫ ψ₀ = (1 - 2^{-n}) ∫ φ`. -/
theorem integral_littlewoodPaley_zero_pos [Nontrivial E] :
    0 < ∫ ξ, φ.littlewoodPaley 0 ξ ∂μ := by
  have hψ : ∀ ξ : E, φ.littlewoodPaley 0 ξ = φ ξ - φ ((2 : ℝ) • ξ) := fun ξ ↦ by
    simp [littlewoodPaley_apply]
  have h2 : ∫ ξ, φ ((2 : ℝ) • ξ) ∂μ = ((2 : ℝ) ^ finrank ℝ E)⁻¹ * ∫ ξ, φ ξ ∂μ := by
    rw [Measure.integral_comp_smul_of_nonneg μ (fun ξ ↦ φ ξ) 2 (hR := zero_le_two),
      smul_eq_mul]
  simp_rw [hψ]
  rw [integral_sub φ.integrable (φ.integrable.comp_smul two_ne_zero), h2, ← one_sub_mul]
  refine mul_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two ?_))) φ.integral_pos
  exact finrank_pos.ne'

/-- On a nonzero space every cutoff `ψₖ` has positive integral against an additive Haar
measure. -/
theorem integral_littlewoodPaley_pos [Nontrivial E] (k : ℤ) :
    0 < ∫ ξ, φ.littlewoodPaley k ξ ∂μ := by
  rw [φ.integral_littlewoodPaley μ k]
  exact mul_pos (pow_pos (zpow_pos two_pos k) _) (φ.integral_littlewoodPaley_zero_pos μ)

end Integral

/-- Each piece of the inhomogeneous partition is compactly supported. -/
theorem hasCompactSupport_inhomogeneousLittlewoodPaley (j : ℕ) :
    HasCompactSupport (φ.inhomogeneousLittlewoodPaley j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 ^ j * φ.rOut)) fun ξ hξ ↦
    φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
      (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le

/-- The translates `ζ ↦ ψⱼ (ζ + θ)` of the pieces of the inhomogeneous partition are compactly
supported. -/
theorem hasCompactSupport_inhomogeneousLittlewoodPaley_comp_add_right (j : ℕ) (θ : E) :
    HasCompactSupport fun ζ ↦ φ.inhomogeneousLittlewoodPaley j (ζ + θ) :=
  (φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_homeomorph (Homeomorph.addRight θ)

/-- Each piece of the inhomogeneous partition has temperate growth, so it is a Fourier multiplier
on Schwartz functions and on tempered distributions. -/
@[fun_prop]
theorem hasTemperateGrowth_inhomogeneousLittlewoodPaley (j : ℕ) :
    (φ.inhomogeneousLittlewoodPaley j).HasTemperateGrowth :=
  (φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).hasTemperateGrowth
    (φ.contDiff_inhomogeneousLittlewoodPaley j)

/-- The pieces of the inhomogeneous partition, viewed as complex-valued symbols, have temperate
growth, so they are Fourier multipliers on Schwartz functions and on tempered distributions. -/
theorem hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley (j : ℕ) :
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- **Derivative bounds for the inhomogeneous partition.** The `k`-th derivative of `ψⱼ` is
bounded by `B / 2^{jk}`, with `B` independent of `j`. -/
theorem exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (φ.inhomogeneousLittlewoodPaley j) ξ‖ ≤ B / (2 ^ j) ^ k := by
  obtain ⟨B, hB0, hB⟩ := φ.exists_norm_iteratedFDeriv_littlewoodPaley_le k
  obtain ⟨M, -, hM⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff k
  refine ⟨max B M, le_max_of_le_left hB0, fun j ξ ↦ ?_⟩
  rcases j with _ | j
  · simpa using (hM k le_rfl ξ).trans (le_max_right B M)
  · rw [inhomogeneousLittlewoodPaley_succ]
    refine (hB _ ξ).trans ?_
    rw [zpow_natCast]
    exact div_le_div_of_nonneg_right (le_max_left B M) (by positivity)

/-- **The cutoffs are a bounded family of symbols of order zero.** The `k`-th derivative of `ψⱼ`
satisfies `‖D^k ψⱼ ξ‖ (1 + ‖ξ‖) ^ k ≤ B` with `B` independent of `j`: the factor `2^{-jk}` from the
derivative compensates `1 + ‖ξ‖ ≤ 2^j (1 + φ.rOut)` on the support of `ψⱼ`. -/
theorem exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (φ.inhomogeneousLittlewoodPaley j) ξ‖ * (1 + ‖ξ‖) ^ k ≤ B := by
  obtain ⟨B, hB0, hB⟩ := φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le k
  have hr := φ.rOut_pos
  refine ⟨B * (1 + φ.rOut) ^ k, by positivity, fun j ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j)
  · have hξ' : ‖ξ‖ ≤ 2 ^ j * φ.rOut :=
      mem_closedBall_zero_iff.1 (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j hξ)
    calc ‖iteratedFDeriv ℝ k (φ.inhomogeneousLittlewoodPaley j) ξ‖ * (1 + ‖ξ‖) ^ k
        ≤ B / (2 ^ j) ^ k * (2 ^ j * (1 + φ.rOut)) ^ k := by
          refine mul_le_mul (hB j ξ) ?_ (by positivity) (by positivity)
          gcongr
          have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
          nlinarith
      _ = B * (1 + φ.rOut) ^ k := by
          rw [mul_pow]
          field_simp
  · rw [Function.notMem_support.1 (fun h ↦ hξ (support_iteratedFDeriv_subset (𝕜 := ℝ) k h)),
      norm_zero, zero_mul]
    positivity

/-- The bound `exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_le` with the Japanese
bracket weight: `‖D^k ψⱼ ξ‖ (1 + ‖ξ‖ ^ 2) ^ (k / 2) ≤ B` with `B` independent of `j`. -/
theorem exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (φ.inhomogeneousLittlewoodPaley j) ξ‖ *
        (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ B := by
  obtain ⟨B, hB0, hB⟩ := φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_le k
  refine ⟨B, hB0, fun j ξ ↦ le_trans ?_ (hB j ξ)⟩
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast]
  gcongr
  exact sqrt_one_add_norm_sq_le ξ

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
