/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Inhomogeneous Littlewood–Paley partition

Let `φ : E → ℝ` be a smooth bump function on a real normed space, equal to `1` on
`closedBall 0 φ.rIn` and supported in `ball 0 φ.rOut`. Keeping `φ` itself as a low-frequency piece
and using the dyadic cutoffs `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` (`ContDiffBump.littlewoodPaley`)
for `j ≥ 1` gives the **inhomogeneous Littlewood–Paley partition** `ψ₀ = φ, ψ₁, ψ₂, …`, which sums
to `1` on all of `E`. Its partial sums are `∑_{j ≤ N} ψⱼ = φ (2^{-N} ·)`, each `ψ_{j+1}` is the
rescaling `ψ₁ (2^{-j} ·)`, and pieces whose indices differ by at least a fixed `L` have disjoint
supports, so that `∑ⱼ ψⱼ ξ ²` is bounded independently of `ξ`. The same holds for the pieces of
the partitions of two different bump functions, so the two partitions differ only between pieces of
nearby index. This is the partition used to decompose a tempered distribution into frequency blocks
for Besov and Bessel-potential spaces.

For the enlarged cutoffs `Ψⱼ = ∑_{j + 1 - L ≤ k < j + L} ψₖ`, see
`TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged`.

## Main declarations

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
* `ContDiffBump.apply_inv_smul_mul_apply_inv_smul_of_rOut_le`: if `φ'.rOut ≤ 2^L φ.rIn`, then
  `φ (2^{-(a+L)} ·)` is `1` on the support of `φ' (2^{-a} ·)`.
* `ContDiffBump.exists_inhomogeneousLittlewoodPaley_pos`: on a nontrivial space no piece `ψⱼ`
  is identically zero.
* `ContDiffBump.littlewoodPaleyOverlap`, `ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero`,
  and `ContDiffBump.exists_inhomogeneousLittlewoodPaley_mul_eq_zero`: explicit overlap width and
  finite overlap of the pieces, also between the partitions of two bump functions, and
  `ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul`: if
  `φ.rOut ≤ 2 φ'.rIn`, then `ψⱼ ψ'ₖ = 0` for `j + 2 ≤ k`, with the symmetric single-partition
  form `ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero_of_add_two_le_or_add_two_le`;
  both follow from `ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_pow_mul`
  (`φ.rOut ≤ 2 ^ n φ'.rIn` gives width `n + 1`).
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
  the support of `ψⱼ`, `(1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ c (2^j) ^ t` with `c` independent of `j`, and
  the reverse bound
  `exists_rpow_le_mul_one_add_norm_sq_rpow_of_mem_tsupport_inhomogeneousLittlewoodPaley`.
* `ContDiffBump.exists_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq_le` and
  `exists_one_add_norm_sq_rpow_sq_le_mul_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq`:
  the power-weighted sum of squares `∑ⱼ ((2^j)^s ψⱼ ξ)²`, summable by
  `ContDiffBump.summable_rpow_mul_inhomogeneousLittlewoodPaley_sq`, is comparable to
  `((1 + ‖ξ‖²)^{s/2})²`, uniformly in `ξ`. This is the pointwise statement behind
  `B^s_{2,2} = H^{s,2}`.
* `ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le`: the uniform rescaled
  derivative bounds for the inhomogeneous partition, and
  `ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_le`: their weighted
  form `‖D^k ψⱼ ξ‖ (1 + ‖ξ‖) ^ k ≤ B`, so the pieces form a bounded family of symbols of order
  zero; `ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le` is the
  same bound with the Japanese bracket weight `(1 + ‖ξ‖ ^ 2) ^ (k / 2)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2 (the
  inhomogeneous partition).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.2.
-/

public section

open Metric Set TauCeti
open scoped ContDiff

namespace ContDiffBump

/-- The outer radius `2^{k+1} φ.rOut` of the `(k+1)`-st dyadic annulus is `B` times its inner
radius `2^k φ.rIn`, for `B = 2 φ.rOut / φ.rIn`. -/
theorem two_mul_rOut_div_rIn_mul {E : Type*} {c : E} (φ : ContDiffBump c) (k : ℕ) :
    2 * φ.rOut / φ.rIn * (2 ^ k * φ.rIn) = 2 ^ (k + 1) * φ.rOut := by
  field_simp [φ.rIn_pos.ne']
  ring

/-- Every radius `r` is at most some dyadic dilate `2^N φ.rIn` of the inner radius, so every point
lies in a ball on which the finite cutoffs of the partition apply. -/
theorem exists_le_two_pow_mul_rIn {E : Type*} {c : E} (φ : ContDiffBump c) (r : ℝ) :
    ∃ N : ℕ, r ≤ 2 ^ N * φ.rIn := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r / φ.rIn) (one_lt_two (α := ℝ))
  exact ⟨N, ((div_lt_iff₀ φ.rIn_pos).1 hN).le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `φ'.rOut ≤ 2^L φ.rIn`, then the rescaled bump function `φ (2^{-(a+L)} ·)` is `1` on the
support of `φ' (2^{-a} ·)`, so multiplying `φ' (2^{-a} ·)` by it changes nothing. -/
theorem apply_inv_smul_mul_apply_inv_smul_of_rOut_le [HasContDiffBump E]
    {φ φ' : ContDiffBump (0 : E)} {L : ℕ} (hL : φ'.rOut ≤ 2 ^ L * φ.rIn) (a : ℤ) (ξ : E) :
    φ' (((2 : ℝ) ^ a)⁻¹ • ξ) * φ (((2 : ℝ) ^ (a + L))⁻¹ • ξ) = φ' (((2 : ℝ) ^ a)⁻¹ • ξ) := by
  by_cases hξ : φ' (((2 : ℝ) ^ a)⁻¹ • ξ) = 0
  · rw [hξ, zero_mul]
  have hle : ‖((2 : ℝ) ^ a)⁻¹ • ξ‖ ≤ φ'.rOut := by
    by_contra h
    exact hξ (φ'.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 h).le))
  have hscale : ((2 : ℝ) ^ (a + L))⁻¹ • ξ = ((2 : ℝ) ^ L)⁻¹ • ((2 : ℝ) ^ a)⁻¹ • ξ := by
    rw [smul_smul, zpow_add₀ two_ne_zero, zpow_natCast, mul_inv_rev]
  have hnorm : ‖((2 : ℝ) ^ (a + L))⁻¹ • ξ‖ ≤ φ.rIn := by
    calc _ = ((2 : ℝ) ^ L)⁻¹ * ‖((2 : ℝ) ^ a)⁻¹ • ξ‖ := by
          rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ((2 : ℝ) ^ L)⁻¹ * (2 ^ L * φ.rIn) := by gcongr; exact hle.trans hL
      _ = φ.rIn := by field_simp
  rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hnorm), mul_one]

section HasContDiffBump

variable [HasContDiffBump E] (φ : ContDiffBump (0 : E))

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
  obtain ⟨N, hN⟩ := φ.exists_le_two_pow_mul_rIn ‖ξ‖
  rw [← φ.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le hN]
  exact hasSum_sum_of_ne_finset_zero fun j hj =>
    φ.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le (by simpa using hj) hN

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

/-- **Finite overlap from a dyadic ratio.** If `φ.rOut ≤ 2 ^ n φ'.rIn`, the piece `ψⱼ` of the
partition of `φ` and the piece `ψ'ₖ` of the partition of `φ'` have disjoint supports whenever
`j + n + 1 ≤ k`. -/
theorem inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_pow_mul (φ' : ContDiffBump (0 : E))
    {n : ℕ} (hn : φ.rOut ≤ 2 ^ n * φ'.rIn) {j k : ℕ} (hjk : j + n + 1 ≤ k) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
  exact mul_eq_zero_of_dyadic_support (a := j) (b := k + 1) (ρ := norm) φ'.rIn_pos.le hn
    (fun x h ↦ φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (ξ := x) (by simpa using h))
    (fun x h ↦ φ'.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (ξ := x) (by simpa using h))
    (by omega) ξ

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
  exact φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_pow_mul φ' hn (by omega) ξ

/-- **Finite overlap.** For two bump functions `φ` and `φ'`, there is `L` such that the piece `ψⱼ`
of the partition of `φ` and the piece `ψ'ₖ` of the partition of `φ'` have disjoint supports
whenever `j + L ≤ k`. For `φ' = φ` this is the finite overlap of a single partition. -/
theorem exists_inhomogeneousLittlewoodPaley_mul_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 :=
  ⟨φ.littlewoodPaleyOverlap φ', fun _ _ hjk ξ ↦ φ.inhomogeneousLittlewoodPaley_mul_eq_zero φ' hjk ξ⟩

/-- **Overlap of width two.** If `φ.rOut ≤ 2 φ'.rIn`, the piece `ψⱼ` of the partition of `φ` and the
piece `ψ'ₖ` of the partition of `φ'` have disjoint supports whenever `j + 2 ≤ k`. For `φ' = φ`
the hypothesis holds for a bump function equal to `1` on the ball of radius `1` and supported in
the ball of radius `2`, and then only neighbouring pieces meet. -/
theorem inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul
    (φ' : ContDiffBump (0 : E)) (h : φ.rOut ≤ 2 * φ'.rIn) {j k : ℕ} (hjk : j + 2 ≤ k) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 :=
  φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_pow_mul φ' (n := 1) (by rwa [pow_one])
    (by omega) ξ

/-- **Only neighbouring pieces meet.** If `φ.rOut ≤ 2 φ.rIn`, then `ψⱼ ψₖ = 0` whenever
`j + 2 ≤ k` or `k + 2 ≤ j`. -/
theorem inhomogeneousLittlewoodPaley_mul_eq_zero_of_add_two_le_or_add_two_le
    (h : φ.rOut ≤ 2 * φ.rIn) {j k : ℕ} (hjk : j + 2 ≤ k ∨ k + 2 ≤ j) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0 := by
  rcases hjk with hjk | hjk
  · exact φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ h hjk ξ
  · rw [mul_comm]
    exact φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ h hjk ξ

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

/-- At every point only the pieces of index at most some `N` are nonzero, so the weighted squares
`((2^j)^s ψⱼ ξ)²` are summable. -/
theorem summable_rpow_mul_inhomogeneousLittlewoodPaley_sq (s : ℝ) (ξ : E) :
    Summable fun j : ℕ ↦ (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := by
  obtain ⟨N, hN⟩ := φ.exists_le_two_pow_mul_rIn ‖ξ‖
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj ↦ ?_
  rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le (by simpa using hj) hN]
  simp

/-- On the support of `ψⱼ`, `(2^j)^t` is bounded by a constant independent of `j` times
`(1 + ‖ξ‖ ^ 2) ^ (t / 2)`: the reverse of
`exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley`. -/
theorem exists_rpow_le_mul_one_add_norm_sq_rpow_of_mem_tsupport_inhomogeneousLittlewoodPaley
    (t : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (j : ℕ) (ξ : E), ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j) →
      ((2 : ℝ) ^ j) ^ t ≤ c * (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by
  obtain ⟨c, hc, h⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley (-t)
  refine ⟨c, hc, fun j ξ hξ ↦ ?_⟩
  -- Invert `(1 + ‖ξ‖²)^{-t/2} ≤ c (2^j)^{-t}`.
  have hle := h j ξ hξ
  rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)] at hle
  calc ((2 : ℝ) ^ j) ^ t = ((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
        ((1 + ‖ξ‖ ^ 2) ^ (t / 2))⁻¹ := by field_simp
    _ ≤ ((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (t / 2) * (c * (((2 : ℝ) ^ j) ^ t)⁻¹) := by
        gcongr
    _ = c * (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by field_simp

/-- **Upper bound for the power-weighted sum of squares.** There is `C`, depending only on `φ` and
`s`, such that `∑ⱼ ((2^j)^s ψⱼ ξ)² ≤ C ((1 + ‖ξ‖²)^{s/2})²` for every `ξ`. -/
theorem exists_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      ∑' j : ℕ, (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 ≤
        C * ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 := by
  obtain ⟨A, -, hAj⟩ :=
    φ.exists_rpow_le_mul_one_add_norm_sq_rpow_of_mem_tsupport_inhomogeneousLittlewoodPaley s
  obtain ⟨L, hL⟩ := φ.exists_tsum_inhomogeneousLittlewoodPaley_sq_le
  refine ⟨A ^ 2 * L, by positivity, fun ξ ↦ ?_⟩
  set w := (1 + ‖ξ‖ ^ 2) ^ (s / 2)
  -- Each term is at most `(A w)² ψⱼ ξ ²`, and the squares `ψⱼ ξ ²` sum to at most `L`.
  calc ∑' j : ℕ, (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2
      ≤ ∑' j : ℕ, (A * w) ^ 2 * φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
        refine (φ.summable_rpow_mul_inhomogeneousLittlewoodPaley_sq s ξ).tsum_le_tsum (fun j ↦ ?_)
          ((φ.summable_inhomogeneousLittlewoodPaley_sq ξ).mul_left _)
        rcases eq_or_ne (φ.inhomogeneousLittlewoodPaley j ξ) 0 with h | h
        · simp [h]
        rw [mul_pow]
        gcongr
        exact hAj j ξ (subset_tsupport _ h)
    _ = (A * w) ^ 2 * ∑' j : ℕ, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := tsum_mul_left
    _ ≤ (A * w) ^ 2 * L := by gcongr; exact hL ξ
    _ = A ^ 2 * L * w ^ 2 := by ring

/-- **Lower bound for the power-weighted sum of squares.** There is `C`, depending only on `φ` and
`s`, such that `((1 + ‖ξ‖²)^{s/2})² ≤ C ∑ⱼ ((2^j)^s ψⱼ ξ)²` for every `ξ`: the squares `ψⱼ ξ ²` sum
to at least a positive constant. -/
theorem exists_one_add_norm_sq_rpow_sq_le_mul_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 ≤
        C * ∑' j : ℕ, (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := by
  obtain ⟨B, -, hBj⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley s
  obtain ⟨L, -, hL⟩ := φ.exists_one_le_mul_sum_sq_inhomogeneousLittlewoodPaley
  refine ⟨L * B ^ 2, by positivity, fun ξ ↦ ?_⟩
  set w := (1 + ‖ξ‖ ^ 2) ^ (s / 2)
  -- The squares `ψⱼ ξ ²` sum to at least `1 / L`.
  have hone : 1 ≤ L * ∑' j : ℕ, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
    obtain ⟨N, hN⟩ := φ.exists_le_two_pow_mul_rIn ‖ξ‖
    refine (hL N ξ hN).trans ?_
    gcongr
    exact (φ.summable_inhomogeneousLittlewoodPaley_sq ξ).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  -- Each term `w² ψⱼ ξ ²` is at most `B² ((2^j)^s ψⱼ ξ)²`.
  have hterm : ∀ j : ℕ, w ^ 2 * φ.inhomogeneousLittlewoodPaley j ξ ^ 2 ≤
      B ^ 2 * (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := fun j ↦ by
    rcases eq_or_ne (φ.inhomogeneousLittlewoodPaley j ξ) 0 with h | h
    · simp [h]
    calc w ^ 2 * φ.inhomogeneousLittlewoodPaley j ξ ^ 2
        ≤ (B * ((2 : ℝ) ^ j) ^ s) ^ 2 * φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
          gcongr
          exact hBj j ξ (subset_tsupport _ h)
      _ = B ^ 2 * (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := by ring
  calc w ^ 2 ≤ w ^ 2 * (L * ∑' j : ℕ, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg _) hone
    _ = L * ∑' j : ℕ, w ^ 2 * φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
        rw [tsum_mul_left]; ring
    _ ≤ L * ∑' j : ℕ, B ^ 2 * (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
        mul_le_mul_of_nonneg_left (((φ.summable_inhomogeneousLittlewoodPaley_sq ξ).mul_left _
          ).tsum_le_tsum hterm
            ((φ.summable_rpow_mul_inhomogeneousLittlewoodPaley_sq s ξ).mul_left _))
          (Nat.cast_nonneg L)
    _ = L * B ^ 2 * ∑' j : ℕ, (((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := by
        rw [tsum_mul_left]; ring

end HasContDiffBump

section FiniteDimensional

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E))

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

end FiniteDimensional

end ContDiffBump
