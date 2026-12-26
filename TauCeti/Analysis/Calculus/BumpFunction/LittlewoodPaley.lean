/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Normed.Module.Ball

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

For the inhomogeneous partition `ψ₀ = φ, ψ₁, ψ₂, …` summing to `1` on all of `E`, see
`TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous`; for the enlarged cutoffs
`Ψⱼ = ∑_{j + 1 - L ≤ k < j + L} ψₖ`, see
`TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged`.

## Main declarations

* `TauCeti.mul_eq_zero_of_dyadic_support`: if `f` vanishes where `2 ^ a * R ≤ ρ ξ`, `g` vanishes
  where `ρ ξ ≤ 2 ^ (b - 1) * r`, and `R ≤ 2 ^ n * r` with `0 ≤ r`, then `f` and `g` have disjoint
  supports once `a + n + 1 ≤ b`.
* `TauCeti.norm_iteratedFDeriv_comp_smul_sub_comp_smul_le`: if `‖D^k f‖ ≤ M`, then the `k`-th
  derivative of `f (a ·) - f (b ·)` is at most `(‖a‖ ^ k + ‖b‖ ^ k) M`.
* `ContDiffBump.exists_rOut_lt_two_pow_mul_rIn`: `φ.rOut < 2^N φ.rIn` for some `N`.
* `ContDiffBump.littlewoodPaley`: the dyadic cutoff `ψⱼ`.
* `ContDiffBump.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply`: `ψⱼ` is the rescaling
  `ψ₀ (2^{-j} ·)`, and so the cutoff `(2π‖ξ‖)^s ψⱼ ξ` weighted by a Riesz symbol is `(2^j)^s` times
  the rescaling of `(2π‖ξ‖)^s ψ₀ ξ`
  (`ContDiffBump.rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero`). These weighted
  cutoffs multiply by adding the orders
  (`ContDiffBump.rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley`).
* `ContDiffBump.littlewoodPaley_apply_zero`: `ψⱼ 0 = 0`.
* `ContDiffBump.sum_littlewoodPaley_Ioc`: the telescoping partial sums.
* `ContDiffBump.littlewoodPaley_eq_zero_of_notMem_Ioc`: if `2^a φ.rOut ≤ ‖ξ‖ ≤ 2^b φ.rIn`, only
  the cutoffs `ψⱼ` with `a < j ≤ b` can be nonzero at `ξ`, and
  `ContDiffBump.exists_finset_eventually_littlewoodPaley_eq_zero`: near every `ξ₀ ≠ 0` only
  finitely many cutoffs are nonzero, and
  `ContDiffBump.exists_finset_littlewoodPaley_eq_zero`: at every point only finitely many cutoffs
  are nonzero.
* `ContDiffBump.hasSum_littlewoodPaley`: `∑ⱼ ψⱼ ξ = 1` for `ξ ≠ 0`.
* `ContDiffBump.exists_apply_zpow_inv_smul_mul_littlewoodPaley_eq_zero`: the low-pass symbol
  `φ (2^{-j} ·)` misses the cutoffs `ψ'ₖ` with `k ≥ j + L`.
* `ContDiffBump.littlewoodPaley_mul_eq_zero_of_le_two_mul`: if `φ.rOut ≤ 2 φ'.rIn`, then
  `ψⱼ ψ'ₖ = 0` for `j + 2 ≤ k`; for `φ' = φ`, only neighbouring cutoffs meet
  (`ContDiffBump.littlewoodPaley_mul_eq_zero_of_two_le_abs`). More generally,
  `φ.rOut ≤ 2 ^ n φ'.rIn` gives width `n + 1`
  (`ContDiffBump.littlewoodPaley_mul_eq_zero_of_le_two_pow_mul`).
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

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.2 (proof of Theorem 6.2.7).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV,
  Section 3.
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

/-- **Derivatives of a difference of rescalings.** If the `k`-th derivative of a `C^k` map `f` is
bounded by `M`, then that of `y ↦ f (a • y) - f (b • y)` is bounded by
`(‖a‖ ^ k + ‖b‖ ^ k) * M`. -/
theorem norm_iteratedFDeriv_comp_smul_sub_comp_smul_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {k : ℕ} {M : ℝ} (hf : ContDiff 𝕜 k f) (hM : ∀ x, ‖iteratedFDeriv 𝕜 k f x‖ ≤ M)
    (a b : 𝕜) (x : E) :
    ‖iteratedFDeriv 𝕜 k (fun y ↦ f (a • y) - f (b • y)) x‖ ≤ (‖a‖ ^ k + ‖b‖ ^ k) * M := by
  have hsmooth (c : 𝕜) : ContDiff 𝕜 k fun y ↦ f (c • y) := hf.comp (contDiff_const_smul c)
  have hterm (c : 𝕜) : ‖iteratedFDeriv 𝕜 k (fun y ↦ f (c • y)) x‖ ≤ ‖c‖ ^ k * M := by
    rw [iteratedFDeriv_comp_const_smul c hf, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  rw [fun_iteratedFDeriv_sub_apply (hsmooth a).contDiffAt (hsmooth b).contDiffAt, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hterm a) (hterm b))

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

/-- **Dyadic scaling of the Riesz-weighted cutoffs.** The cutoff weighted by `(2π‖ξ‖)^s` at scale
`2^j` is the one at scale `1`, rescaled to frequency `2^j` and multiplied by `(2^j)^s`:
`(2π‖ξ‖)^s ψⱼ ξ = (2^j)^s ((2π‖2^{-j} ξ‖)^s ψ₀ (2^{-j} ξ))`. -/
theorem rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero (s : ℝ) (j : ℤ) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ =
      ((2 : ℝ) ^ j) ^ s * ((2 * Real.pi * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖) ^ s *
        φ.littlewoodPaley 0 (((2 : ℝ) ^ j)⁻¹ • ξ)) := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  rw [← φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 h2.le),
    Real.mul_rpow (x := 2 * Real.pi) (y := ((2 : ℝ) ^ j)⁻¹ * ‖ξ‖) (by positivity) (by positivity),
    Real.mul_rpow (inv_nonneg.2 h2.le) (norm_nonneg ξ),
    Real.mul_rpow (x := 2 * Real.pi) (by positivity) (norm_nonneg ξ), Real.inv_rpow h2.le]
  field_simp

/-- **Products of Riesz-weighted cutoffs.** The weights multiply, including at the origin, where
the cutoffs vanish: `(2π‖ξ‖)^t ψᵢ ξ · (2π‖ξ‖)^s ψⱼ ξ = (2π‖ξ‖)^{s + t} ψᵢ ξ ψⱼ ξ`. -/
theorem rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley (s t : ℝ) (i j : ℤ) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ t * φ.littlewoodPaley i ξ *
        ((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ) =
      (2 * Real.pi * ‖ξ‖) ^ (s + t) * (φ.littlewoodPaley i ξ * φ.littlewoodPaley j ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [Real.rpow_add (by positivity)]
    ring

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

/-- **Pointwise finiteness of the cutoffs.** At every point `ξ`, only the cutoffs indexed by a
finite set of integers can be nonzero, and that set may be taken to be the set of `j` with
`ψⱼ ξ ≠ 0`. -/
theorem exists_finset_littlewoodPaley_eq_zero (ξ : E) :
    ∃ t : Finset ℤ, (∀ j ∉ t, φ.littlewoodPaley j ξ = 0) ∧ ∀ j ∈ t, φ.littlewoodPaley j ξ ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t : Finset ℤ, ∀ j ∉ t, φ.littlewoodPaley j ξ = 0 := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · exact ⟨∅, fun j _ ↦ φ.littlewoodPaley_apply_zero j⟩
    · exact (φ.exists_finset_eventually_littlewoodPaley_eq_zero hξ).imp fun _ h ↦ h.self_of_nhds
  refine ⟨t.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjt : j ∈ t
    · by_contra h
      exact hj (Finset.mem_filter.2 ⟨hjt, h⟩)
    · exact ht j hjt
  · exact (Finset.mem_filter.1 hj).2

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

/-- **Overlap of explicit width.** If `φ.rOut ≤ 2 ^ n φ'.rIn`, the cutoff `ψⱼ` built from `φ` and
the cutoff `ψ'ₖ` built from `φ'` have disjoint supports whenever `j + n + 1 ≤ k`. -/
theorem littlewoodPaley_mul_eq_zero_of_le_two_pow_mul (φ' : ContDiffBump (0 : E)) {n : ℕ}
    (hn : φ.rOut ≤ 2 ^ n * φ'.rIn) {j k : ℤ} (hjk : j + n + 1 ≤ k) (ξ : E) :
    φ.littlewoodPaley j ξ * φ'.littlewoodPaley k ξ = 0 :=
  mul_eq_zero_of_dyadic_support (ρ := norm) φ'.rIn_pos.le hn
    (fun _ ↦ φ.littlewoodPaley_eq_zero_of_le_norm) (fun _ ↦ φ'.littlewoodPaley_eq_zero_of_norm_le)
    hjk ξ

/-- **Overlap of width two.** If `φ.rOut ≤ 2 φ'.rIn`, the cutoff `ψⱼ` built from `φ` and the cutoff
`ψ'ₖ` built from `φ'` have disjoint supports whenever `j + 2 ≤ k`. For `φ' = φ` the hypothesis
holds for a bump function equal to `1` on the ball of radius `1` and supported in the ball of
radius `2`, and then only neighbouring cutoffs meet. -/
theorem littlewoodPaley_mul_eq_zero_of_le_two_mul (φ' : ContDiffBump (0 : E))
    (h : φ.rOut ≤ 2 * φ'.rIn) {j k : ℤ} (hjk : j + 2 ≤ k) (ξ : E) :
    φ.littlewoodPaley j ξ * φ'.littlewoodPaley k ξ = 0 :=
  φ.littlewoodPaley_mul_eq_zero_of_le_two_pow_mul φ' (n := 1) (by rwa [pow_one])
    (by push_cast; omega) ξ

/-- **Only neighbouring cutoffs meet.** If `φ.rOut ≤ 2 φ.rIn`, then `ψⱼ ψₖ = 0` whenever
`|j - k| ≥ 2`. -/
theorem littlewoodPaley_mul_eq_zero_of_two_le_abs (h : φ.rOut ≤ 2 * φ.rIn)
    {j k : ℤ} (hjk : 2 ≤ |j - k|) (ξ : E) :
    φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0 := by
  rcases le_abs'.1 hjk with hjk | hjk
  · exact φ.littlewoodPaley_mul_eq_zero_of_le_two_mul φ h (by omega) ξ
  · rw [mul_comm]
    exact φ.littlewoodPaley_mul_eq_zero_of_le_two_mul φ h (by omega) ξ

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
  obtain ⟨s, hs, -⟩ := φ.exists_finset_littlewoodPaley_eq_zero ξ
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

/-- **Cutoffs of a dilated bump function.** If `φ' = φ (c ·)`, then `ψⱼ (c ξ) = ψ'ⱼ ξ` for the
cutoffs `ψⱼ` of `φ` and `ψ'ⱼ` of `φ'`. -/
theorem littlewoodPaley_smul_eq_of_eq_smul {φ φ' : ContDiffBump (0 : E)} {c : ℝ}
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j (c • ξ) = φ'.littlewoodPaley j ξ := by
  simp only [littlewoodPaley_apply, hφ, smul_comm c]

/-- `Ψ` is invariant under the dilations by powers of `2`. -/
theorem sumSqLittlewoodPaley_two_zpow_inv_smul (l : ℤ) (ξ : E) :
    φ.sumSqLittlewoodPaley (((2 : ℝ) ^ l)⁻¹ • ξ) = φ.sumSqLittlewoodPaley ξ := by
  simp only [sumSqLittlewoodPaley, φ.littlewoodPaley_two_zpow_inv_smul]
  exact (Equiv.addRight l).tsum_eq fun j ↦ φ.littlewoodPaley j ξ ^ 2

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
  refine ⟨(1 + 2 ^ k) * M, by positivity, fun j ξ ↦ ?_⟩
  refine (norm_iteratedFDeriv_comp_smul_sub_comp_smul_le (φ.contDiff.of_le (mod_cast le_top)) hM
    ((2 : ℝ) ^ j)⁻¹ ((2 : ℝ) ^ (j - 1))⁻¹ ξ).trans_eq ?_
  rw [zpow_sub_one₀ two_ne_zero]
  simp only [norm_inv, norm_mul, norm_zpow, Real.norm_two, inv_pow, mul_pow]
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

end FiniteDimensional

end ContDiffBump
