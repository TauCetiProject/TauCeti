/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley

/-!
# Checks for the Littlewood–Paley reconstruction with enlarged cutoffs

Let `χ` be the bump function on `ℝ` with `χ = 1` on `|ξ| ≤ 1` and `χ = 0` on `|ξ| ≥ 2`
(`TauCeti.ReconstructionMultiplierExample.bump`), and `ψ₀ = χ`,
`ψₖ(ξ) = χ(2^{-k} ξ) - χ(2^{1-k} ξ)` for `k ≥ 1` its inhomogeneous Littlewood–Paley partition,
with blocks `Δₖ` (`TemperedDistribution.littlewoodPaleyBlock`). An operator `T` is estimated on
Besov spaces through the analysis/synthesis identity

`Δⱼ (T u) = ∑ₖ (Δⱼ T Θₖ) (Δₖ u)`,

where `Θₖ` are the Fourier multipliers by *enlarged cutoffs* `θₖ`, smooth functions with
`θₖ ψₖ = ψₖ`, so that `Θₖ Δₖ = Δₖ`
(`TauCeti.ReconstructionMultiplierExample.enlargedBlock_littlewoodPaleyBlock`). The enlarged
cutoffs need not sum to `1`. This file computes the identity for `T = Id` on the plane wave
`u(x) = exp(6πi x)`, the tempered distribution `𝓕⁻ δ₃`, whose blocks are `Δₖ u = ψₖ(3) u`.

* **The pieces at `ξ = 3`.** Only `ψ₁` and `ψ₂` are nonzero at `3`: with `c = χ(3/2)`,
  `ψ₁(3) = c` and `ψ₂(3) = 1 - c`
  (`TauCeti.ReconstructionMultiplierExample.inhomogeneousLittlewoodPaley_three`), and
  `0 < c ≤ 1` (`TauCeti.ReconstructionMultiplierExample.bump_three_halves_pos`,
  `ContDiffBump.le_one`). For a cutoff with `χ(3/2) = 1/2`, both pieces are `1/2`. The values of
  `χ` strictly between radii `1` and `2` are not determined by Mathlib's construction of bump
  functions, so the statements below are given in terms of `c`.
* **Enlarged cutoffs.** The cutoffs `θ₀`, equal to `1` on `|ξ| ≤ 2` and `0` on `|ξ| ≥ 3`, and
  `θₖ`, `k ≥ 1`, equal to `1` on `2^{k-1} ≤ |ξ| ≤ 2^{k+1}` and `0` on `|ξ| ≤ 3 · 2^{k-3}` and on
  `|ξ| ≥ 2^{k+2}` (`TauCeti.ReconstructionMultiplierExample.enlargedCutoff`), satisfy
  `θₖ ψₖ = ψₖ` (`TauCeti.ReconstructionMultiplierExample.enlargedCutoff_mul`). At `3` only `θ₁`
  and `θ₂` are nonzero, both equal to `1`
  (`TauCeti.ReconstructionMultiplierExample.enlargedCutoff_three`), so the enlarged cutoffs sum to
  `2` there (`TauCeti.ReconstructionMultiplierExample.hasSum_enlargedCutoff_three`).
* **The reconstruction multiplier.** The `j = 1` reconstruction multiplier at `3` is
  `ψ₁(3) (θ₁(3) ψ₁(3) + θ₂(3) ψ₂(3)) = c (c + (1 - c)) = c`, which is `1/2` when `c = 1/2`, and
  `∑ₖ Δ₁ Θₖ Δₖ u = c u = Δ₁ u`
  (`hasSum_littlewoodPaleyBlock_enlargedBlock_littlewoodPaleyBlock` in the namespace
  `TauCeti.ReconstructionMultiplierExample`).
  Omitting `Δₖ u` gives instead `∑ₖ Δ₁ Θₖ u = 2 c u`, which is `u` when `c = 1/2`, and differs
  from `Δ₁ u`
  (`TauCeti.ReconstructionMultiplierExample.hasSum_littlewoodPaleyBlock_enlargedBlock`,
  `TauCeti.ReconstructionMultiplierExample.littlewoodPaleyBlock_ne_two_mul_smul`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §6.4,
  equations (1)–(2) (the decomposition of an operator through enlarged Littlewood–Paley
  cutoffs).
-/

public section

noncomputable section

open Metric TemperedDistribution
open scoped SchwartzMap FourierTransform ContDiff

namespace TauCeti.ReconstructionMultiplierExample

/-! ### The Littlewood–Paley pieces at `ξ = 3` -/

/-- The bump function on `ℝ` with `rIn = 1` and `rOut = 2`: it is `1` on `|ξ| ≤ 1` and `0` on
`|ξ| ≥ 2`. -/
def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

@[simp]
theorem rIn_bump : bump.rIn = 1 :=
  (rfl)

@[simp]
theorem rOut_bump : bump.rOut = 2 :=
  (rfl)

/-- The value `c = χ(3/2)` is positive. -/
theorem bump_three_halves_pos : 0 < bump (3 / 2) :=
  bump.pos_of_mem_ball (by rw [mem_ball, Real.dist_eq, rOut_bump]; norm_num [abs_of_pos])

/-- **The Littlewood–Paley pieces at `3`.** With `c = χ(3/2)`, `ψ₁(3) = c`, `ψ₂(3) = 1 - c`, and all
other pieces vanish at `3`. -/
theorem inhomogeneousLittlewoodPaley_three (k : ℕ) :
    bump.inhomogeneousLittlewoodPaley k 3 =
      if k = 1 then bump (3 / 2) else if k = 2 then 1 - bump (3 / 2) else 0 := by
  rcases k with _ | _ | _ | k
  · -- `ψ₀(3) = χ(3) = 0`.
    simpa using bump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := 0) (ξ := 3)
      (by norm_num [Real.norm_eq_abs])
  · -- `ψ₁(3) = χ(3/2) - χ(3)`.
    rw [bump.inhomogeneousLittlewoodPaley_succ_apply 0,
      bump.zero_of_le_dist (x := ((2 : ℝ) ^ 0)⁻¹ • 3) (by norm_num [Real.dist_eq])]
    norm_num
  · -- `ψ₂(3) = χ(3/4) - χ(3/2)`.
    rw [bump.inhomogeneousLittlewoodPaley_succ_apply 1,
      bump.one_of_mem_closedBall (x := ((2 : ℝ) ^ (1 + 1))⁻¹ • 3)
        (by rw [mem_closedBall, Real.dist_eq, rIn_bump]; norm_num [abs_of_pos])]
    norm_num
  · -- `ψₖ(3) = 0` for `k ≥ 3`, since `|3| ≤ 2^{k-1}`.
    rw [bump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (j := k + 2) (ξ := 3)
      (by
        rw [rIn_bump, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega))]
    simp

/-! ### Enlarged cutoffs -/

/-- The low-frequency enlarged cutoff, equal to `1` on `|ξ| ≤ 2` and `0` on `|ξ| ≥ 3`. -/
def lowBump : ContDiffBump (0 : ℝ) :=
  ⟨2, 3, two_pos, by norm_num⟩

/-- The outer bump of the enlarged cutoff of index `k + 1`, equal to `1` on `|ξ| ≤ 2^{k+2}` and `0`
on `|ξ| ≥ 2^{k+3}`. -/
def outerBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨2 ^ (k + 2), 2 ^ (k + 3), by positivity, pow_lt_pow_right₀ one_lt_two (by omega)⟩

/-- The inner bump of the enlarged cutoff of index `k + 1`, equal to `1` on `|ξ| ≤ 3 · 2^k / 4`
and `0` on `|ξ| ≥ 2^k`. -/
def innerBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨3 * 2 ^ k / 4, 2 ^ k, by positivity, by linarith [show (0 : ℝ) < 2 ^ k by positivity]⟩

/-- The **enlarged cutoffs** `θₖ`: `θ₀` is `1` on `|ξ| ≤ 2` and `0` on `|ξ| ≥ 3`, and for `k ≥ 1`,
`θₖ` is `1` on `2^{k-1} ≤ |ξ| ≤ 2^{k+1}` and `0` on `|ξ| ≤ 3 · 2^{k-3}` and on `|ξ| ≥ 2^{k+2}`. -/
def enlargedCutoff : ℕ → ℝ → ℝ
  | 0 => lowBump
  | k + 1 => fun ξ ↦ outerBump k ξ - innerBump k ξ

theorem enlargedCutoff_zero : enlargedCutoff 0 = lowBump :=
  (rfl)

theorem enlargedCutoff_succ (k : ℕ) (ξ : ℝ) :
    enlargedCutoff (k + 1) ξ = outerBump k ξ - innerBump k ξ :=
  (rfl)

/-- The enlarged cutoffs are smooth. -/
theorem contDiff_enlargedCutoff (k : ℕ) : ContDiff ℝ ∞ (enlargedCutoff k) := by
  rcases k with _ | k
  · exact lowBump.contDiff
  · exact (outerBump k).contDiff.sub (innerBump k).contDiff

/-- The enlarged cutoffs have compact support. -/
theorem hasCompactSupport_enlargedCutoff (k : ℕ) : HasCompactSupport (enlargedCutoff k) := by
  rcases k with _ | k
  · exact lowBump.hasCompactSupport
  · exact (outerBump k).hasCompactSupport.sub (innerBump k).hasCompactSupport

/-- The enlarged cutoffs, viewed as complex-valued symbols, have temperate growth, so they are
Fourier multipliers on tempered distributions. -/
theorem hasTemperateGrowth_ofReal_enlargedCutoff (k : ℕ) :
    (fun ξ ↦ (enlargedCutoff k ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((hasCompactSupport_enlargedCutoff k).hasTemperateGrowth (contDiff_enlargedCutoff k))

/-- **The enlarged cutoffs enlarge the pieces**: `θₖ ψₖ = ψₖ`, since `θₖ = 1` on the support of
`ψₖ`. -/
theorem enlargedCutoff_mul (k : ℕ) (ξ : ℝ) :
    enlargedCutoff k ξ * bump.inhomogeneousLittlewoodPaley k ξ =
      bump.inhomogeneousLittlewoodPaley k ξ := by
  rcases k with _ | k
  · -- `ψ₀ = χ` vanishes on `|ξ| ≥ 2`, and `θ₀ = 1` on `|ξ| ≤ 2`.
    rcases le_total 2 ‖ξ‖ with h | h
    · rw [bump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := 0) (by simpa using h),
        mul_zero]
    · rw [enlargedCutoff_zero,
        lowBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), one_mul]
  · -- `ψₖ₊₁` vanishes on `|ξ| ≤ 2^k` and on `|ξ| ≥ 2^{k+2}`, and `θₖ₊₁ = 1` in between.
    rcases le_total ‖ξ‖ (2 ^ k) with h | h
    · rw [bump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by simpa using h), mul_zero]
    rcases le_total (2 ^ (k + 2)) ‖ξ‖ with h' | h'
    · rw [bump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
        (by rw [rOut_bump, ← pow_succ]; exact h'), mul_zero]
    rw [enlargedCutoff_succ, (outerBump k).one_of_mem_closedBall (mem_closedBall_zero_iff.2 h'),
      (innerBump k).zero_of_le_dist (by rwa [dist_zero_right]), sub_zero, one_mul]

/-- **The enlarged cutoffs at `3`.** Only `θ₁` and `θ₂` are nonzero at `3`, and both are `1`. -/
theorem enlargedCutoff_three (k : ℕ) : enlargedCutoff k 3 = if k = 1 ∨ k = 2 then 1 else 0 := by
  have h3 : ‖(3 : ℝ)‖ = 3 := by norm_num [Real.norm_eq_abs]
  rcases k with _ | k
  · exact lowBump.zero_of_le_dist (by rw [dist_zero_right, h3]; rfl)
  · have hout : outerBump k 3 = 1 := (outerBump k).one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, h3]
      calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega)
    rw [enlargedCutoff_succ, hout]
    rcases k with _ | _ | k
    · rw [(innerBump 0).zero_of_le_dist (by rw [dist_zero_right, h3]; norm_num [innerBump])]
      norm_num
    · rw [(innerBump 1).zero_of_le_dist (by rw [dist_zero_right, h3]; norm_num [innerBump])]
      norm_num
    · have h : (3 : ℝ) ≤ 3 * 2 ^ (k + 2) / 4 := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        rw [pow_add]
        linarith
      rw [(innerBump (k + 2)).one_of_mem_closedBall <| by
        rw [mem_closedBall_zero_iff, h3]
        simpa [innerBump] using h]
      simp

/-- **The enlarged cutoffs do not sum to `1`**: at `3` their sum is `2`. -/
theorem hasSum_enlargedCutoff_three : HasSum (fun k ↦ enlargedCutoff k 3) 2 := by
  rw [show (2 : ℝ) = ∑ k ∈ ({1, 2} : Finset ℕ), enlargedCutoff k 3 by
    rw [Finset.sum_pair (by norm_num), enlargedCutoff_three, enlargedCutoff_three]
    norm_num]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [enlargedCutoff_three, ite_eq_right_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact fun h ↦ absurd h hk

/-! ### The reconstruction on the plane wave `exp(6πi x)` -/

/-- The enlarged block `Θₖ`, the Fourier multiplier by the enlarged cutoff `θₖ`. -/
def enlargedBlock (k : ℕ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  fourierMultiplierCLM ℂ fun ξ ↦ (enlargedCutoff k ξ : ℂ)

/-- **The enlarged block fixes the block**: `Θₖ Δₖ = Δₖ`, since `θₖ ψₖ = ψₖ`. -/
theorem enlargedBlock_littlewoodPaleyBlock (k : ℕ) (v : 𝓢'(ℝ, ℂ)) :
    enlargedBlock k (littlewoodPaleyBlock ℂ bump k v) = littlewoodPaleyBlock ℂ bump k v := by
  rw [enlargedBlock, littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (bump.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)
    (hasTemperateGrowth_ofReal_enlargedCutoff k)]
  congr 2
  funext ξ
  rw [Pi.mul_apply, ← Complex.ofReal_mul, mul_comm, enlargedCutoff_mul]

/-- The enlarged block multiplies the plane wave `𝓕⁻ δ₃` by `θₖ(3)`. -/
theorem enlargedBlock_fourierInv_delta (k : ℕ) :
    enlargedBlock k (𝓕⁻ (delta (3 : ℝ))) = (enlargedCutoff k 3 : ℂ) • 𝓕⁻ (delta (3 : ℝ)) :=
  fourierMultiplierCLM_fourierInv_delta (hasTemperateGrowth_ofReal_enlargedCutoff k) 3

/-- The block `Δ₁` of the plane wave `𝓕⁻ δ₃` is `c 𝓕⁻ δ₃`, with `c = χ(3/2)`. -/
theorem littlewoodPaleyBlock_one_fourierInv_delta :
    littlewoodPaleyBlock ℂ bump 1 (𝓕⁻ (delta (3 : ℝ))) =
      (bump (3 / 2) : ℂ) • 𝓕⁻ (delta (3 : ℝ)) := by
  rw [littlewoodPaleyBlock_fourierInv_delta, inhomogeneousLittlewoodPaley_three]
  simp

/-- **The reconstruction recovers `Δ₁ u`.** For the plane wave `u = 𝓕⁻ δ₃`, the series
`∑ₖ Δ₁ Θₖ Δₖ u` of the analysis/synthesis identity with `T = Id` has sum `Δ₁ u = c u`: its terms
are `ψ₁(3) θₖ(3) ψₖ(3) u`, and only `k = 1, 2` contribute `c (c + (1 - c)) u = c u`. -/
theorem hasSum_littlewoodPaleyBlock_enlargedBlock_littlewoodPaleyBlock :
    HasSum (fun k ↦ littlewoodPaleyBlock ℂ bump 1
        (enlargedBlock k (littlewoodPaleyBlock ℂ bump k (𝓕⁻ (delta (3 : ℝ))))))
      (littlewoodPaleyBlock ℂ bump 1 (𝓕⁻ (delta (3 : ℝ)))) := by
  simp_rw [enlargedBlock_littlewoodPaleyBlock, littlewoodPaleyBlock_fourierInv_delta, map_smul,
    littlewoodPaleyBlock_fourierInv_delta, smul_smul]
  rw [show ((bump.inhomogeneousLittlewoodPaley 1 3 : ℝ) : ℂ) • (𝓕⁻ (delta (3 : ℝ)) : 𝓢'(ℝ, ℂ)) =
      ∑ k ∈ ({1, 2} : Finset ℕ), ((bump.inhomogeneousLittlewoodPaley k 3 : ℂ) *
        (bump.inhomogeneousLittlewoodPaley 1 3 : ℂ)) • 𝓕⁻ (delta (3 : ℝ)) by
    rw [← Finset.sum_smul, Finset.sum_pair (by norm_num)]
    congr 1
    simp only [inhomogeneousLittlewoodPaley_three]
    norm_num
    ring]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    simp [inhomogeneousLittlewoodPaley_three, h1, h2]

/-- **Omitting `Δₖ u`.** For the plane wave `u = 𝓕⁻ δ₃`, the series `∑ₖ Δ₁ Θₖ u` has sum `2 c u`:
the enlarged cutoffs sum to `2` at `3`. -/
theorem hasSum_littlewoodPaleyBlock_enlargedBlock :
    HasSum (fun k ↦ littlewoodPaleyBlock ℂ bump 1 (enlargedBlock k (𝓕⁻ (delta (3 : ℝ)))))
      (((2 * bump (3 / 2) : ℝ) : ℂ) • 𝓕⁻ (delta (3 : ℝ))) := by
  simp_rw [enlargedBlock_fourierInv_delta, map_smul, littlewoodPaleyBlock_one_fourierInv_delta,
    smul_smul]
  rw [show ((2 * bump (3 / 2) : ℝ) : ℂ) • (𝓕⁻ (delta (3 : ℝ)) : 𝓢'(ℝ, ℂ)) =
      ∑ k ∈ ({1, 2} : Finset ℕ), ((enlargedCutoff k 3 : ℂ) * (bump (3 / 2) : ℂ)) •
        𝓕⁻ (delta (3 : ℝ)) by
    rw [← Finset.sum_smul, Finset.sum_pair (by norm_num)]
    congr 1
    simp only [enlargedCutoff_three]
    norm_num
    ring]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp [enlargedCutoff_three, hk]

/-- **Omitting `Δₖ u` gives the wrong block.** The sum `2 c u` of `∑ₖ Δ₁ Θₖ u` differs from
`Δ₁ u = c u`, since `c > 0` and `u ≠ 0`. -/
theorem littlewoodPaleyBlock_ne_two_mul_smul :
    littlewoodPaleyBlock ℂ bump 1 (𝓕⁻ (delta (3 : ℝ))) ≠
      ((2 * bump (3 / 2) : ℝ) : ℂ) • 𝓕⁻ (delta (3 : ℝ)) := by
  rw [littlewoodPaleyBlock_one_fourierInv_delta]
  intro h
  have hc : (bump (3 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 bump_three_halves_pos.ne'
  -- `c u = 2 c u` forces `c u = 0`, hence `u = 0`.
  have h0 : (bump (3 / 2) : ℂ) • (𝓕⁻ (delta (3 : ℝ)) : 𝓢'(ℝ, ℂ)) = 0 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul] at h
    exact left_eq_add.1 (h.trans (add_smul _ _ _))
  have hu : (𝓕⁻ (delta (3 : ℝ)) : 𝓢'(ℝ, ℂ)) = 0 := by
    rw [← inv_smul_smul₀ hc (𝓕⁻ (delta (3 : ℝ)) : 𝓢'(ℝ, ℂ)), h0]
    simp
  -- Then `δ₃ = 𝓕 u = 0`, which fails on a test function equal to `1` at `3`.
  have hδ : (delta (3 : ℝ) : 𝓢'(ℝ, ℂ)) = 0 := by
    simpa using congrArg (𝓕 ·) hu
  let f : 𝓢(ℝ, ℂ) := ((outerBump 0).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (outerBump 0).contDiff)
  have hf : f 3 = 0 := by simpa using congrArg (· f) hδ
  have h1 : outerBump 0 3 = 1 := (outerBump 0).one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff]
    norm_num [outerBump, Real.norm_eq_abs]
  rw [show f 3 = (outerBump 0 3 : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ 3, h1] at hf
  exact one_ne_zero hf

end TauCeti.ReconstructionMultiplierExample
