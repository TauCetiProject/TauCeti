/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Distribution.TemperedDistribution.ResonantProduct
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bony's resonant remainder at total regularity zero

The resonant remainder `R_N(u, v) = ∑_{|j - k| ≤ N} Δⱼ u · Δₖ v` is bounded on Besov spaces when the
regularities of the two factors have a positive sum (`TauCeti.BesovSpace.resonantCLM`). When the
sum is zero, the general estimate fails. It survives in `L²` when the factor of negative regularity
is a derivative of a *bounded* function: for `u ∈ B^s_{2,2}` and `v = J^s g` with `g ∈ L^∞`, the
truncated sums of `R_N(u, v)` are bounded in `L²` by a multiple of `‖u‖ ‖g‖_∞`
(`TauCeti.BesovSpace.exists_norm_sum_block_smul_sum_block_le`), uniformly in the truncation. Here
`v` lies in `B^{-s}_{∞,∞}`, but the bound by its norm in that space would be false.

The sum is reorganized by the index `k` of the bounded factor. Its terms are then products of
`Δₖ v` with window sums of the blocks of `u`, and
`TemperedDistribution.exists_norm_sum_smul_littlewoodPaleyBlock_le` applies.
-/

public section

open MeasureTheory Metric Distribution FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace TauCeti.BesovSpace

/-- Sums of the blocks of `u ∈ B^s_{2,2}` over windows around `k` of width bounded by `L`, weighted
by `2^{ks}`, are square-summable. -/
private theorem sqrt_sum_sq_norm_sum_block_le {φ : ContDiffBump (0 : E)} {s : ℝ}
    (u : BesovSpace ℂ φ s 2 2) {L : ℕ} {t : ℕ → Finset ℕ}
    (ht : ∀ k, t k ⊆ Finset.Ico (k - L) (k + L)) (M : ℕ) :
    √(∑ k ∈ Finset.range M, ((2 ^ k) ^ s * ‖∑ j ∈ t k, u.block j‖) ^ 2) ≤
      2 ^ (|s| * L) * (2 * L) * ‖u‖ := by
  obtain ⟨W, hW, hWn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le (lp.toNorm u.weightedBlocks) L
  rw [lp.norm_toNorm, u.norm_weightedBlocks] at hWn
  have hk (k : ℕ) : (2 ^ k) ^ s * ‖∑ j ∈ t k, u.block j‖ ≤ 2 ^ (|s| * L) * ‖W k‖ := by
    have h := TauCeti.two_rpow_mul_norm_sum_Ico_le s (C := 1)
      (g := fun j ↦ if j ∈ t k then u.block j else 0) (x := u.block)
      (fun j ↦ by split_ifs <;> simp) k L
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (ht k), max_eq_left zero_le_one, one_mul] at h
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ)]
    refine h.trans (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (Real.le_norm_self _))
      (by positivity))
    simp only [hW, lp.toNorm_coe, u.norm_weightedBlocks_apply]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ k ∈ Finset.range M, ((2 ^ k) ^ s * ‖∑ j ∈ t k, u.block j‖) ^ 2
      ≤ ∑ k ∈ Finset.range M, (2 ^ (|s| * L)) ^ 2 * ‖W k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hk k) 2
    _ ≤ (2 ^ (|s| * L)) ^ 2 * ‖W‖ ^ 2 := by
        rw [← Finset.mul_sum]
        gcongr
        simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by simp) W (Finset.range M)
    _ ≤ (2 ^ (|s| * L)) ^ 2 * (2 * L * ‖u‖) ^ 2 := by gcongr
    _ = (2 ^ (|s| * L) * (2 * L) * ‖u‖) ^ 2 := by ring

/-- **The resonant remainder at total regularity zero.** For every real `s` and every gap `N` there
is `C ≥ 0` with the following property. Let `u ∈ B^s_{2,2}`, let `g ∈ L^∞`, and let `v` be the
element `J^s g` of any space `B^{s'}_{∞,q}`. Then the truncated resonant sums of `u` and `v`
satisfy

`‖∑_{j < M} Δⱼ u · ∑_{k < M, |j - k| ≤ N} Δₖ v‖₂ ≤ C ‖u‖ ‖g‖_∞` for every `M`. -/
theorem exists_norm_sum_block_smul_sum_block_le (φ : ContDiffBump (0 : E)) (N : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BesovSpace ℂ φ s 2 2) {s' : ℝ} {q : ℝ≥0∞}
      (v : BesovSpace H φ s' ∞ q) (g : Lp H ∞ (volume : Measure E)),
      v.toDistr = besselPotential E H s (g : 𝓢'(E, H)) → ∀ M : ℕ,
      ‖∑ j ∈ Finset.range M, (u.block j •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), v.block k :
          Lp H 2 (volume : Measure E))‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_sum_smul_littlewoodPaleyBlock_le (H := H) φ s
    ((2 ^ N + 1) * φ.rOut)
  refine ⟨C * (2 ^ (|s| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ))), by positivity,
    fun u {s' q} v g hv M ↦ ?_⟩
  set t : ℕ → Finset ℕ := fun k ↦
    (Finset.range M).filter fun j ↦ k ≤ j + N ∧ j ≤ k + N
  set a : ℕ → Lp ℂ 2 (volume : Measure E) := fun k ↦ ∑ j ∈ t k, u.block j
  -- Reorganize the sum by the index of the bounded factor.
  have hswap : ∑ j ∈ Finset.range M, (u.block j •
      ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), v.block k :
        Lp H 2 (volume : Measure E)) =
      ∑ k ∈ Finset.range M, (a k • v.block k : Lp H 2 (volume : Measure E)) := by
    simp only [a, t, Lp.smul_sum, Lp.sum_smul, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hrOut := φ.rOut_pos
  have hspec (k : ℕ) : IsVanishingOn (𝓕 ((a k • v.block k : Lp H 2 (volume : Measure E)) :
      𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ k * ((2 ^ N + 1) * φ.rOut)))ᶜ := by
    have ha : IsVanishingOn (𝓕 (a k : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (closedBall 0 (2 ^ (k + N) * φ.rOut))ᶜ := by
      simpa only [a, Lp.toTemperedDistribution_sum, coe_block] using
        isVanishingOn_fourier_sum_littlewoodPaleyBlock φ
          (fun j hj ↦ (Finset.mem_filter.1 hj).2.2) u.toDistr
    have h := Lp.isVanishingOn_fourier_smul_closedBall (r := 2) (by positivity) (by positivity) ha
      ((coe_block v k).symm ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ k v.toDistr)
    rw [add_zero] at h
    convert h using 3
    ring
  rw [hswap]
  refine (hCb g v.block (fun k ↦ by rw [coe_block, hv]) a M fun k _ ↦ hspec k).trans ?_
  calc C * ‖g‖ * √(∑ k ∈ Finset.range M, ((2 ^ k) ^ s * ‖a k‖) ^ 2)
      ≤ C * ‖g‖ * (2 ^ (|s| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ)) * ‖u‖) := by
        gcongr
        refine sqrt_sum_sq_norm_sum_block_le u (fun k j hj ↦ ?_) M
        have := (Finset.mem_filter.1 hj).2
        rw [Finset.mem_Ico]
        omega
    _ = C * (2 ^ (|s| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ))) * ‖u‖ * ‖g‖ := by ring

end TauCeti.BesovSpace
