/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier

/-!
# Reconstruction from the blocks of a smooth homogeneous dyadic partition

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) of a finite-dimensional real inner product space, and let
`ψⱼ(D) u = 𝓕⁻ (ψⱼ 𝓕 u)` be the frequency blocks of a tempered distribution `u`. The pieces sum to
`1` only away from the origin, so the series `∑_{j ∈ ℤ} ψⱼ(D) u` can recover `u` only modulo
distributions with spectrum at the origin, the polynomials, and it need not converge. This file
proves that it converges as soon as its low-frequency half converges absolutely in `Lᵖ`.

* The high-frequency half `∑_{j ≥ 1} ψⱼ(D) u` converges unconditionally in `𝓢'` for every tempered
  distribution `u`, because `ψ₁, ψ₂, …` belong to an inhomogeneous dyadic partition.
* If the blocks `ψⱼ(D) u`, `j ≤ 0`, are `Lᵖ` functions with summable norms, for some `1 ≤ p ≤ ∞`,
  then the whole series converges unconditionally in `𝓢'`. Its sum `v` differs from `u` by a
  distribution with spectrum at the origin and lies in the space `𝓢'_h` of distributions vanishing
  at low frequencies (`TemperedDistribution.vanishingAtLowFrequencies`) of every bump function.

These two properties determine `v`, so the sum does not depend on the partition. In particular
`u = ∑_{j ∈ ℤ} ψⱼ(D) u` when `u` itself lies in `𝓢'_h`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicPartition.summable_fourierMultiplierCLM_natCast_add_one`: the
  high-frequency blocks of a tempered distribution are summable.
* `TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_of_summable`:
  reconstruction modulo spectrum at the origin from summable low-frequency blocks.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_summable`: reconstruction
  of an element of `𝓢'_h`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.2
  and 2.3.
* J. Peetre, *New thoughts on Besov spaces*, Duke University Mathematics Series 1, 1976 (the
  homogeneous decomposition modulo polynomials).
-/

public section

open Distribution Filter FourierTransform MeasureTheory TemperedDistribution Topology
open scoped ENNReal SchwartzMap

namespace TauCeti.IsHomogeneousDyadicPartition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {ψ : ℤ → E → ℝ}

/-- **The high-frequency blocks are summable.** For every tempered distribution `u` the series
`∑_{j ≥ 1} ψⱼ(D) u` converges unconditionally in `𝓢'(E, F)`. -/
theorem summable_fourierMultiplierCLM_natCast_add_one (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) :
    Summable fun j : ℕ ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ (j + 1) ξ : ℂ)) u := by
  obtain ⟨Ψ, hΨ, hΨψ⟩ := hψ.exists_isDyadicPartition
  simpa only [hΨψ] using (summable_nat_add_iff 1).2 (hΨ.hasSum_fourierMultiplierCLM u).summable

/-- If no `f i` has spectrum in `s`, then neither has the sum `v` of the `f i`. -/
private theorem isVanishingOn_fourier_of_hasSum {ι : Type*} {f : ι → 𝓢'(E, F)} {v : 𝓢'(E, F)}
    {s : Set E} (hf : ∀ i, IsVanishingOn (𝓕 (f i) : 𝓢'(E, F)) s) (hv : HasSum f v) :
    IsVanishingOn (𝓕 v : 𝓢'(E, F)) s := by
  intro η hη
  have h := (hv.map (fourierCLM ℂ 𝓢'(E, F)) (fourierCLM ℂ 𝓢'(E, F)).continuous).map
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F η)
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F η).continuous
  refine h.unique (hasSum_zero.congr_fun fun i ↦ ?_)
  exact hf i η hη

/-- The sum of a series of blocks `∑ⱼ ψⱼ(D) u` differs from `u` by a distribution with spectrum at
the origin. -/
theorem isVanishingOn_fourier_sub_of_hasSum (hψ : IsHomogeneousDyadicPartition ψ)
    {u v : 𝓢'(E, F)} (hv : HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) v) :
    IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ := by
  -- The Littlewood–Paley blocks of `u` and `v` for a bump function `φ` agree.
  let φ : ContDiffBump (0 : E) := default
  have hblock (k : ℤ) : homogeneousLittlewoodPaleyBlock F φ k (u - v) = 0 := by
    rw [map_sub, sub_eq_zero, homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
    exact (hψ.hasSum_fourierMultiplierCLM_fourierMultiplierCLM
      φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily k u).unique
        (hv.map _ (fourierMultiplierCLM F _).continuous)
  simpa only [sub_zero] using
    isVanishingOn_fourier_sub_of_tendsto_sum_homogeneousLittlewoodPaleyBlock φ (u := u - v) (v := 0)
      (by simpa only [hblock, Finset.sum_const_zero] using tendsto_const_nhds)

variable [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Reconstruction modulo spectrum at the origin from summable low frequencies.** Let `ψ` be a
smooth homogeneous dyadic partition. If the blocks `ψ₋ₖ(D) u`, `k ∈ ℕ`, of nonpositive index are
`Lᵖ` functions `gₖ`, `1 ≤ p ≤ ∞`, with `∑ₖ ‖gₖ‖_p < ∞`, then the series `∑_{j ∈ ℤ} ψⱼ(D) u`
converges unconditionally in `𝓢'(E, F)`. Its sum `v` is such that the Fourier transform of `u - v`
vanishes on `E \ {0}`, and it lies in the space `𝓢'_h` of every bump function. By
`TemperedDistribution.eq_of_mem_vanishingAtLowFrequencies` these properties determine `v`. -/
theorem exists_hasSum_fourierMultiplierCLM_of_summable (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} {g : ℕ → Lp F p (volume : Measure E)}
    (hg : ∀ k : ℕ, fourierMultiplierCLM F (fun ξ ↦ (ψ (-k) ξ : ℂ)) u = g k)
    (hsum : Summable fun k ↦ ‖g k‖) :
    ∃ v : 𝓢'(E, F), HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) v ∧
      IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ ∧
        ∀ φ : ContDiffBump (0 : E), v ∈ vanishingAtLowFrequencies F φ := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  -- The block `ψⱼ(D) u` has no spectrum in the ball of radius `2^j a`.
  have hball (j : ℤ) : IsVanishingOn
      (𝓕 (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * a)) :=
    isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ Complex.ofReal_eq_zero.2 <| by
      by_contra h
      exact ((hab j ξ h).2.trans_lt (mem_ball_zero_iff.1 hξ)).false) u
  -- The low-frequency half converges to `w` in `Lᵖ`, the high-frequency half to `v` in `𝓢'`.
  obtain ⟨w, hw⟩ := hsum.of_norm
  obtain ⟨v, hv⟩ := hψ.summable_fourierMultiplierCLM_natCast_add_one u
  have hlow : HasSum (fun k : ℕ ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ (-k) ξ : ℂ)) u)
      (w : 𝓢'(E, F)) := by
    simpa only [Function.comp_def, Lp.toTemperedDistributionCLM_apply, hg] using
      hw.map (Lp.toTemperedDistributionCLM F volume p)
        (Lp.toTemperedDistributionCLM F volume p).continuous
  have hall : HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) (w + v) := by
    refine (Equiv.neg ℤ).hasSum_iff.1 (HasSum.of_nat_of_neg_add_one hlow ?_)
    simpa only [Function.comp_apply, Equiv.neg_apply, neg_neg] using hv
  refine ⟨_, hall, hψ.isVanishingOn_fourier_sub_of_hasSum hall, fun φ ↦ add_mem ?_ ?_⟩
  · -- Each `gₖ` lies in `Lᵖ ∩ 𝓢'_h`, which is closed in `Lᵖ`.
    refine (mem_vanishingAtLowFrequenciesLp φ).1 <|
      (isClosed_vanishingAtLowFrequenciesLp φ).mem_of_tendsto hw <| .of_forall fun t ↦
        sum_mem fun k _ ↦ (mem_vanishingAtLowFrequenciesLp φ).2 ?_
    rw [← hg k]
    exact mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ (by positivity) (hball (-k))
  · -- The high-frequency half has no spectrum in the ball of radius `a`.
    refine mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ ha
      (isVanishingOn_fourier_of_hasSum (fun j ↦ (hball _).mono ?_) hv)
    refine Metric.ball_subset_ball (le_mul_of_one_le_left ha.le ?_)
    exact one_le_zpow₀ one_le_two (by omega)

/-- **Reconstruction of a distribution vanishing at low frequencies.** Let `ψ` be a smooth
homogeneous dyadic partition and let `u` lie in the space `𝓢'_h` of some bump function. If the
blocks `ψ₋ₖ(D) u`, `k ∈ ℕ`, are `Lᵖ` functions with summable norms, `1 ≤ p ≤ ∞`, then
`u = ∑_{j ∈ ℤ} ψⱼ(D) u`, unconditionally in `𝓢'(E, F)`. -/
theorem hasSum_fourierMultiplierCLM_of_summable (hψ : IsHomogeneousDyadicPartition ψ)
    {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)} (hu : u ∈ vanishingAtLowFrequencies F φ)
    {g : ℕ → Lp F p (volume : Measure E)}
    (hg : ∀ k : ℕ, fourierMultiplierCLM F (fun ξ ↦ (ψ (-k) ξ : ℂ)) u = g k)
    (hsum : Summable fun k ↦ ‖g k‖) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u := by
  obtain ⟨v, hv, huv, hmem⟩ := hψ.exists_hasSum_fourierMultiplierCLM_of_summable hg hsum
  exact (eq_of_mem_vanishingAtLowFrequencies φ hu (hmem φ) huv).symm ▸ hv

end TauCeti.IsHomogeneousDyadicPartition
