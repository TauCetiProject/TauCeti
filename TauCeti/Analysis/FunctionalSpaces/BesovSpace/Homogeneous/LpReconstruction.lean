/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Realization
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass

/-!
# Homogeneous Littlewood–Paley reconstruction of `Lᵖ` functions

Let `E ≠ 0` be a finite-dimensional real inner product space. This file recovers a function
`f ∈ Lᵖ` on `E` from its homogeneous frequency blocks, in two senses.

* For `1 ≤ p < ∞` and every smooth homogeneous dyadic partition `ψ`, `f = ∑_{j ∈ ℤ} ψⱼ(D) f`
  unconditionally in the tempered distributions
  (`TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_ne_top`).
* For `1 < p < ∞` and the homogeneous Littlewood–Paley blocks `Pⱼ` of a bump function `φ`, the
  partial sums `∑_{-M < j ≤ M} Pⱼ f` converge to `f` in `Lᵖ`
  (`TemperedDistribution.tendsto_sum_Ioc_of_homogeneousLittlewoodPaleyBlock_eq`). The partial sums
  have integral `0`, so for `p = 1` they do not converge in norm unless `∫ f = 0`.

The first statement is the reconstruction theorem for homogeneous Besov spaces below the critical
regularity, because `Lᵖ ⊆ \dot B^0_{p,∞}` and every `Lᵖ` function vanishes at low frequencies.

For the second, the partial sums are the differences `L_M f - L_{-M} f` of the low-pass truncations
`L_a f = 𝓕⁻ (φ (2^{-a} ·) • 𝓕 f)`. Here `L_M f → f` in `Lᵖ` for `p < ∞`
(`TauCeti.BesovSpace.tendsto_lowPass_of_toDistr_eq`), and `L_{-M} f → 0` in `Lᵖ` for `p > 1`
(`TemperedDistribution.tendsto_atBot_zero_of_fourierMultiplierCLM_two_zpow_eq`).
-/

public section

open Distribution Filter FourierTransform MeasureTheory Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Homogeneous Littlewood–Paley reconstruction in `Lᵖ`.** On a nontrivial space, for
`1 < p < ∞` and `f ∈ Lᵖ` with homogeneous blocks `Pⱼ f = g j`, the partial sums
`∑_{-M < j ≤ M} Pⱼ f` converge to `f` in `Lᵖ`. -/
theorem tendsto_sum_Ioc_of_homogeneousLittlewoodPaleyBlock_eq [Nontrivial E] (hp₁ : 1 < p)
    (hp : p ≠ ∞) {f : Lp F p (volume : Measure E)} {g : ℤ → Lp F p (volume : Measure E)}
    (hg : ∀ j, homogeneousLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g j) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Ioc (-(M : ℤ)) M, g j) atTop (𝓝 f) := by
  choose L hL _ using fun a : ℤ ↦
    exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ
      (zpow_pos two_pos a : (0 : ℝ) < 2 ^ a).ne' f
  -- The high-frequency truncations are the inhomogeneous cut-offs `S_{M+1} f`.
  have hhigh : Tendsto (fun M : ℕ ↦ L M) atTop (𝓝 f) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 (TauCeti.BesovSpace.tendsto_lowPass_of_toDistr_eq hp
      (TauCeti.BesovSpace.toDistr_ofLpCLM (φ := φ) f))).congr fun M ↦ ?_
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [TauCeti.BesovSpace.coe_lowPass_succ, TauCeti.BesovSpace.toDistr_ofLpCLM, ← hL]
    simp only [zpow_natCast]
  have hlow : Tendsto (fun M : ℕ ↦ L (-M)) atTop (𝓝 0) :=
    (tendsto_atBot_zero_of_fourierMultiplierCLM_two_zpow_eq φ hp₁ hp f hL).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h := hhigh.sub hlow
  rw [sub_zero] at h
  refine h.congr fun M ↦ Lp.toTemperedDistribution_injective ?_
  dsimp only
  rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sum, ← hL, ← hL,
    ← _root_.sub_apply, ← sum_homogeneousLittlewoodPaleyBlock_Ioc φ (by omega : -(M : ℤ) ≤ M),
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hg j

end TemperedDistribution

open TemperedDistribution in
/-- **Every `Lᵖ` function, `1 ≤ p < ∞`, is the sum of its blocks.** Let `ψ` be a smooth homogeneous
dyadic partition of a nontrivial space and `1 ≤ p < ∞`. Then `f = ∑_{j ∈ ℤ} ψⱼ(D) f`,
unconditionally in the tempered distributions, for every `f ∈ Lᵖ`. At `p = ∞` this fails for a
nonzero constant function, all of whose blocks vanish. -/
theorem TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_ne_top [Nontrivial E]
    {ψ : ℤ → E → ℝ} (hψ : IsHomogeneousDyadicPartition ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F))) f := by
  let φ : ContDiffBump (0 : E) := default
  -- `f` lies in `\dot B^0_{p,∞}`, and `0 < n / p`.
  obtain ⟨_, hC⟩ := HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le F φ
  obtain ⟨v, hv, -⟩ := hC.2 f
  have hf : (f : 𝓢'(E, F)).MemHomogeneousBesov φ 0 p ∞ :=
    hv ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr v
  refine hf.hasSum_fourierMultiplierCLM (.inl ?_) (φ' := φ) ?_ hψ
  · have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    exact mul_pos hn (inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp))
  · rw [← mem_vanishingAtLowFrequenciesLp, vanishingAtLowFrequenciesLp_eq_top φ hp]
    exact Submodule.mem_top
