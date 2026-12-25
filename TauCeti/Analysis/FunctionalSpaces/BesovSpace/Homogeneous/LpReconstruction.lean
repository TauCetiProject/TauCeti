/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass

/-!
# Homogeneous Littlewood–Paley reconstruction in `Lᵖ`

Let `Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks of a bump function `φ` on a
finite-dimensional real inner product space `E ≠ 0`, and let `1 < p < ∞`. This file proves that the
partial sums `∑_{-M < j ≤ M} Pⱼ f` of the blocks of a function `f ∈ Lᵖ` converge to `f` in `Lᵖ`
(`TemperedDistribution.tendsto_sum_Ioc_of_homogeneousLittlewoodPaleyBlock_eq`). Convergence in the
tempered distributions holds also for `p = 1`
(`TemperedDistribution.tendsto_sum_homogeneousLittlewoodPaleyBlock_of_ne_top`), but the partial sums
have integral `0`, so for `p = 1` they do not converge in norm unless `∫ f = 0`.

The partial sums are the differences `L_M f - L_{-M} f` of the low-pass truncations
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
