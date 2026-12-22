/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.SpecificLimits.ZPow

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
(`TauCeti.BesovSpace.tendsto_lowPass_of_toDistr_eq`). The truncations `L_{-M}` are bounded on `Lᵖ`
uniformly in `M`, and for a Schwartz function `g` Bernstein's inequality gives
`‖L_a g‖_p ≤ C 2^{a n (1 - 1/p)} ‖g‖₁`, which tends to `0` as `a → -∞` because `p > 1`.
-/

public section

open Distribution Filter FourierTransform MeasureTheory Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Low-pass truncations tend to `0` in `Lᵖ` at low frequencies**, for `1 < p < ∞`: if `L a` is
the `Lᵖ` function `𝓕⁻ (φ (2^{-a} ·) • 𝓕 f)`, then `L a → 0` in `Lᵖ` as `a → -∞`. -/
theorem tendsto_lp_zero_of_fourierMultiplierCLM_two_zpow_eq [Nontrivial E] (hp₁ : 1 < p)
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) {L : ℤ → Lp F p (volume : Measure E)}
    (hL : ∀ a : ℤ, fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ))
      (f : 𝓢'(E, F)) = L a) :
    Tendsto L atBot (𝓝 0) := by
  set K := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  have hK : 0 ≤ K := integral_nonneg fun _ ↦ norm_nonneg _
  have htwo (a : ℤ) : (0 : ℝ) < 2 ^ a := zpow_pos two_pos a
  obtain ⟨B, hB, hBern⟩ := TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier
    (E := E) (F := F) (p := 1) (q := p) hp₁.le
  set e : ℝ := (Module.finrank ℝ E : ℝ) * ((1 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹)
  have he : 0 < e := by
    have h1 : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp₁
    have : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    have : p.toReal⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    exact mul_pos ‹_› (by simpa using this)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Approximate `f` by a Schwartz function `g`.
  obtain ⟨g, hg⟩ := (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (μ := volume)
    hp).exists_dist_lt f (ε := ε / (2 * (K + 1))) (by positivity)
  rw [SchwartzMap.toLpCLM_apply, dist_eq_norm] at hg
  -- The truncations of `g` are small by Bernstein's inequality from `L¹` to `Lᵖ`.
  have hlim : Tendsto (fun a : ℤ ↦ B * ((2 : ℝ) ^ a * φ.rOut) ^ e * (K * ‖g.toLp 1 volume‖)) atBot
      (𝓝 0) := by
    have := ((((TauCeti.tendsto_zpow_atBot_nhds_zero_of_one_lt (𝕜 := ℝ) one_lt_two).mul_const
      φ.rOut).rpow_const (Or.inr he.le)).const_mul B).mul_const (K * ‖g.toLp 1 volume‖)
    rwa [zero_mul, Real.zero_rpow he.ne', mul_zero, zero_mul] at this
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with a ha
  obtain ⟨g₁, hg₁, hg₁n⟩ := exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ (htwo a).ne'
    (g.toLp 1 volume)
  obtain ⟨g₂, hg₂, hg₂n⟩ := hBern (mul_pos (htwo a) φ.rOut_pos) g₁ <| by
    rw [← hg₁]
    exact isVanishingOn_fourier_fourierMultiplierCLM (φ.ofReal_apply_inv_smul_eq_zero (htwo a)) _
  obtain ⟨d, hd, hdn⟩ := exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ (htwo a).ne'
    (f - g.toLp p volume)
  have hsplit : L a = d + g₂ := Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [Lp.toTemperedDistribution_add, ← hL, ← hd, ← hg₂, ← hg₁, ← map_add,
      Lp.toTemperedDistribution_sub]
    simp
  have hd' : ‖d‖ < ε / 2 := by
    calc ‖d‖ ≤ K * ‖f - g.toLp p volume‖ := hdn
      _ ≤ K * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hg.le hK
      _ < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith
  have hg' : ‖g₂‖ < ε / 2 := by
    refine (hg₂n.trans (mul_le_mul_of_nonneg_left hg₁n ?_)).trans_lt ha
    exact mul_nonneg hB (Real.rpow_nonneg (mul_pos (htwo a) φ.rOut_pos).le _)
  rw [dist_zero_right, hsplit]
  linarith [norm_add_le d g₂]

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
    (tendsto_lp_zero_of_fourierMultiplierCLM_two_zpow_eq φ hp₁ hp f hL).comp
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
