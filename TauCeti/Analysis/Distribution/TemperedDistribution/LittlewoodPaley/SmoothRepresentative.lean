/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Distribution.TemperedDistribution.BandLimited

/-!
# Smooth representatives of the Littlewood–Paley blocks

Let `Δⱼ` be the Littlewood–Paley blocks built from a smooth bump function `φ`
(`TemperedDistribution.littlewoodPaleyBlock`). The Fourier transform of `Δⱼ u` is carried by a ball
of radius `2^j φ.rOut`, so by Bernstein's inequalities a bounded block has a smooth representative
whose derivatives of order `m` are `O(2^{jm})`. A tempered distribution whose blocks have `C^k`
representatives with summable bounds on the derivatives is itself a bounded `C^k` function.

## Main results

* `exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq`, in the namespace
  `TemperedDistribution`: a bounded block `Δⱼ u` has a smooth representative `G` with
  `‖D^m G‖ ≤ C_m 2^{jm} ‖Δⱼ u‖_∞` at every point.
* `TemperedDistribution.exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum`: a tempered
  distribution is the sum of `C^k` representatives of its blocks if their derivatives have summable
  bounds.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E))

/-- **Smooth representatives of the Littlewood–Paley blocks.** There are constants `C m`, depending
only on `E`, `m` and `φ`, with the following property. If the block `Δⱼ u` of a tempered
distribution with values in any complex Banach space `F` is an `L^∞` function `g`, then `g` agrees
almost everywhere with a smooth function `G` such that `‖D^m G‖_∞ ≤ C m 2^{jm} ‖g‖_∞` for every
order `m`. The Fourier transform of the block is carried by the ball of radius `2^j φ.rOut`, so
these are Bernstein's inequalities at that radius. -/
theorem exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq :
    ∃ C : ℕ → ℝ≥0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {j : ℕ} {u : 𝓢'(E, F)} {g : Lp F ∞ (volume : Measure E)},
      littlewoodPaleyBlock F φ j u = g → ∃ G : E → F, g =ᵐ[volume] G ∧ ContDiff ℝ ∞ G ∧
        ∀ m x, ‖iteratedFDeriv ℝ m G x‖ ≤ C m * ((2 : ℝ) ^ j) ^ m * ‖g‖ := by
  obtain ⟨C, hC, hB⟩ :=
    TauCeti.exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_isVanishingOn_fourier (E := E) ∞
  lift C to ℝ≥0 using hC
  refine ⟨fun m ↦ C ^ (m + 1) * φ.rOut.toNNReal ^ m, fun {F} _ _ _ {j u g} hg ↦ ?_⟩
  obtain ⟨G, hgG, hG, hGm⟩ := hB (mul_pos (pow_pos two_pos j) φ.rOut_pos) g
    (hg ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u)
  refine ⟨G, hgG, hG, fun m x ↦ (hGm m x).trans_eq ?_⟩
  rw [ENNReal.toReal_top, div_zero, add_zero, Real.rpow_natCast, mul_pow, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_pow, Real.coe_toNNReal _ φ.rOut_pos.le]
  ring

variable {φ} in
/-- **Summing smooth representatives of the blocks.** Let `u` be a tempered distribution whose
Littlewood–Paley blocks `Δⱼ u` are `L^∞` functions with `C^k` representatives `Gⱼ`, `k ≤ ∞`, and
suppose that for every finite `m ≤ k` the derivatives `D^m Gⱼ` are bounded by the terms of a
summable series. Then `u` is the tempered distribution of a bounded `C^k` function, whose
derivatives of finite order `m ≤ k` are the sums of those of the `Gⱼ`. -/
theorem exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum [CompleteSpace F] {k : ℕ∞}
    {u : 𝓢'(E, F)} {g : ℕ → Lp F ∞ (volume : Measure E)}
    (hu : ∀ j, littlewoodPaleyBlock F φ j u = g j) {G : ℕ → E → F}
    (hG : ∀ j, g j =ᵐ[volume] G j) (hGk : ∀ j, ContDiff ℝ k (G j))
    {v : ℕ → ℕ → ℝ} (hv : ∀ m : ℕ, m ≤ k → Summable (v m))
    (hGv : ∀ m : ℕ, m ≤ k → ∀ j x, ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j) :
    ∃ f : E →ᵇ F, (toLpTop volume ℂ f : 𝓢'(E, F)) = u ∧ ContDiff ℝ k f ∧
      ∀ m : ℕ, m ≤ k → iteratedFDeriv ℝ m f = fun x ↦ ∑' j, iteratedFDeriv ℝ m (G j) x := by
  have hGv' (m j : ℕ) (x : E) (hm : m ≤ k) : ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j := hGv m hm j x
  have hv0 : Summable (v 0) := hv 0 zero_le
  have h0 (j : ℕ) (x : E) : ‖G j x‖ ≤ v 0 j := by
    simpa only [norm_iteratedFDeriv_zero] using hGv 0 zero_le j x
  have hk : ContDiff ℝ k fun x ↦ ∑' j, G j x := contDiff_tsum hGk hv hGv'
  refine ⟨ofNormedAddCommGroup _ hk.continuous (∑' j, v 0 j) fun x ↦
    tsum_of_norm_bounded hv0.hasSum (h0 · x), ?_, hk, fun m hm ↦ iteratedFDeriv_tsum hGk hv hGv' hm⟩
  set f : E →ᵇ F := ofNormedAddCommGroup _ hk.continuous _ _
  -- The blocks are absolutely summable in `L^∞`, and their sum is the class of `f`.
  have hsum : Summable fun j ↦ ‖g j‖ := hv0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (h0 j 0)) <| by
      filter_upwards [hG j] with x hx
      exact hx ▸ h0 j x
  have hf : toLpTop volume ℂ f = ∑' j, g j := Lp.ext <| by
    filter_upwards [coeFn_toLpTop (𝕜 := ℂ) volume f,
      Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.2 hsum), ae_all_iff.2 hG] with x h₁ h₂ h₃
    rw [h₁, h₂, tsum_congr h₃, coe_ofNormedAddCommGroup]
  -- In `𝓢'` the blocks sum to `u`.
  have h := hsum.of_norm.hasSum.mapL (Lp.toTemperedDistributionCLM F volume ∞)
  simp only [Lp.toTemperedDistributionCLM_apply, ← hu] at h
  rw [hf]
  exact h.unique (hasSum_littlewoodPaleyBlock φ u)

end TemperedDistribution
