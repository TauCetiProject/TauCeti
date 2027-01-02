/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.ModuloPolynomials
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# Tempered distributions vanishing at low frequencies

Let `φ : E → ℝ` be a smooth bump function and `Sₐ u = 𝓕⁻ (φ (2^{-a} ·) • 𝓕 u)` the low-pass
truncation at frequency `2^a`. The space `𝓢'_h` consists of the tempered distributions `u` with
`Sₐ u → 0` in `𝓢'` as `a → -∞` (`TemperedDistribution.vanishingAtLowFrequencies`). These are
exactly the distributions that are the sum `∑_{j ∈ ℤ} Pⱼ u` of their homogeneous Littlewood–Paley
blocks (`TemperedDistribution.tendsto_sum_homogeneousLittlewoodPaleyBlock_iff`).

This is the variant of the space `𝓢'_h` of Bahouri–Chemin–Danchin defined by convergence in `𝓢'`.
Their Definition 1.26 asks for the stronger convergence `‖θ(λD) u‖_{L^∞} → 0` as `λ → ∞` for
every test function `θ`, so their space is contained in the one defined here. Their space does not
involve a choice of cutoff, whereas the one here is defined through `φ`, and its independence of
`φ` is not claimed. An element whose blocks `Pⱼ u` tend to `0` in `Lᵖ` as `j → -∞` lies in the space
of every bump function (`TemperedDistribution.mem_vanishingAtLowFrequencies_of_tendsto_block`).

A distribution in `𝓢'_h` whose Fourier transform vanishes on `E \ {0}` is zero: all its blocks
vanish, so it is the sum of zero blocks. Hence `𝓢'_h` meets each class modulo distributions with
spectrum at the origin, such as polynomials, at most once
(`TemperedDistribution.eq_of_mem_vanishingAtLowFrequencies`). A constant function, whose
truncations are all equal to itself, does not lie in `𝓢'_h`.

## Main declarations

* `TemperedDistribution.vanishingAtLowFrequencies F φ`: the subspace `𝓢'_h`.
* `TemperedDistribution.mem_vanishingAtLowFrequencies_iff_tendsto_sum`: the elements of `𝓢'_h`
  are the sums of their homogeneous blocks.
* `TemperedDistribution.fourierMultiplierCLM_mem_vanishingAtLowFrequencies`: Fourier multipliers
  preserve `𝓢'_h`, and so does the Laplacian
  (`TemperedDistribution.laplacian_mem_vanishingAtLowFrequencies`).
* `TemperedDistribution.eq_zero_of_mem_vanishingAtLowFrequencies`: an element of `𝓢'_h` with
  spectrum at the origin is zero.
* `TemperedDistribution.eq_of_forall_homogeneousLittlewoodPaleyBlock_eq`: two elements of `𝓢'_h`
  with the same homogeneous blocks are equal, and
  `TemperedDistribution.eq_of_forall_fourierMultiplierCLM_eq`: so are two elements with the same
  Fourier multipliers `𝓕⁻ (σ • 𝓕 ·)` for all test functions `σ` supported away from the origin.
* `TemperedDistribution.mem_vanishingAtLowFrequencies_of_isVanishingOn_ball`: a distribution whose
  Fourier transform vanishes near the origin lies in `𝓢'_h`; so do the blocks `Pⱼ u`
  (`TemperedDistribution.homogeneousLittlewoodPaleyBlock_mem_vanishingAtLowFrequencies`).
* `TemperedDistribution.mem_vanishingAtLowFrequencies_of_tendsto_sum`: a limit of the partial sums
  of the homogeneous blocks of a distribution lies in `𝓢'_h`.
* `TemperedDistribution.vanishingAtLowFrequenciesLp F φ p`: the subspace `Lᵖ ∩ 𝓢'_h` of `Lᵖ`. It is
  closed (`TemperedDistribution.isClosed_vanishingAtLowFrequenciesLp`), and for `p < ∞` on a
  nontrivial space it is all of `Lᵖ` (`TemperedDistribution.vanishingAtLowFrequenciesLp_eq_top`).
* `TemperedDistribution.vanishingAtLowFrequencies_eq_of_two_zpow_smul`: `𝓢'_h` is the same for
  `φ` and `φ (2^k ·)`.
* `TemperedDistribution.mem_vanishingAtLowFrequencies_of_tendsto_block`: if `u` lies in `𝓢'_h` for
  one bump function and its homogeneous blocks tend to `0` in `Lᵖ`, `1 ≤ p ≤ ∞`, as `j → -∞`, then
  `u` lies in `𝓢'_h` for every bump function.
* `TemperedDistribution.mem_vanishingAtLowFrequencies_of_tendsto_Lp`: if the low-pass truncations
  tend to `0` in `Lᵖ`, `1 ≤ p ≤ ∞`, then `u` lies in `𝓢'_h` for every bump function. For `p = ∞`
  this is the convergence that Bahouri, Chemin and Danchin ask for.
* `TemperedDistribution.toTemperedDistribution_mem_vanishingAtLowFrequencies_of_ae_eq_fourierInv`:
  on a nontrivial space, an `Lᵖ` function, `p ≤ ∞`, that is the inverse Fourier transform of an
  integrable function lies in `𝓢'_h`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Definition 1.26
  (the space `𝓢'_h` with convergence in `L^∞`, of which the space here is the weaker `𝓢'`
  variant).
-/

public section

open Filter Topology MeasureTheory
open FourierTransform Distribution
open scoped Laplacian SchwartzMap ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The space `𝓢'_h` of tempered distributions **vanishing at low frequencies**: the `u` whose
low-pass truncations `𝓕⁻ (φ (2^{-a} ·) • 𝓕 u)` tend to `0` in `𝓢'` as `a → -∞`. This is the
`𝓢'`-convergence variant of the space of Bahouri–Chemin–Danchin (Definition 1.26), who ask for
convergence in `L^∞` for every cutoff; it contains their space. It is defined through the bump
function `φ`, and its independence of `φ` is not claimed. -/
noncomputable def vanishingAtLowFrequencies (φ : ContDiffBump (0 : E)) :
    Submodule ℂ 𝓢'(E, F) where
  carrier := {u | Tendsto
    (fun a : ℤ ↦ fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u) atBot (𝓝 0)}
  add_mem' {u v} hu hv := by
    simpa only [Set.mem_ofPred_eq, map_add, add_zero] using hu.add hv
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using tendsto_const_nhds
  smul_mem' c u hu := by
    simpa only [Set.mem_ofPred_eq, map_smul, smul_zero] using hu.const_smul c

variable (φ : ContDiffBump (0 : E))

/-- Membership in `𝓢'_h`: the low-pass truncations tend to `0` as `a → -∞`. -/
theorem mem_vanishingAtLowFrequencies_iff {u : 𝓢'(E, F)} :
    u ∈ vanishingAtLowFrequencies F φ ↔ Tendsto
      (fun a : ℤ ↦ fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u) atBot
        (𝓝 0) :=
  Iff.rfl

/-- A tempered distribution lies in `𝓢'_h` exactly when it is the sum `∑_{j ∈ ℤ} Pⱼ u` of its
homogeneous blocks, as the limit of the two-sided partial sums. -/
theorem mem_vanishingAtLowFrequencies_iff_tendsto_sum {u : 𝓢'(E, F)} :
    u ∈ vanishingAtLowFrequencies F φ ↔ Tendsto (fun ab : ℤ × ℤ ↦
      ∑ j ∈ Finset.Ioc ab.1 ab.2, homogeneousLittlewoodPaleyBlock F φ j u)
        (atBot ×ˢ atTop) (𝓝 u) :=
  (tendsto_sum_homogeneousLittlewoodPaleyBlock_iff φ u).symm

/-- **Fourier multipliers preserve `𝓢'_h`.** If `u ∈ 𝓢'_h`, then `T_g u ∈ 𝓢'_h` for every
symbol `g`: the multiplier commutes with the homogeneous blocks. Without temperate growth of `g`,
`T_g u` is `0`. -/
theorem fourierMultiplierCLM_mem_vanishingAtLowFrequencies (g : E → ℂ)
    {u : 𝓢'(E, F)} (hu : u ∈ vanishingAtLowFrequencies F φ) :
    fourierMultiplierCLM F g u ∈ vanishingAtLowFrequencies F φ := by
  rw [mem_vanishingAtLowFrequencies_iff_tendsto_sum] at hu ⊢
  refine (((fourierMultiplierCLM F g).continuous.tendsto u).comp hu).congr fun ab ↦ ?_
  rw [Function.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (homogeneousLittlewoodPaleyBlock_fourierMultiplierCLM_comm φ g j u).symm

/-- The Laplacian preserves the distributions vanishing at low frequencies. -/
theorem laplacian_mem_vanishingAtLowFrequencies {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) : Δ u ∈ vanishingAtLowFrequencies F φ := by
  rw [laplacian_eq_fourierMultiplierCLM]
  exact Submodule.smul_of_tower_mem _ _ (fourierMultiplierCLM_mem_vanishingAtLowFrequencies φ _ hu)

/-- **No spectrum at the origin in `𝓢'_h`.** An element of `𝓢'_h` whose Fourier transform
vanishes on `E \ {0}`, such as a polynomial, is zero. -/
theorem eq_zero_of_mem_vanishingAtLowFrequencies {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (h : IsVanishingOn (𝓕 u : 𝓢'(E, F)) {0}ᶜ) :
    u = 0 := by
  have hlim := (mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hu
  simp only [homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ h,
    Finset.sum_const_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Uniqueness of representatives in `𝓢'_h`.** Two elements of `𝓢'_h` that differ by a
distribution with spectrum at the origin, such as a polynomial, are equal. -/
theorem eq_of_mem_vanishingAtLowFrequencies {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ)
    (h : IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ) : u = v :=
  sub_eq_zero.1 (eq_zero_of_mem_vanishingAtLowFrequencies φ (sub_mem hu hv) h)

/-- **Distributions without low frequencies lie in `𝓢'_h`.** If the Fourier transform of `u`
vanishes on a ball of positive radius about the origin, then `u ∈ 𝓢'_h`: its low-pass truncations
vanish at low enough frequency. -/
theorem mem_vanishingAtLowFrequencies_of_isVanishingOn_ball {u : 𝓢'(E, F)} {r : ℝ} (hr : 0 < r)
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 r)) :
    u ∈ vanishingAtLowFrequencies F φ :=
  (mem_vanishingAtLowFrequencies_iff φ).2
    (tendsto_fourierMultiplierCLM_two_zpow_atBot_of_isVanishingOn_ball φ hr hu)

/-- **The blocks vanish at low frequencies.** For every tempered distribution `u`,
`Pⱼ u ∈ 𝓢'_h`. -/
theorem homogeneousLittlewoodPaleyBlock_mem_vanishingAtLowFrequencies (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j u ∈ vanishingAtLowFrequencies F φ :=
  mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ
    (mul_pos (zpow_pos two_pos (j - 1)) φ.rIn_pos)
    ((isVanishingOn_fourier_homogeneousLittlewoodPaleyBlock φ j u).mono Set.subset_union_left)

/-- **Elements of `𝓢'_h` are determined by their blocks.** Two elements of `𝓢'_h` with the same
homogeneous blocks `Pⱼ`, `j ∈ ℤ`, are equal, since each is the sum of its blocks. -/
theorem eq_of_forall_homogeneousLittlewoodPaleyBlock_eq {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ)
    (h : ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = homogeneousLittlewoodPaleyBlock F φ j v) :
    u = v := by
  have hu' := (mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hu
  simp only [h] at hu'
  exact tendsto_nhds_unique hu' ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hv)

open scoped ContDiff in
/-- **Elements of `𝓢'_h` are determined off the origin.** Two elements `u`, `v` of `𝓢'_h` are equal
as soon as `𝓕⁻ (σ • 𝓕 u) = 𝓕⁻ (σ • 𝓕 v)` for every test function `σ` supported away from the
origin: the symbols of the homogeneous blocks are such functions. -/
theorem eq_of_forall_fourierMultiplierCLM_eq {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ)
    (h : ∀ σ : E → ℂ, ContDiff ℝ ∞ σ → HasCompactSupport σ → 0 ∉ tsupport σ →
      fourierMultiplierCLM F σ u = fourierMultiplierCLM F σ v) : u = v :=
  eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ hu hv fun j ↦ by
    simpa only [homogeneousLittlewoodPaleyBlock_apply] using
      h _ (φ.contDiff_ofReal_littlewoodPaley j) (φ.hasCompactSupport_ofReal_littlewoodPaley j)
        (φ.zero_notMem_tsupport_ofReal_littlewoodPaley j)

/-- **Sums of blocks lie in `𝓢'_h`.** If the two-sided partial sums `∑_{a < j ≤ b} Pⱼ u` converge
to `v`, then `v ∈ 𝓢'_h`: `v` has the same blocks as `u`, so it is the sum of its own blocks. -/
theorem mem_vanishingAtLowFrequencies_of_tendsto_sum {u v : 𝓢'(E, F)}
    (h : Tendsto (fun ab : ℤ × ℤ ↦
      ∑ j ∈ Finset.Ioc ab.1 ab.2, homogeneousLittlewoodPaleyBlock F φ j u)
        (atBot ×ˢ atTop) (𝓝 v)) :
    v ∈ vanishingAtLowFrequencies F φ := by
  have hb := homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub φ <|
    isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.2 <|
      φ.isHomogeneousDyadicPartition_littlewoodPaley.sub_mem_polynomialFunctions_of_tendsto_sum
        (by simpa only [homogeneousLittlewoodPaleyBlock_apply] using h)
  rw [mem_vanishingAtLowFrequencies_iff_tendsto_sum]
  simpa only [hb] using h

/-! ### `Lᵖ` functions vanishing at low frequencies -/

section Lp

open MeasureTheory
open scoped ENNReal

variable [CompleteSpace F]

variable (F) in
/-- The space `Lᵖ ∩ 𝓢'_h` of the **`Lᵖ` functions vanishing at low frequencies**, as a subspace of
`Lᵖ`. For `p < ∞` on a nontrivial space it is all of `Lᵖ`
(`TemperedDistribution.vanishingAtLowFrequenciesLp_eq_top`); for `p = ∞` it is a proper
closed subspace, which contains no nonzero constant. -/
noncomputable def vanishingAtLowFrequenciesLp (φ : ContDiffBump (0 : E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp F p (volume : Measure E)) :=
  (vanishingAtLowFrequencies F φ).comap
    (Lp.toTemperedDistributionCLM F (volume : Measure E) p).toLinearMap

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp]
theorem mem_vanishingAtLowFrequenciesLp {g : Lp F p (volume : Measure E)} :
    g ∈ vanishingAtLowFrequenciesLp F φ p ↔ (g : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ :=
  Iff.rfl

/-- For `p < ∞` on a nontrivial space every `Lᵖ` function vanishes at low frequencies. -/
theorem vanishingAtLowFrequenciesLp_eq_top [Nontrivial E] (hp : p ≠ ∞) :
    vanishingAtLowFrequenciesLp F φ p = ⊤ :=
  Submodule.eq_top_iff'.2 fun g ↦ (mem_vanishingAtLowFrequencies_iff φ).2
    (tendsto_fourierMultiplierCLM_two_zpow_atBot φ hp g)

/-- **`Lᵖ ∩ 𝓢'_h` is closed in `Lᵖ`**, for every `1 ≤ p ≤ ∞`: the low-pass truncations are bounded
on `Lᵖ` uniformly in the frequency. -/
theorem isClosed_vanishingAtLowFrequenciesLp :
    IsClosed (vanishingAtLowFrequenciesLp F φ p : Set (Lp F p (volume : Measure E))) := by
  have hset : (vanishingAtLowFrequenciesLp F φ p : Set (Lp F p (volume : Measure E))) =
      ⋂ ψ : 𝓢(E, ℂ), {g : Lp F p (volume : Measure E) | Tendsto (fun a : ℤ ↦ fourierMultiplierCLM F
        (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) (g : 𝓢'(E, F)) ψ) atBot (𝓝 0)} := by
    ext g
    simp only [SetLike.mem_coe, mem_vanishingAtLowFrequenciesLp, mem_vanishingAtLowFrequencies_iff,
      PointwiseConvergenceCLM.tendsto_iff_forall_tendsto, zero_apply, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  refine isClosed_iInter fun ψ ↦ ?_
  have hpq : (1 - p⁻¹)⁻¹.HolderConjugate p :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' (Fact.out : 1 ≤ p)).symm
  have : Fact (1 ≤ (1 - p⁻¹)⁻¹) := ⟨hpq.one_le⟩
  set K := (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖ψ.toLp (1 - p⁻¹)⁻¹ (volume : Measure E)‖
  -- The truncations of `f ∈ Lᵖ`, tested against `ψ`, are bounded by `K ‖f‖`.
  have hbound (a : ℤ) (f : Lp F p (volume : Measure E)) :
      ‖fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) (f : 𝓢'(E, F)) ψ‖ ≤
        K * ‖f‖ := by
    obtain ⟨h, hh, hhf⟩ := exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ
      (zpow_pos (two_pos (α := ℝ)) a).ne' f
    rw [hh]
    refine (Lp.norm_toTemperedDistribution_apply_le hpq h ψ).trans ?_
    calc _ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ * ‖ψ.toLp (1 - p⁻¹)⁻¹ volume‖ := by gcongr
      _ = K * ‖f‖ := by ring
  -- So they are equicontinuous in `f`, and convergence to `0` is a closed condition.
  refine (LipschitzWith.uniformEquicontinuous _ K.toNNReal fun a ↦ .of_dist_le' fun f g ↦
    ?_).equicontinuous.isClosed_setOfPred_tendsto continuous_const
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← map_sub, ← Lp.toTemperedDistribution_sub]
  exact hbound a (f - g)

instance completeSpace_vanishingAtLowFrequenciesLp :
    CompleteSpace (vanishingAtLowFrequenciesLp F φ p) :=
  (isClosed_vanishingAtLowFrequenciesLp φ).completeSpace_coe

/-- **Inverse Fourier transforms of integrable functions vanish at low frequencies.** On a
nontrivial space, if an `Lᵖ` function `g`, for instance a bounded one, is the inverse Fourier
transform of an integrable function `h`, then it lies in `𝓢'_h`: the truncations of `g` are the
inverse Fourier transforms of `φ (2^{-a} ·) h`, which tend to `0` in `L¹` as `a → -∞`. -/
theorem toTemperedDistribution_mem_vanishingAtLowFrequencies_of_ae_eq_fourierInv [Nontrivial E]
    {g : Lp F p (volume : Measure E)} {h : E → F} (hh : Integrable h) (hg : g =ᵐ[volume] 𝓕⁻ h) :
    (g : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ := by
  rw [mem_vanishingAtLowFrequencies_iff, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro η
  have hφ (a : ℤ) : (fun ξ : E ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)).HasTemperateGrowth := by
    rw [← φ.coe_lowPassSchwartz (zpow_ne_zero a two_ne_zero)]
    exact SchwartzMap.hasTemperateGrowth _
  simp only [Lp.fourierMultiplierCLM_apply_of_ae_eq_fourierInv hh hg (hφ _), zero_apply]
  rw [← integral_zero E F (μ := volume)]
  -- The integrand is dominated by a multiple of `‖h‖`, and is eventually zero at each `ξ ≠ 0`.
  have hηcont : Continuous (𝓕⁻ η : 𝓢(E, ℂ)) := (𝓕⁻ η).continuous
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖(𝓕⁻ η : 𝓢(E, ℂ)) ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (𝓕⁻ η).decay 0 0
    exact ⟨C, fun ξ ↦ by simpa using hC.2 ξ⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ C * ‖h ξ‖)
    (Eventually.of_forall fun a ↦ ?_) (Eventually.of_forall fun a ↦ ae_of_all _ fun ξ ↦ ?_)
    (hh.norm.const_mul C) ?_
  · exact (((hφ a).1.continuous.mul hηcont).aestronglyMeasurable).smul hh.aestronglyMeasurable
  · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (hC ξ)
  · filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
    have hlt := (TauCeti.tendsto_zpow_atBot_nhds_zero_of_one_lt (one_lt_two (α := ℝ))).eventually
      (gt_mem_nhds (div_pos (norm_pos_iff.2 hξ) φ.rOut_pos))
    refine tendsto_const_nhds.congr' (hlt.mono fun a ha ↦ ?_)
    dsimp only
    rw [φ.apply_inv_smul_eq_zero_of_le_norm (zpow_pos two_pos a)
      ((lt_div_iff₀ φ.rOut_pos).1 ha).le, Complex.ofReal_zero, zero_mul, zero_smul]

end Lp

/-! ### Change of the bump function -/

section ChangeBump

/-- **`𝓢'_h` under dyadic dilations of the bump function.** The bump functions `φ` and
`φ' = φ (2^k ·)`, `k ∈ ℤ`, have the same low-pass truncations up to a shift of the index, so they
define the same space `𝓢'_h`. -/
theorem vanishingAtLowFrequencies_eq_of_two_zpow_smul {φ φ' : ContDiffBump (0 : E)} {k : ℤ}
    (hφ : ∀ ξ, φ' ξ = φ ((2 : ℝ) ^ k • ξ)) :
    vanishingAtLowFrequencies F φ' = vanishingAtLowFrequencies F φ := by
  ext u
  have h (a : ℤ) : (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) =
      fun ξ ↦ (φ (((2 : ℝ) ^ (a - k))⁻¹ • ξ) : ℂ) := by
    funext ξ
    rw [hφ, smul_smul, zpow_sub₀ two_ne_zero, inv_div, div_eq_mul_inv]
  simp only [mem_vanishingAtLowFrequencies_iff, h]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.comp (tendsto_atBot_add_const_right _ (-k) tendsto_id)⟩
  simpa [Function.comp_def] using hu.comp (tendsto_atBot_add_const_right _ k tendsto_id)

/-- On a space with one point, all bump functions define the same space `𝓢'_h`. -/
theorem vanishingAtLowFrequencies_eq_of_subsingleton [Subsingleton E]
    (φ φ' : ContDiffBump (0 : E)) :
    vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ' := by
  have h (x : E) : φ x = φ' x := by
    rw [Subsingleton.elim x 0, φ.apply_center, φ'.apply_center]
  ext u
  simp only [mem_vanishingAtLowFrequencies_iff, h]

/-- Where one low-pass symbol equals `1` on the support of another, composing the two truncations
gives the second one. -/
private theorem fourierMultiplierCLM_two_zpow_comp {φ φ' : ContDiffBump (0 : E)} {a b : ℤ}
    (h : (2 : ℝ) ^ a * φ'.rOut ≤ 2 ^ b * φ.rIn) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ))
      (fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ b)⁻¹ • ξ) : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u := by
  have hg : (fun ξ : E ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)).HasTemperateGrowth := by
    rw [← φ'.coe_lowPassSchwartz (zpow_ne_zero a two_ne_zero)]
    exact SchwartzMap.hasTemperateGrowth _
  exact fourierMultiplierCLM_fourierMultiplierCLM_inv_smul_of_support_subset φ (zpow_pos two_pos b)
    hg ((Function.support_subset_iff'.2
      (φ'.ofReal_apply_inv_smul_eq_zero (zpow_pos two_pos a))).trans
        (Metric.closedBall_subset_closedBall h)) u

/-- The truncation by `φ'` at frequency `2^a` is the one by `φ` at frequency `2^(a-M)` plus the
truncations by `φ'` of the finitely many homogeneous blocks of `φ` with indices in
`(a - M, a + L]`. -/
private theorem fourierMultiplierCLM_two_zpow_eq_add_sum {φ φ' : ContDiffBump (0 : E)} {a : ℤ}
    {L M : ℕ} (h1 : (2 : ℝ) ^ a * φ'.rOut ≤ 2 ^ (a + L) * φ.rIn)
    (h2 : (2 : ℝ) ^ (a - M) * φ.rOut ≤ 2 ^ a * φ'.rIn) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u =
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (a - M))⁻¹ • ξ) : ℂ)) u +
        ∑ j ∈ Finset.Ioc (-M : ℤ) L,
          fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ))
            (homogeneousLittlewoodPaleyBlock F φ (a + j) u) := by
  have hsum : ∑ j ∈ Finset.Ioc (-M : ℤ) L, homogeneousLittlewoodPaleyBlock F φ (a + j) u =
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (a + L))⁻¹ • ξ) : ℂ)) u -
        fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (a - M))⁻¹ • ξ) : ℂ)) u := by
    have h := congr($(sum_homogeneousLittlewoodPaleyBlock_Ioc (F := F) φ
      (show a + -(M : ℤ) ≤ a + L by omega)) u)
    rw [← Finset.map_add_left_Ioc, Finset.sum_map, _root_.sum_apply, _root_.sub_apply,
      ← sub_eq_add_neg] at h
    simpa only [addLeftEmbedding_apply] using h
  have hhigh := fourierMultiplierCLM_two_zpow_comp h1 u
  have hlow : fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ))
      (fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (a - M))⁻¹ • ξ) : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (a - M))⁻¹ • ξ) : ℂ)) u := by
    rw [fourierMultiplierCLM_fourierMultiplierCLM_comm]
    exact fourierMultiplierCLM_two_zpow_comp h2 u
  rw [← map_sum, hsum, map_sub, hhigh, hlow, add_sub_cancel]

/-- **Low-frequency blocks tending to `0` in `Lᵖ`.** If `u` lies in the space `𝓢'_h` of `φ` and its
homogeneous blocks `Pⱼ u` built from `φ` are, for `j` small enough, `Lᵖ` functions `g j`,
`1 ≤ p ≤ ∞`, tending to `0` in `Lᵖ` as `j → -∞`, then `u` lies in the space `𝓢'_h` of every bump
function `φ'`: the truncation of `u` by `φ'` differs from one by `φ` by a sum of a fixed number of
truncated blocks. -/
theorem mem_vanishingAtLowFrequencies_of_tendsto_block [CompleteSpace F]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) {g : ℤ → Lp F p (volume : Measure E)}
    (hg : ∀ᶠ j in atBot, homogeneousLittlewoodPaleyBlock F φ j u = g j)
    (hlim : Tendsto g atBot (𝓝 0)) (φ' : ContDiffBump (0 : E)) :
    u ∈ vanishingAtLowFrequencies F φ' := by
  obtain ⟨L, hL⟩ := φ.exists_le_two_pow_mul_rIn φ'.rOut
  obtain ⟨M, hM⟩ := φ'.exists_le_two_pow_mul_rIn φ.rOut
  choose h hh hhn using fun a j : ℤ ↦ exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ'
    (zpow_ne_zero a (two_ne_zero (α := ℝ))) (g (a + j))
  -- With `S` and `S'` the truncations of `φ` and `φ'`,
  -- `S'_a u = S_{a-M} u + ∑_{-M < j ≤ L} S'_a P_{a+j} u`.
  have hsum : ∀ᶠ a : ℤ in atBot,
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (a - M))⁻¹ • ξ) : ℂ)) u +
        ((∑ j ∈ Finset.Ioc (-M : ℤ) L, h a j : Lp F p (volume : Measure E)) : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u := by
    have hev : ∀ᶠ a : ℤ in atBot, ∀ j ∈ Finset.Ioc (-M : ℤ) L,
        homogeneousLittlewoodPaleyBlock F φ (a + j) u = g (a + j) :=
      (Finset.eventually_all _).2 fun j _ ↦
        (tendsto_atBot_add_const_right _ j tendsto_id).eventually hg
    filter_upwards [hev] with a ha
    have h1 : (2 : ℝ) ^ a * φ'.rOut ≤ 2 ^ (a + L) * φ.rIn := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]; gcongr
    have h2 : (2 : ℝ) ^ (a - M) * φ.rOut ≤ 2 ^ a * φ'.rIn := by
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
        mul_assoc]
      gcongr
      rwa [mul_comm]
    rw [fourierMultiplierCLM_two_zpow_eq_add_sum h1 h2, ← Lp.toTemperedDistributionCLM_apply,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [ha j hj, hh, Lp.toTemperedDistributionCLM_apply]
  have hz : Tendsto (fun a : ℤ ↦ ∑ j ∈ Finset.Ioc (-M : ℤ) L, h a j) atBot (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.Ioc (-M : ℤ) L)]
    refine tendsto_finsetSum _ fun j _ ↦ squeeze_zero_norm (hhn · j) ?_
    simpa using ((hlim.comp (tendsto_atBot_add_const_right _ j tendsto_id)).norm).const_mul
      (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ' ξ : ℂ)) x‖)
  rw [mem_vanishingAtLowFrequencies_iff]
  refine Tendsto.congr' hsum ?_
  simpa [Function.comp_def, sub_eq_add_neg] using
    (((mem_vanishingAtLowFrequencies_iff φ).1 hu).comp
      (tendsto_atBot_add_const_right _ (-M : ℤ) tendsto_id)).add
        (((Lp.toTemperedDistributionCLM F (volume : Measure E) p).continuous.tendsto 0).comp hz)

/-- **Low-pass truncations tending to `0` in `Lᵖ`.** If the low-pass truncations of `u` built from
`φ` at low enough frequencies `2^a` are `Lᵖ` functions `w a`, `1 ≤ p ≤ ∞`, tending to `0` in `Lᵖ` as
`a → -∞`, then `u` lies in the space `𝓢'_h` of every bump function `φ'`. -/
theorem mem_vanishingAtLowFrequencies_of_tendsto_Lp [CompleteSpace F]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    {w : ℤ → Lp F p (volume : Measure E)}
    (hw : ∀ᶠ a : ℤ in atBot,
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u = w a)
    (hlim : Tendsto w atBot (𝓝 0)) (φ' : ContDiffBump (0 : E)) :
    u ∈ vanishingAtLowFrequencies F φ' := by
  have hsub : Tendsto (fun j : ℤ ↦ j + -1) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  refine mem_vanishingAtLowFrequencies_of_tendsto_block (φ := φ) (g := fun j ↦ w j - w (j + -1))
    ?_ ?_ (by simpa using hlim.sub (hlim.comp hsub)) φ'
  · rw [mem_vanishingAtLowFrequencies_iff]
    refine Tendsto.congr' (hw.mono fun a ha ↦ ha.symm) ?_
    simpa [Function.comp_def] using
      ((Lp.toTemperedDistributionCLM F (volume : Measure E) p).continuous.tendsto 0).comp hlim
  · filter_upwards [hw, hsub.eventually hw] with j hj hj'
    have h := congr($(sum_homogeneousLittlewoodPaleyBlock_Ioc (F := F) φ
      (show j + -1 ≤ j by omega)) u)
    have hI : Finset.Ioc (j + -1) j = {j} := by
      rw [← sub_eq_add_neg, Finset.Ioc_sub_one_left_eq_Icc, Finset.Icc_self]
    rw [hI, Finset.sum_singleton, _root_.sub_apply, hj] at h
    rw [h, hj', Lp.toTemperedDistribution_sub]

end ChangeBump

end TemperedDistribution
