/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Completeness of the realised homogeneous Sobolev spaces

Let `n` be the dimension of `E`, let `1 ≤ p ≤ ∞` and let `s < n / p`, where `1/∞ = 0`. This file
shows that the Riesz derivative `u ↦ |D|^s u` maps the realised homogeneous Sobolev space
`\dot W^{s,p}` (`TauCeti.HomogeneousSobolevSpace`) onto the space `Lᵖ ∩ 𝓢'_h` of `Lᵖ` functions
vanishing at low frequencies, and that `Lᵖ ∩ 𝓢'_h` is closed in `Lᵖ`. So `\dot W^{s,p}` is a Banach
space. For `p < ∞` on a nontrivial space every `Lᵖ` function vanishes at low frequencies, and
`\dot W^{s,p}` is isometric to `Lᵖ`.

* **Closedness.** The low-pass truncations `Sₐ g = 𝓕⁻ (φ (2^{-a} ·) • 𝓕 g)` are bounded on `Lᵖ`
  uniformly in `a`, so the condition `Sₐ g → 0` in `𝓢'` passes to limits in `Lᵖ`.
* **Surjectivity.** Given `g ∈ Lᵖ`, the inverse of the Riesz derivative is `u = ∑ⱼ |D|^{-s} Pⱼ g`.
  At low frequencies, Bernstein's inequality gives `‖|D|^{-s} Pⱼ g‖_∞ ≤ C 2^{j(n/p - s)} ‖g‖_p`, a
  geometric series as `j → -∞` because `s < n/p`. At high frequencies, `|D|^{-s} Pⱼ g` is the image
  of `|D|^{-s-2N} Pⱼ g` under the Fourier multiplier `(2π‖ξ‖)^{2N}`, continuous on `𝓢'`, and
  `‖|D|^{-s-2N} Pⱼ g‖_p ≤ C 2^{-j(s+2N)} ‖g‖_p`, a geometric series as `j → ∞` for `2N > -s`. The
  sum has blocks `Pⱼ u = |D|^{-s} Pⱼ g`, so it is the sum of its blocks and lies in `𝓢'_h`, and
  `|D|^s Pⱼ u = Pⱼ g`.

## Main declarations

* `TauCeti.vanishingAtLowFrequenciesLp F φ p`: the subspace `Lᵖ ∩ 𝓢'_h` of `Lᵖ`, with
  `TauCeti.isClosed_vanishingAtLowFrequenciesLp` and, for `p < ∞`,
  `TauCeti.vanishingAtLowFrequenciesLp_eq_top`.
* `TemperedDistribution.exists_hasSum_rieszDerivBlock_neg`: the series `∑ⱼ |D|^{-s} Pⱼ g` converges
  in `𝓢'` for `g ∈ Lᵖ` and `s < n / p`.
* `TauCeti.HomogeneousSobolevSpace.rieszDerivEquiv`: the linear isometric equivalence
  `|D|^s : \dot W^{s,p} ≃ Lᵖ ∩ 𝓢'_h`, whose inverse is the series above
  (`TauCeti.HomogeneousSobolevSpace.hasSum_toDistr_rieszDerivEquiv_symm`).
* `TauCeti.HomogeneousSobolevSpace.equivLp`: `|D|^s : \dot W^{s,p} ≃ Lᵖ` for `p < ∞`.
* `TauCeti.HomogeneousSobolevSpace.completeSpace`: `\dot W^{s,p}` is complete for `s < n / p`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3
  (homogeneous spaces realised in `𝓢'_h`).
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Section 3 (the
  spaces `\dot W^{σ,p}` on `ℝ⁴`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Distribution Filter Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

open TemperedDistribution

/-! ### `Lᵖ` functions vanishing at low frequencies -/

variable (F) in
/-- The space `Lᵖ ∩ 𝓢'_h` of the **`Lᵖ` functions vanishing at low frequencies**, as a subspace of
`Lᵖ`. For `p < ∞` on a nontrivial space it is all of `Lᵖ`
(`TauCeti.vanishingAtLowFrequenciesLp_eq_top`); for `p = ∞` it is a proper closed subspace, which
contains no nonzero constant. -/
def vanishingAtLowFrequenciesLp (φ : ContDiffBump (0 : E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp F p (volume : Measure E)) :=
  (vanishingAtLowFrequencies F φ).comap
    (Lp.toTemperedDistributionCLM F (volume : Measure E) p).toLinearMap

variable (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
  refine isClosed_of_closure_subset fun g hg ↦ (mem_vanishingAtLowFrequencies_iff φ).2 ?_
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro ψ
  rw [zero_apply]
  have hpq : (1 - p⁻¹)⁻¹.HolderConjugate p :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' (Fact.out : 1 ≤ p)).symm
  have : Fact (1 ≤ (1 - p⁻¹)⁻¹) := ⟨hpq.one_le⟩
  set K := (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖ψ.toLp (1 - p⁻¹)⁻¹ (volume : Measure E)‖
  have hK : 0 ≤ K := mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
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
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨f, hf, hfg⟩ := Metric.mem_closure_iff.1 hg (ε / (2 * (K + 1))) (by positivity)
  have hf' := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
    ((mem_vanishingAtLowFrequencies_iff φ).1 hf)) ψ
  filter_upwards [Metric.tendsto_nhds.1 hf' (ε / 2) (by positivity)] with a ha
  rw [zero_apply, dist_zero_right] at ha
  rw [dist_zero_right]
  have hsplit := hbound a (g - f)
  rw [Lp.toTemperedDistribution_sub, map_sub, sub_apply] at hsplit
  have hsmall : K * ‖g - f‖ < ε / 2 := by
    rw [dist_eq_norm] at hfg
    calc K * ‖g - f‖ ≤ K * (ε / (2 * (K + 1))) := by gcongr
      _ < (K + 1) * (ε / (2 * (K + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  calc _ ≤ _ := norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsplit.trans_lt hsmall) ha
    _ = ε := add_halves ε

instance completeSpace_vanishingAtLowFrequenciesLp :
    CompleteSpace (vanishingAtLowFrequenciesLp F φ p) :=
  (isClosed_vanishingAtLowFrequenciesLp φ).completeSpace_coe

end TauCeti

/-! ### Inverting the Riesz derivative -/

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The high-frequency half of `∑ⱼ |D|^t Pⱼ g` converges in `𝓢'` for every order `t` and every
`g ∈ Lᵖ`: it is the image under the Fourier multiplier `(2π‖ξ‖)^{2N}` of a series converging
geometrically in `Lᵖ`. -/
private theorem summable_rieszDerivBlock_natCast (t : ℝ) (g : Lp F p (volume : Measure E)) :
    Summable fun k : ℕ ↦ rieszDerivBlock F φ t k (g : 𝓢'(E, F)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ (t - 2 * N)
  choose h hh hhn using fun k : ℕ ↦ hC k g
  have ht : t - 2 * N < 0 := by
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith
  have hsum : Summable h := by
    refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ht)).mul_left C).mul_right ‖g‖) fun k ↦ ?_
    refine (hhn k).trans_eq ?_
    rw [Real.rpow_mul zero_le_two, Int.cast_natCast, Real.rpow_natCast]
  refine (hsum.map ((fourierMultiplierCLM F fun ξ ↦
    (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N) ∘L Lp.toTemperedDistributionCLM F volume p)
      (ContinuousLinearMap.continuous _)).congr fun k ↦ ?_
  rw [Function.comp_apply, ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hh,
    fourierMultiplierCLM_sq_pow_rieszDerivBlock, sub_add_cancel]

/-- The low-frequency half of `∑ⱼ |D|^{-s} Pⱼ g` converges in `𝓢'` for `g ∈ Lᵖ` and `s < n / p`: by
Bernstein's inequality it converges geometrically in `L^∞`. -/
private theorem summable_rieszDerivBlock_neg_neg_natCast {s : ℝ}
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (g : Lp F p (volume : Measure E)) :
    Summable fun k : ℕ ↦ rieszDerivBlock F φ (-s) (-(k + 1 : ℤ)) (g : 𝓢'(E, F)) := by
  set e : ℝ := Module.finrank ℝ E * p.toReal⁻¹
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ (-s)
  obtain ⟨B, hB, hBern⟩ := TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier
    (E := E) (F := F) (p := p) (q := ∞) le_top
  choose h hh hhn using fun k : ℕ ↦ hC (-(k + 1 : ℤ)) g
  choose w hw hwn using fun k : ℕ ↦ hBern
    (mul_pos (zpow_pos two_pos (-(k + 1 : ℤ))) φ.rOut_pos) (h k)
    (by rw [← hh]; exact isVanishingOn_fourier_rieszDerivBlock φ (-s) _ _)
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hwn
  have hr : (2 : ℝ) ^ (-(e - s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum : Summable w := by
    refine Summable.of_norm_bounded (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one
      (by positivity) hr)).mul_left (B * φ.rOut ^ e * C * ‖g‖)) fun k ↦ (hwn k).trans ?_
    have h2 : (0 : ℝ) < 2 ^ (-(k + 1 : ℤ)) := zpow_pos two_pos _
    have hpow : ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ e * 2 ^ (-s * (-(k + 1 : ℤ) : ℤ)) =
        (2 ^ (-(e - s))) ^ (k + 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      push_cast
      ring_nf
    calc _ ≤ B * (2 ^ (-(k + 1 : ℤ)) * φ.rOut) ^ e *
          (C * 2 ^ (-s * (-(k + 1 : ℤ) : ℤ)) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (hhn k)
            (mul_nonneg hB (Real.rpow_nonneg (mul_pos h2 φ.rOut_pos).le _))
      _ = B * φ.rOut ^ e * C * ‖g‖ * (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ e *
            2 ^ (-s * (-(k + 1 : ℤ) : ℤ))) := by
          rw [Real.mul_rpow h2.le φ.rOut_pos.le]
          ring
      _ = _ := by rw [hpow]
  refine (hsum.map (Lp.toTemperedDistributionCLM F volume ∞)
    (ContinuousLinearMap.continuous _)).congr fun k ↦ ?_
  rw [Function.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hw, hh]

/-- **The Riesz potential of an `Lᵖ` function.** For `g ∈ Lᵖ` and `s < n / p`, where `n` is the
dimension of `E` and `1/∞ = 0`, the series `∑_{j ∈ ℤ} |D|^{-s} Pⱼ g` converges in the tempered
distributions, to a distribution `u ∈ 𝓢'_h` with blocks `Pⱼ u = |D|^{-s} Pⱼ g`. -/
theorem exists_hasSum_rieszDerivBlock_neg {s : ℝ} (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (g : Lp F p (volume : Measure E)) :
    ∃ u : 𝓢'(E, F), HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j (g : 𝓢'(E, F))) u ∧
      u ∈ vanishingAtLowFrequencies F φ ∧
        ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = rieszDerivBlock F φ (-s) j g := by
  obtain ⟨a, ha⟩ := summable_rieszDerivBlock_natCast φ (-s) g
  obtain ⟨b, hb⟩ := summable_rieszDerivBlock_neg_neg_natCast φ hs g
  have hsum : HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j (g : 𝓢'(E, F))) (a + b) :=
    HasSum.of_nat_of_neg_add_one ha hb
  have hblock (i : ℤ) : homogeneousLittlewoodPaleyBlock F φ i (a + b) =
      rieszDerivBlock F φ (-s) i g := by
    refine (hsum.map (homogeneousLittlewoodPaleyBlock F φ i)
      (ContinuousLinearMap.continuous _)).unique ?_
    refine (hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ (-s) i
      (g : 𝓢'(E, F))).congr_fun fun j ↦ ?_
    rw [Function.comp_apply, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
      rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq]
  refine ⟨a + b, hsum, (mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).2 ?_, hblock⟩
  simp only [hblock]
  exact hsum.comp Finset.tendsto_Ioc_atBot_prod_atTop

end TemperedDistribution

namespace TauCeti.HomogeneousSobolevSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Every `Lᵖ` function vanishing at low frequencies is a Riesz derivative.** For `s < n / p` and
`g ∈ Lᵖ ∩ 𝓢'_h` there is `u ∈ \dot W^{s,p}` with `|D|^s u = g`, the sum `∑ⱼ |D|^{-s} Pⱼ g`. -/
theorem exists_rieszDeriv_eq (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    {g : Lp F p (volume : Measure E)} (hg : g ∈ vanishingAtLowFrequenciesLp F φ p) :
    ∃ u : HomogeneousSobolevSpace F φ s p, u.rieszDeriv = g ∧
      HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j (g : 𝓢'(E, F))) u.toDistr := by
  obtain ⟨u, hsum, hu, hblock⟩ := exists_hasSum_rieszDerivBlock_neg φ hs g
  refine ⟨⟨u, hu, g, hg, fun j ↦ ?_⟩, rfl, hsum⟩
  simpa only [neg_neg] using
    (rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock φ hblock j).symm

/-- The Riesz derivative of an element of `\dot W^{s,p}` lies in `Lᵖ ∩ 𝓢'_h`. -/
theorem rieszDeriv_mem_vanishingAtLowFrequenciesLp (u : HomogeneousSobolevSpace F φ s p) :
    u.rieszDeriv ∈ vanishingAtLowFrequenciesLp F φ p :=
  u.mem_vanishingAtLowFrequencies_rieszDeriv

variable (F φ s p) in
/-- The Riesz derivative as a linear isometry into `Lᵖ ∩ 𝓢'_h`, used to build
`TauCeti.HomogeneousSobolevSpace.rieszDerivEquiv`. -/
private def rieszDerivCodRestrictₗᵢ :
    HomogeneousSobolevSpace F φ s p →ₗᵢ[ℂ] vanishingAtLowFrequenciesLp F φ p where
  toLinearMap := (rieszDerivₗ F φ s p).codRestrict _ fun u ↦
    (rieszDerivₗ_apply u).symm ▸ rieszDeriv_mem_vanishingAtLowFrequenciesLp u
  norm_map' u := by
    rw [← Submodule.norm_coe, LinearMap.codRestrict_apply, rieszDerivₗ_apply, norm_rieszDeriv]

private theorem coe_rieszDerivCodRestrictₗᵢ_apply (u : HomogeneousSobolevSpace F φ s p) :
    (rieszDerivCodRestrictₗᵢ F φ s p u : Lp F p (volume : Measure E)) = u.rieszDeriv :=
  rieszDerivₗ_apply u

/-- **The Riesz derivative is onto below the critical order.** For `s < n / p`, `u ↦ |D|^s u` is a
linear isometric equivalence of `\dot W^{s,p}` with the closed subspace `Lᵖ ∩ 𝓢'_h` of `Lᵖ`. -/
def rieszDerivEquiv (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] vanishingAtLowFrequenciesLp F φ p :=
  LinearIsometryEquiv.ofSurjective (rieszDerivCodRestrictₗᵢ F φ s p) fun ⟨_, hg⟩ ↦
    let ⟨u, hu, _⟩ := exists_rieszDeriv_eq hs hg
    ⟨u, Subtype.ext ((coe_rieszDerivCodRestrictₗᵢ_apply u).trans hu)⟩

@[simp]
theorem coe_rieszDerivEquiv_apply (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (u : HomogeneousSobolevSpace F φ s p) :
    (rieszDerivEquiv hs u : Lp F p (volume : Measure E)) = u.rieszDeriv :=
  coe_rieszDerivCodRestrictₗᵢ_apply u

@[simp]
theorem rieszDeriv_rieszDerivEquiv_symm (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (g : vanishingAtLowFrequenciesLp F φ p) : ((rieszDerivEquiv hs).symm g).rieszDeriv = g := by
  rw [← coe_rieszDerivEquiv_apply hs, LinearIsometryEquiv.apply_symm_apply]

/-- **The inverse of the Riesz derivative** is `g ↦ ∑_{j ∈ ℤ} |D|^{-s} Pⱼ g`, a series converging in
the tempered distributions. -/
theorem hasSum_toDistr_rieszDerivEquiv_symm (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (g : vanishingAtLowFrequenciesLp F φ p) :
    HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j ((g : Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      ((rieszDerivEquiv hs).symm g).toDistr := by
  obtain ⟨u, hu, hsum⟩ := exists_rieszDeriv_eq hs g.property
  rwa [show (rieszDerivEquiv hs).symm g = u from
    rieszDeriv_injective ((rieszDeriv_rieszDerivEquiv_symm hs g).trans hu.symm)]

/-- **The realised homogeneous Sobolev spaces are Banach spaces.** For `1 ≤ p ≤ ∞` and `s < n / p`,
where `n` is the dimension of `E` and `1/∞ = 0`, the space `\dot W^{s,p}` is complete. -/
theorem completeSpace (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    CompleteSpace (HomogeneousSobolevSpace F φ s p) :=
  (rieszDerivEquiv hs).toIsometryEquiv.completeSpace

/-- **`|D|^s : \dot W^{s,p} ≃ Lᵖ` for `p < ∞`.** On a nontrivial space, for `1 ≤ p < ∞` and
`s < n / p`, the Riesz derivative is a linear isometric equivalence of `\dot W^{s,p}` with `Lᵖ`. -/
def equivLp [Nontrivial E] (hp : p ≠ ∞) (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) :=
  LinearIsometryEquiv.ofSurjective (rieszDerivₗᵢ F φ s p) fun g ↦ by
    obtain ⟨u, hu, -⟩ := exists_rieszDeriv_eq (φ := φ) hs
      (g := g) (vanishingAtLowFrequenciesLp_eq_top (F := F) φ hp ▸ Submodule.mem_top)
    exact ⟨u, (rieszDerivₗᵢ_apply u).trans hu⟩

@[simp]
theorem equivLp_apply [Nontrivial E] (hp : p ≠ ∞) (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (u : HomogeneousSobolevSpace F φ s p) : equivLp hp hs u = u.rieszDeriv :=
  rieszDerivₗᵢ_apply u

@[simp]
theorem rieszDeriv_equivLp_symm [Nontrivial E] (hp : p ≠ ∞)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (g : Lp F p (volume : Measure E)) :
    ((equivLp (φ := φ) hp hs).symm g).rieszDeriv = g := by
  rw [← equivLp_apply hp hs, LinearIsometryEquiv.apply_symm_apply]

end TauCeti.HomogeneousSobolevSpace
