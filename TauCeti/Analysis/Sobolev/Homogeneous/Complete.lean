/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Completeness of the realised homogeneous Sobolev spaces

Let `n` be the dimension of `E`, let `1 ≤ p ≤ ∞` and let `s < n / p`, where `1/∞ = 0`. This file
shows that the Riesz derivative `u ↦ |D|^s u` maps the realised homogeneous Sobolev space
`\dot W^{s,p}` (`TauCeti.HomogeneousSobolevSpace`) onto the space `Lᵖ ∩ 𝓢'_h` of `Lᵖ` functions
vanishing at low frequencies, and that `Lᵖ ∩ 𝓢'_h` is closed in `Lᵖ`. So `\dot W^{s,p}` is a Banach
space. For `p < ∞` on a nontrivial space every `Lᵖ` function vanishes at low frequencies, and
`\dot W^{s,p}` is isometric to `Lᵖ`.

* **Closedness.** The low-pass truncations are bounded on `Lᵖ` uniformly in the frequency, so
  vanishing at low frequencies passes to limits in `Lᵖ`
  (`TemperedDistribution.isClosed_vanishingAtLowFrequenciesLp`).
* **Surjectivity.** Given `g ∈ Lᵖ ∩ 𝓢'_h`, the inverse of the Riesz derivative is
  `u = ∑ⱼ |D|^{-s} Pⱼ g`, which converges in `𝓢'` because `s < n / p`
  (`TemperedDistribution.exists_hasSum_rieszDerivBlock_neg`). The sum lies in `𝓢'_h` and has blocks
  `Pⱼ u = |D|^{-s} Pⱼ g`, so `|D|^s Pⱼ u = Pⱼ g`.

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.rieszDerivEquiv`: the linear isometric equivalence
  `|D|^s : \dot W^{s,p} ≃ Lᵖ ∩ 𝓢'_h`, whose inverse is the series above
  (`TauCeti.HomogeneousSobolevSpace.hasSum_toDistr_rieszDerivEquiv_symm`).
* `TauCeti.HomogeneousSobolevSpace.equivLp`: `|D|^s : \dot W^{s,p} ≃ Lᵖ` for `p < ∞`. At
  order zero its inverse is the inclusion of `Lᵖ` in the tempered distributions
  (`TauCeti.HomogeneousSobolevSpace.toDistr_equivLp_symm_of_orderZero`).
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

open MeasureTheory Distribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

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
  refine ⟨⟨u, hu, g, (mem_vanishingAtLowFrequenciesLp φ).1 hg, fun j ↦ ?_⟩, rfl, hsum⟩
  simpa only [neg_neg] using
    (rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock φ hblock j).symm

/-- The Riesz derivative of an element of `\dot W^{s,p}` lies in `Lᵖ ∩ 𝓢'_h`. -/
theorem rieszDeriv_mem_vanishingAtLowFrequenciesLp (u : HomogeneousSobolevSpace F φ s p) :
    u.rieszDeriv ∈ vanishingAtLowFrequenciesLp F φ p :=
  (mem_vanishingAtLowFrequenciesLp φ).2 u.mem_vanishingAtLowFrequencies_rieszDeriv

variable (F φ) in
/-- **The Riesz derivative is onto below the critical order.** For `s < n / p`, `u ↦ |D|^s u` is a
linear isometric equivalence of `\dot W^{s,p}` with the closed subspace `Lᵖ ∩ 𝓢'_h` of `Lᵖ`. -/
def rieszDerivEquiv (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] vanishingAtLowFrequenciesLp F φ p :=
  LinearIsometryEquiv.ofSurjective
    ((rieszDerivₗᵢ F φ s p).codRestrict _ fun u ↦ by
      rw [rieszDerivₗᵢ_apply]
      exact rieszDeriv_mem_vanishingAtLowFrequenciesLp u) fun ⟨_, hg⟩ ↦
        let ⟨u, hu, _⟩ := exists_rieszDeriv_eq hs hg
        ⟨u, Subtype.ext <| by rw [LinearIsometry.coe_codRestrict_apply, rieszDerivₗᵢ_apply, hu]⟩

@[simp]
theorem coe_rieszDerivEquiv_apply (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (u : HomogeneousSobolevSpace F φ s p) :
    (rieszDerivEquiv F φ hs u : Lp F p (volume : Measure E)) = u.rieszDeriv :=
  (LinearIsometry.coe_codRestrict_apply _ _ _ u).trans (rieszDerivₗᵢ_apply u)

@[simp]
theorem rieszDeriv_rieszDerivEquiv_symm (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (g : vanishingAtLowFrequenciesLp F φ p) : ((rieszDerivEquiv F φ hs).symm g).rieszDeriv = g := by
  rw [← coe_rieszDerivEquiv_apply hs, LinearIsometryEquiv.apply_symm_apply]

/-- **The inverse of the Riesz derivative** is `g ↦ ∑_{j ∈ ℤ} |D|^{-s} Pⱼ g`, a series converging in
the tempered distributions. -/
theorem hasSum_toDistr_rieszDerivEquiv_symm (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (g : vanishingAtLowFrequenciesLp F φ p) :
    HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j ((g : Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      ((rieszDerivEquiv F φ hs).symm g).toDistr := by
  obtain ⟨u, hu, hsum⟩ := exists_rieszDeriv_eq hs g.property
  rwa [show (rieszDerivEquiv F φ hs).symm g = u from
    rieszDeriv_injective ((rieszDeriv_rieszDerivEquiv_symm hs g).trans hu.symm)]

variable (F φ) in
/-- **The realised homogeneous Sobolev spaces are Banach spaces.** For `1 ≤ p ≤ ∞` and `s < n / p`,
where `n` is the dimension of `E` and `1/∞ = 0`, the space `\dot W^{s,p}` is complete. -/
theorem completeSpace (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    CompleteSpace (HomogeneousSobolevSpace F φ s p) :=
  (rieszDerivEquiv F φ hs).toIsometryEquiv.completeSpace

variable (F φ) in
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
    (u : HomogeneousSobolevSpace F φ s p) :
    equivLp F φ hp hs u = u.rieszDeriv :=
  rieszDerivₗᵢ_apply u

@[simp]
theorem rieszDeriv_equivLp_symm [Nontrivial E] (hp : p ≠ ∞)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (g : Lp F p (volume : Measure E)) :
    ((equivLp F φ hp hs).symm g).rieszDeriv = g := by
  rw [← equivLp_apply hp hs, LinearIsometryEquiv.apply_symm_apply]

/-- **`\dot W^{0,p} = Lᵖ` for `p < ∞`.** At order zero the inverse of the isometry
`\dot W^{0,p} ≃ Lᵖ` is the inclusion of `Lᵖ` into the tempered distributions. -/
@[simp]
theorem toDistr_equivLp_symm_of_orderZero [Nontrivial E] (hp : p ≠ ∞)
    (g : Lp F p (volume : Measure E)) :
    ((equivLp F φ hp (finrank_mul_inv_toReal_pos hp)).symm g).toDistr = g := by
  rw [← toTemperedDistribution_rieszDeriv_eq_toDistr_of_orderZero, rieszDeriv_equivLp_symm]

end TauCeti.HomogeneousSobolevSpace
