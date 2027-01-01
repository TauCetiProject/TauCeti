/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FokkerPlanck.Entropy.Dissipation
public import TauCeti.Probability.Concentration.Poincare.RelativeEntropy

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Probability.Concentration.Poincare.BakryEmery

/-!
# Decay of the relative entropy along classical Fokker–Planck flows

Let `π = gibbsMeasure V` be the Gibbs law of a differentiable potential `V` and let `h` be a
classical Fokker–Planck flow on a time interval `I` (`TauCeti.IsClassicalFokkerPlanckFlow`), so
that `h t` is the density against `π` of the law at time `t`. The entropy dissipation identity
`d/dt KL(h t π ‖ π) = -I(h t π ‖ π)` (`TauCeti.hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow`)
has these consequences.

* The relative entropy `t ↦ KL(h t π ‖ π)` is nonincreasing on `I`, since the relative Fisher
  information is nonnegative.
* If `π` satisfies the logarithmic Sobolev inequality with constant `C`, then the relative
  entropy decays exponentially at rate `2 / C`:

  `KL(h t π ‖ π) ≤ exp (-(2 / C) (t - s)) KL(h s π ‖ π)` for `s ≤ t` in `I`.

  The logarithmic Sobolev inequality in divergence form
  (`MeasureTheory.Measure.LogSobolevInequality.klDiv_withDensity_le_relativeFisherInformation`)
  applies to the positive `C²` densities `h t` and gives `KL ≤ (C / 2) I`, so the entropy `F`
  satisfies `F' = -I ≤ -(2 / C) F`, and Grönwall's inequality concludes. For `C ≤ 0` the
  divergence form forces `KL(h t π ‖ π) = 0`, and the bound holds trivially.
* If `V` is `κ`-strongly convex with `κ > 0`, then `C = κ⁻¹` is admissible by the Bakry–Émery
  criterion (`StrongConvexOn.logSobolevInequality_gibbsMeasure`), and the relative entropy decays
  at rate `2 κ`.

The rate is sharp. The Gibbs law `N(0, κ⁻¹ I)` of the quadratic potential `V x = (κ / 2) ‖x‖²`
satisfies the logarithmic Sobolev inequality with constant `1 / κ`, and along its Gaussian
translate flow (`TauCeti.isClassicalFokkerPlanckFlow_gaussianTranslate`) the relative entropy
`κ ‖e^{-κ t} a‖² / 2` decays exactly at rate `2 κ`.

## Main results

* `TauCeti.IsClassicalFokkerPlanckFlow.antitoneOn_klDiv`: the relative entropy is nonincreasing
  along a classical Fokker–Planck flow on an interval.
* `TauCeti.IsClassicalFokkerPlanckFlow.klDiv_le_exp_mul_klDiv`: exponential decay of the relative
  entropy at rate `2 / C` when the Gibbs law satisfies the logarithmic Sobolev inequality with
  constant `C`.
* `TauCeti.IsClassicalFokkerPlanckFlow.klDiv_le_exp_mul_klDiv_of_strongConvexOn`: exponential decay
  of the relative entropy at rate `2 κ` for a `κ`-strongly convex potential, `κ > 0`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 3.20, pp. 63–64.
-/

public section

open InformationTheory MeasureTheory Set

namespace TauCeti.IsClassicalFokkerPlanckFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {h : ℝ → E → ℝ} {I : Set ℝ}

/-- The real-valued relative entropy is continuous on the time domain of a classical
Fokker–Planck flow, being differentiable there. -/
private theorem continuousOn_toReal_klDiv (hV : Differentiable ℝ V)
    (hh : IsClassicalFokkerPlanckFlow V h I) :
    ContinuousOn (fun t ↦ (klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x))
      (gibbsMeasure V)).toReal) I := fun _ ht ↦
  (hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow hV hh ht).continuousAt.continuousWithinAt

/-- **The relative entropy is nonincreasing along a classical Fokker–Planck flow.** If `V` is
differentiable and `h` is a classical Fokker–Planck flow on an interval `I`, then
`t ↦ KL(h t π ‖ π)` is antitone on `I`, where `π = gibbsMeasure V`. -/
theorem antitoneOn_klDiv (hV : Differentiable ℝ V) (hh : IsClassicalFokkerPlanckFlow V h I)
    (hI : I.OrdConnected) :
    AntitoneOn (fun t ↦ klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x))
      (gibbsMeasure V)) I := by
  have hF : AntitoneOn (fun t ↦ (klDiv ((gibbsMeasure V).withDensity
      fun x ↦ ENNReal.ofReal (h t x)) (gibbsMeasure V)).toReal) I := by
    refine antitoneOn_of_deriv_nonpos hI.convex (continuousOn_toReal_klDiv hV hh) ?_ ?_ <;>
      rw [hh.isOpen.interior_eq]
    · exact fun t ht ↦
        (hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow hV hh ht).differentiableAt
          |>.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow hV hh ht).deriv, neg_nonpos]
      exact ENNReal.toReal_nonneg
  exact fun s hs t ht hst ↦
    (ENNReal.toReal_le_toReal (hh.klDiv_ne_top ht) (hh.klDiv_ne_top hs)).1 (hF hs ht hst)

/-- **Exponential decay of the relative entropy along a classical Fokker–Planck flow.** Let `V`
be differentiable, let `h` be a classical Fokker–Planck flow on an interval `I`, and suppose that
`π = gibbsMeasure V` satisfies the logarithmic Sobolev inequality with constant `C`. Then for
`s ≤ t` in `I`,

`KL(h t π ‖ π) ≤ exp (-(2 / C) (t - s)) KL(h s π ‖ π)`.

For `C ≤ 0` the logarithmic Sobolev inequality forces `KL(h t π ‖ π) = 0`, so no sign condition on
`C` is needed. -/
theorem klDiv_le_exp_mul_klDiv (hV : Differentiable ℝ V) (hh : IsClassicalFokkerPlanckFlow V h I)
    (hI : I.OrdConnected) {C : ℝ} (hC : (gibbsMeasure V).LogSobolevInequality C) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x)) (gibbsMeasure V) ≤
      ENNReal.ofReal (Real.exp (-(2 / C) * (t - s))) *
        klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h s x)) (gibbsMeasure V) := by
  have := hh.isProbabilityMeasure_gibbsMeasure ⟨s, hs⟩
  set F : ℝ → ℝ := fun u ↦ (klDiv ((gibbsMeasure V).withDensity
    fun x ↦ ENNReal.ofReal (h u x)) (gibbsMeasure V)).toReal
  set Fi : ℝ → ℝ := fun u ↦ ((gibbsMeasure V).relativeFisherInformation (h u)).toReal
  -- The divergence form of the logarithmic Sobolev inequality at each time of the flow.
  have hLSI {u : ℝ} (hu : u ∈ I) :=
    hC.klDiv_withDensity_le_relativeFisherInformation ((hh.contDiff_space hu).of_le (by norm_num))
      (hh.pos u hu) (hh.integral_eq_one u hu)
  rcases le_or_gt C 0 with hC0 | hC0
  · -- For `C ≤ 0` the relative entropy at time `t` vanishes.
    refine (hLSI ht).trans (le_of_eq_of_le ?_ zero_le)
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hC0 zero_le_two), zero_mul]
  -- `F u ≤ (C / 2) Fi u`, so `F' = -Fi ≤ -(2 / C) F`.
  have hbound {u : ℝ} (hu : u ∈ I) : -Fi u ≤ -(2 / C) * F u + 0 := by
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hh.relativeFisherInformation_ne_top hu))
      (hLSI hu)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
    have : 2 / C * F u ≤ Fi u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
      linarith only [hle]
    linarith only [this]
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := F) (f' := fun u ↦ -Fi u)
    ((continuousOn_toReal_klDiv hV hh).mono hsub)
    (fun u hu r hr ↦ by
      simpa only [slope, vsub_eq_sub, smul_eq_mul] using
        (hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow hV hh
          (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (fun u hu ↦ hbound (hsub (Ico_subset_Icc_self hu))) t ⟨hst, le_rfl⟩
  rw [gronwallBound_ε0] at hgr
  rw [← ENNReal.ofReal_toReal (hh.klDiv_ne_top ht), ← ENNReal.ofReal_toReal (hh.klDiv_ne_top hs),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (hgr.trans_eq (mul_comm _ _))

/-- **Exponential decay of the relative entropy for a strongly convex potential.** Let `V` be
differentiable and `κ`-strongly convex with `κ > 0`, and let `h` be a classical Fokker–Planck flow
on an interval `I`. Then for `s ≤ t` in `I`,

`KL(h t π ‖ π) ≤ exp (-2 κ (t - s)) KL(h s π ‖ π)`,

where `π = gibbsMeasure V`. -/
theorem klDiv_le_exp_mul_klDiv_of_strongConvexOn (hV : Differentiable ℝ V)
    (hh : IsClassicalFokkerPlanckFlow V h I) (hI : I.OrdConnected) {κ : ℝ} (hκ : 0 < κ)
    (hVκ : StrongConvexOn univ κ V) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x)) (gibbsMeasure V) ≤
      ENNReal.ofReal (Real.exp (-2 * κ * (t - s))) *
        klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h s x)) (gibbsMeasure V) := by
  simpa only [div_inv_eq_mul, neg_mul] using
    hh.klDiv_le_exp_mul_klDiv hV hI (hVκ.logSobolevInequality_gibbsMeasure hκ) hs ht hst

end TauCeti.IsClassicalFokkerPlanckFlow
