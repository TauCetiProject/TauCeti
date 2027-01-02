/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Subordinator
import TauCeti.Probability.BrownianMotion.LogLaplace
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Brownian
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.FirstPassage
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LogLaplace
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Examples: the first-passage subordinator of a spectrally positive Lévy process

Instances of `TauCeti.IsSpectrallyPositive.isLevyProcess_firstPassageBelow` and
`TauCeti.IsSpectrallyPositive.laplaceExponent_firstPassageBelow`. Here `T_a` is the first-passage
time strictly below `-a`, and `Φ` is the right inverse of the Laplace exponent of the process.

* For the drift `-c t` with `c > 0`, `T_a = a / c` is the drift with triplet `(1 / c, 0, 0)`, whose
  Laplace exponent `q / c` is `Φ(q)`.
* For `√2 B`, with `B` a Brownian motion, `(T_a)` is a subordinator with Laplace exponent `√q`.
* If the Laplace exponent is negative at some `s > 0`, that is, if `Φ(0) > 0`, then
  `T_1 < ∞ = T_2` with positive probability. The real values of `T_a`, which are `0` where
  `T_a = ∞`, are then not almost surely nondecreasing in `a`. So the condition `Φ(0) = 0` cannot be
  omitted. This is the case for `N t - c t`, with `N` a Poisson process of rate `r > c > 0`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Cadlag
open scoped NNReal

namespace TauCeti.Examples.SpectrallyPositive

variable {Q : Measure (Cadlag ℝ)}

/-- **A negative drift.** If under the probability measure `Q` almost every path is `t ↦ -c t`, with
`c > 0`, then the coordinate process is spectrally positive, and almost surely `T_a = a / c` for all
`a ≥ 0`. The time `T_1` has the triplet `(1 / c, 0, 0)`, so that the Laplace exponent `q / c` of
this triplet is `Φ(q)` for `q ≥ 0`. -/
example [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 < c)
    (hx : ∀ᵐ x ∂Q, ∀ t : ℝ≥0, x t = -c * t) :
    IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q ∧
      (∀ᵐ x ∂Q, ∀ a, 0 ≤ a → (firstPassageBelow a x).toReal = a / c) ∧
      HasLevyTriplet (Q.map fun x ↦ (firstPassageBelow 1 x).toReal) (.gaussian (1 / c) 0) ∧
      ∀ q, 0 ≤ q → logLaplaceRightInv (Q.map fun x ↦ x 1) q = q / c := by
  have hlevy : IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q :=
    ⟨(IsLevyProcess.drift (-c)).toIsLevyProcessInLaw.congr measurable_eval
      fun t ↦ hx.mono fun x h ↦ (h t).symm, .of_forall fun x ↦ x.isCadlag⟩
  have hT1 : HasLevyTriplet (Q.map fun x ↦ x 1) (.gaussian (-c) 0) := by
    rw [Measure.map_congr (hx.mono fun x h ↦ h 1)]
    simp
  have hQ := (isSpectrallyPositive_iff hlevy hT1).2 (by simp [hc])
  have hT : ∀ᵐ x ∂Q, ∀ a, firstPassageBelow a x = ENNReal.ofReal (a / c) :=
    hx.mono fun x h a ↦ firstPassageBelow_eq_ofReal_div_of_forall_eq_neg_mul hc h
  have h0 := hQ.ae_forall_firstPassageBelow_ne_top_iff.1 <|
    hT.mono fun x h a ↦ h a ▸ ENNReal.ofReal_ne_top
  have hreal : ∀ᵐ x ∂Q, ∀ a, 0 ≤ a → (firstPassageBelow a x).toReal = a / c :=
    hT.mono fun x h a ha ↦ by rw [h, ENNReal.toReal_ofReal (div_nonneg ha hc.le)]
  have htrip : HasLevyTriplet (Q.map fun x ↦ (firstPassageBelow 1 x).toReal)
      (.gaussian (1 / c) 0) := by
    rw [Measure.map_congr (hreal.mono fun x h ↦ h 1 zero_le_one)]
    simp
  refine ⟨hQ, hreal, htrip, fun q hq ↦ ?_⟩
  rw [← hQ.laplaceExponent_firstPassageBelow h0 htrip hq]
  simp [laplaceExponent_apply, div_eq_inv_mul]

/-- **Brownian motion with variance `2 t`.** Let the coordinate process be `√2 B` for a Brownian
motion `B`. Then `(T_a)` is a Lévy process with almost surely nondecreasing paths, and its Laplace
exponent is `√q` for `q ≥ 0`. -/
example (hB : IsBrownianReal (fun t (x : Cadlag ℝ) ↦ x t / √2) Q) {T : LevyTriplet}
    (hT : HasLevyTriplet (Q.map fun x ↦ (firstPassageBelow 1 x).toReal) T) :
    IsLevyProcess (fun (a : ℝ≥0) (x : Cadlag ℝ) ↦ (firstPassageBelow a x).toReal) Q ∧
      (∀ᵐ x ∂Q, Monotone fun a : ℝ≥0 ↦ (firstPassageBelow a x).toReal) ∧
      ∀ q, 0 ≤ q → laplaceExponent T q = √q := by
  have h2 (y : ℝ) : √2 * (y / √2) = y := mul_div_cancel₀ y (by positivity)
  have hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q := by
    simpa [h2] using hB.isSpectrallyPositive_affine
      (fun t ↦ (measurable_eval t).div_const _) 0 (σ := √2) (by positivity)
  have hΦ (q : ℝ) : logLaplaceRightInv (Q.map fun x ↦ x 1) q = √q := by
    simpa [h2] using hB.toIsPreBrownianReal.logLaplaceRightInv_map_const_mul √2 q
  have h0 : logLaplaceRightInv (Q.map fun x ↦ x 1) 0 = 0 := by rw [hΦ, Real.sqrt_zero]
  obtain ⟨hlevy, hmono⟩ := hQ.isLevyProcess_firstPassageBelow h0
  exact ⟨hlevy, hmono, fun q hq ↦ (hQ.laplaceExponent_firstPassageBelow h0 hT hq).trans (hΦ q)⟩

/-- **The condition `Φ(0) = 0`.** If the Laplace exponent of a spectrally positive Lévy process is
negative at some `s > 0`, then the real values of its first-passage times `T_a`, which are `0` where
`T_a = ∞`, are not almost surely nondecreasing in `a ≥ 0`. -/
example (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    (hψ : ∃ s, 0 < s ∧ logLaplace (Q.map fun x ↦ x 1) s < 0) :
    ¬ ∀ᵐ x ∂Q, Monotone fun a : ℝ≥0 ↦ (firstPassageBelow a x).toReal := by
  intro hmono
  have hΦ := hQ.logLaplaceRightInv_spec.2.2.2.2.2 hψ
  -- Otherwise almost every path which passes below `-1` passes below `-2`, since `T_1 > 0`.
  have hle : Q {x | firstPassageBelow 1 x ≠ ⊤} ≤ Q {x | firstPassageBelow 2 x ≠ ⊤} := by
    refine measure_mono_ae ?_
    filter_upwards [hmono, hQ.isLevyProcess.ae_eval_zero] with x hx h0 (h1 : _ ≠ ⊤) h2
    have h12 := hx (one_le_two : (1 : ℝ≥0) ≤ 2)
    have hpos : firstPassageBelow 1 x ≠ 0 :=
      firstPassageBelow_ne_zero_of_lt_apply_zero (by simp [h0])
    simp only [NNReal.coe_one, NNReal.coe_ofNat, h2, ENNReal.toReal_top] at h12
    exact (ENNReal.toReal_pos hpos h1).not_ge h12
  rw [hQ.measure_firstPassageBelow_ne_top zero_le_one,
    hQ.measure_firstPassageBelow_ne_top zero_le_two,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at hle
  linarith

end TauCeti.Examples.SpectrallyPositive
