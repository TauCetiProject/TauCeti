/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.OffspringSum.Donsker
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Examples: the Łukasiewicz path of independent offspring numbers

* For geometric offspring of parameter `½` the variance is `2`, and the path `W` of `n` letters
  divided by `√2 √n` converges to Brownian motion. At time `1`, `W n / (√2 √n)` has the limit law
  `N(0, 1)`: the variance `2` is absorbed by the scale.
* For every critical offspring law with positive finite variance, the path of independent letters
  does not converge to a Brownian bridge: the limit has variance `1` at time `1`, and the bridge has
  variance `0`.
* The means of the weights `p_{1-a}(X a, 0) / p_1(0, 0)` tend to `1`, as they should for a density.
* For `ν = δ₁` the mean is `1`, but the path is almost surely `0` and does not converge to Brownian
  motion, whatever the scale. So the hypothesis that the variance is positive is needed.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.Probability unitInterval
open TauCeti.Examples.GaltonWatsonLocalLimit
open scoped Topology

namespace TauCeti.Examples.OffspringDonsker

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- For geometric offspring of parameter `½`, `W n / (√2 √n)` converges in distribution to a
standard Gaussian variable. -/
example : TendstoInDistribution
    (fun (n : ℕ) (x : Fin n → ℕ) ↦ ((List.ofFn x).lukasiewiczPath n : ℝ) / (√2 * √(n : ℝ))) atTop id
    (fun n ↦ Measure.pi fun _ : Fin n ↦ geometricMeasure half) (gaussianReal 0 1) := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianOnUnit
  have := hQ.isProbabilityMeasure
  have h := (tendstoInDistribution_interpolate_lukasiewiczPath offspringMean_geometricMeasure_half
    (by simp [variance_geometricMeasure_half]) hQ).continuous_comp (continuous_eval_const (1 : I))
  refine h.congr_map (fun n ↦ .of_discrete) aemeasurable_id (.of_forall fun n ↦ ?_) ?_
  · simp [Function.comp_def, variance_geometricMeasure_half]
  · simpa [Function.comp_def] using (hQ.hasLaw_eval 1).map_eq

/-- Without conditioning, the rescaled Łukasiewicz paths do not converge to a Brownian bridge. -/
example (hmean : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {b : Ω → C(I, ℝ)}
    (hb : IsBrownianBridge b P) :
    ¬ TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℕ) ↦ interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ)))
      atTop b (fun n ↦ Measure.pi fun _ : Fin n ↦ ν) P := by
  intro h
  obtain ⟨Q, hQ⟩ := exists_isBrownianOnUnit
  have := hQ.isProbabilityMeasure
  have hlaw := tendstoInDistribution_unique _ h
    (tendstoInDistribution_interpolate_lukasiewiczPath hmean hvar hQ)
  have h1 : Var[fun f : C(I, ℝ) ↦ f 1; P.map b] = 0 := by
    rw [variance_map (ContinuousMap.measurable_eval 1).aemeasurable hb.aemeasurable]
    simpa [Function.comp_def] using hb.variance_eval 1
  rw [hlaw, Measure.map_id'] at h1
  simpa [h1] using (hQ.hasLaw_eval 1).variance_eq

/-- The mean of the weight `p_{1-a}(X a, 0) / p_1(0, 0)` tends to `1`. -/
example (hmean : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {a : I}
    (ha : (a : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ ∫ x, gaussianPDFReal ((interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ))) a)
          (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0 ∂Measure.pi fun _ : Fin n ↦ ν)
      atTop (𝓝 1) := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianBridge
  have := hQ.isProbabilityMeasure
  simpa using tendsto_integral_stopAt_interpolate_lukasiewiczPath_mul hmean hvar hQ ha 1

/-- If every offspring number is `1`, the Łukasiewicz path is almost surely `0`. So it does not
converge in distribution to Brownian motion, whatever the scale `c`. -/
example {B : Ω → C(I, ℝ)} (hB : IsBrownianOnUnit B P) (c : ℕ → ℝ) :
    ¬ TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℕ) ↦ interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / c n)
      atTop B (fun n ↦ Measure.pi fun _ : Fin n ↦ dirac 1) P := by
  intro h
  have hpath (n : ℕ) : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ dirac 1,
      (interpolate n fun j ↦ ((List.ofFn x).lukasiewiczPath j : ℝ) / c n) = 0 := by
    rw [Measure.pi_dirac, ae_dirac_eq]
    ext t
    simp [List.lukasiewiczPath_def]
  have h0 : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℕ) ↦ interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / c n)
      atTop (fun _ : Ω ↦ 0) (fun n ↦ Measure.pi fun _ : Fin n ↦ dirac 1) P :=
    TendstoInDistribution.const_const.congr (fun n ↦ (hpath n).mono fun _ hx ↦ hx.symm) .rfl
  have hid : IdentDistrib B (fun _ ↦ 0) P P :=
    ⟨hB.aemeasurable, aemeasurable_const, tendstoInDistribution_unique _ h h0⟩
  have hB1 : Var[fun ω ↦ B ω 1; P] = 0 :=
    (hid.comp (ContinuousMap.measurable_eval (1 : I))).variance_eq.trans (variance_zero P)
  simpa [hB1] using (hB.hasLaw_eval 1).variance_eq

end TauCeti.Examples.OffspringDonsker
