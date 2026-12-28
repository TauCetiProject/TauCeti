/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Process.PathLaw.InitialLaw
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Brownian motion with a random starting point

Let `μ` be the law of a Brownian path in a finite-dimensional inner-product space `V` with its Borel
σ-algebra, started at zero, and let `r` be a probability law on `V`. Then `μ.startKernel ∘ₘ r` is
the law of a Brownian path whose starting point has law `r`. Scaling this path by `√ε` about its
starting point keeps the starting point and turns the covariance `(t - s) Id` of the increments into
`ε (t - s) Id`.

We characterise the law of the scaled path, observed at times `φ t` for a continuous nondecreasing
`φ` with `φ ⊥ = 0` on a linearly ordered, second-countable, locally compact time set. It is the only
law on paths with initial law `r` for which the increments are independent of the starting point and
of each other, and the increment from `s` to `t` is centred Gaussian with covariance
`ε (φ t - φ s) Id`. With `φ = id` this is the law on the half-line, and with the inclusion of
`[0, T]` the law on a finite time interval.

## Main results

* `TauCeti.Probability.IsPreBrownian.eq_map_scaleFrom_startKernel_comp_iff`: the characterisation
  for paths in `V`.
* `TauCeti.eq_map_scaleFrom_startKernel_wienerMeasure_iff`: the characterisation for real paths and
  `TauCeti.wienerMeasure`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §2.5.A.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsPreBrownian

variable {S V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [LinearOrder S] [OrderBot S] [TopologicalSpace S]
  [SecondCountableTopology S] [LocallyCompactSpace S]

/-- Let `μ` be the law of a Brownian path in `V`, with its Borel σ-algebra, started at zero, `r` a
probability law on `V`, and `φ` a continuous nondecreasing change of time with `φ ⊥ = 0` on a
linearly ordered, second-countable, locally compact time set. A measure `ν` on paths is the law of
the Brownian path with initial law `r`, observed at the times `φ t` and scaled by `√ε` about its
starting point, if and only if under `ν` the starting point has law `r` and is independent of the
centred path, the increments are independent, and the increment from `s` to `t` is distributed as
`√(ε (φ t - φ s))` times a standard Gaussian vector. -/
theorem eq_map_scaleFrom_startKernel_comp_iff {μ : Measure C(ℝ≥0, V)}
    (hμ : IsPreBrownian (fun t ω ↦ ω t) μ) {φ : C(S, ℝ≥0)} (hφ : Monotone φ) (h0 : φ ⊥ = 0)
    (ε : ℝ≥0) {r : Measure V} [IsProbabilityMeasure r] {ν : Measure C(S, V)} :
    ν = (μ.startKernel ∘ₘ r).map (fun ω ↦ .scaleFrom ℝ ⊥ √(ε : ℝ) (ω.comp φ)) ↔
      HasLaw (fun ω ↦ ω ⊥) r ν ∧
      IndepFun (fun ω ↦ ω ⊥) (fun ω ↦ ω - .const S (ω ⊥)) ν ∧
      HasIndepIncrements (fun t (ω : C(S, V)) ↦ ω t) ν ∧
      ∀ s t, s ≤ t → HasLaw (fun ω ↦ ω t - ω s)
        ((stdGaussian V).map (√(ε * (φ t - φ s) : ℝ≥0) • ·)) ν := by
  have := hμ.isProbabilityMeasure
  set G : C(ℝ≥0, V) → C(S, V) := fun ω ↦ .scaleFrom ℝ ⊥ √(ε : ℝ) (ω.comp φ)
  have hG : Measurable G :=
    ((ContinuousMap.scaleFrom ℝ ⊥ _).continuous.comp φ.continuous_precomp).measurable
  have hG0 : ∀ᵐ ω ∂μ, ∀ t, G ω t = √(ε : ℝ) • ω (φ t) := by
    filter_upwards [hμ.eval_zero_ae_eq_zero] with ω hω t
    simp [G, h0, hω]
  have hbot : ∀ᵐ ω ∂μ.map G, ω ⊥ = 0 := by
    rw [ae_map_iff hG.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval ⊥) measurable_const)]
    filter_upwards [hG0, hμ.eval_zero_ae_eq_zero] with ω hω hω0
    simp [hω, h0, hω0]
  have hind : HasIndepIncrements (fun t (ω : C(S, V)) ↦ ω t) (μ.map G) :=
    (((hμ.hasIndepIncrements.comp_monotone hφ).smul √(ε : ℝ)).congr
      fun t ↦ hG0.mono fun ω hω ↦ (hω t).symm).of_identDistrib
      (((hasLaw_map hG.aemeasurable).identDistrib HasLaw.id).comp ContinuousMap.measurable_coeFun)
  rw [Measure.map_comp _ _ hG, Measure.map_startKernel hG fun x ω ↦
      ContinuousMap.scaleFrom_const_add ⊥ √(ε : ℝ) x (ω.comp φ),
    Measure.eq_startKernel_comp_iff_hasIndepIncrements hbot hind]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₃_congr fun s t hst ↦ Iff.of_eq (congrArg (HasLaw _ · ν) ?_)
  -- The increments of the scaled path are `√ε` times those of `ω`.
  have hsm (c : ℝ) : Measurable (c • · : V → V) := measurable_const_smul c
  have hl := ((hasLaw_map (hsm √(ε : ℝ)).aemeasurable).comp (hμ.hasLaw_sub_of_le (hφ hst))).map_eq
  rw [Measure.map_map (hsm _) (hsm _)] at hl
  rw [Measure.map_map (by fun_prop) hG]
  simpa [G, Function.comp_def, smul_smul, smul_sub] using hl

end TauCeti.Probability.IsPreBrownian

namespace TauCeti

variable {S : Type*} [LinearOrder S] [OrderBot S] [TopologicalSpace S]
  [SecondCountableTopology S] [LocallyCompactSpace S]

/-- Let `r` be a probability law on `ℝ` and `φ` a continuous nondecreasing change of time with
`φ ⊥ = 0` on a linearly ordered, second-countable, locally compact time set. A measure `ν` on real
paths is the law of the Brownian path with initial law `r`, observed at the times `φ t` and scaled
by `√ε` about its starting point, if and only if under `ν` the starting point has law `r` and is
independent of the centred path, the increments are independent, and the increment from `s` to `t`
is centred Gaussian of variance `ε (φ t - φ s)`. -/
theorem eq_map_scaleFrom_startKernel_wienerMeasure_iff {φ : C(S, ℝ≥0)} (hφ : Monotone φ)
    (h0 : φ ⊥ = 0) (ε : ℝ≥0) {r : Measure ℝ} [IsProbabilityMeasure r] {ν : Measure C(S, ℝ)} :
    ν = (wienerMeasure.startKernel ∘ₘ r).map
        (fun ω ↦ .scaleFrom ℝ ⊥ √(ε : ℝ) (ω.comp φ)) ↔
      HasLaw (fun ω ↦ ω ⊥) r ν ∧
      IndepFun (fun ω ↦ ω ⊥) (fun ω ↦ ω - .const S (ω ⊥)) ν ∧
      HasIndepIncrements (fun t (ω : C(S, ℝ)) ↦ ω t) ν ∧
      ∀ s t, s ≤ t → HasLaw (fun ω ↦ ω t - ω s) (gaussianReal 0 (ε * (φ t - φ s))) ν := by
  simpa only [Probability.map_sqrt_smul_stdGaussian_real] using
    (Probability.isPreBrownian_real_iff.2
      isPreBrownianReal_eval_wienerMeasure).eq_map_scaleFrom_startKernel_comp_iff hφ h0 ε

end TauCeti
