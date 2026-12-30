/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Affine
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Jump.Summable
import TauCeti.Probability.LevyProcesses.Jump.Poisson

/-!
# Examples: Lévy processes which are the sum of their jumps

The representation of a Lévy process with summable jumps as a drift plus the sum of its jumps, and
the criterion for a Lévy process to be the sum of finitely many jumps on bounded time intervals,
on the Poisson process, for which the drift `r` of the triplet `(r, 0, r δ₁)` is exactly the
compensation of the jump `1`, and on two processes which do not satisfy the criterion, so that it is
not almost sure that they are the sum of finitely many jumps on every bounded time interval: a
Poisson process with an additional drift, and Brownian motion.

The Poisson process vanishes on `[0, t]` with probability `exp (-r t)`. The process `t ↦ t` has no
jumps but does not stay at `0`: its drift is not the compensation of its jumps.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, §§19 and 21.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.SummableJumps

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {r : ℝ≥0}

/-- **The Poisson process.** A Lévy process with the triplet `(r, 0, r δ₁)` has no drift besides the
compensation of its jumps: almost surely it is the sum of its finitely many jumps on every `[0, t]`.
-/
theorem ae_eq_setIntegral_of_poisson (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, levyJumpMeasure X ω (Iic t ×ˢ univ) < ∞ ∧
      X t ω = ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω :=
  (hX.ae_forall_levyJumpMeasure_lt_top_and_eq_setIntegral_iff hT).2
    ⟨by simp, by rw [LevyTriplet.poisson_levyMeasure]; exact measure_lt_top _ _,
      by simp [NNReal.smul_def]⟩

/-- **The Poisson process counts its jumps.** Almost surely, for all `t`, a Lévy process with the
triplet `(r, 0, r δ₁)` is at time `t` the number of its jumps up to time `t`. -/
example (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ univ) := by
  obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
  -- All jumps have size `1`.
  have h1 : (nnvolume.prod (LevyTriplet.poisson r).levyMeasure) (univ ×ˢ {1}ᶜ) = 0 := by
    simp [Measure.prod_prod]
  filter_upwards [ae_eq_setIntegral_of_poisson hX hT, hXN, hN.ae_eq_zero h1] with ω hω hXω hNω t
  have hae : ∀ᵐ p ∂levyJumpMeasure X ω, p.2 = 1 := by
    rw [hXω]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNω] with p hp
    simpa using hp
  rw [(hω t).2, integral_congr_ae (ae_restrict_of_ae hae)]
  simp

/-- **The first jump of a Poisson process** comes after time `t` with probability `exp (-r t)`: this
is the probability that a Lévy process with the triplet `(r, 0, r δ₁)` vanishes on `[0, t]`. -/
example (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r))
    (t : ℝ≥0) : P {ω | ∀ s ≤ t, X s ω = 0} = ENNReal.expNeg (t * r) := by
  rw [hX.measure_forall_eq_zero_eq_expNeg hT (by simp) (by simp [NNReal.smul_def])]
  simp

/-- **A Lévy process without jumps need not stay at `0`.** The process `t ↦ t` has the triplet
`(1, 0, 0)`, so its Lévy measure is zero, but it vanishes on `[0, 1]` with probability `0`, not
`exp 0`. Its drift is not the compensation `0` of its jumps. -/
example [IsProbabilityMeasure P] :
    IsLevyProcess (fun t (_ : Ω) ↦ (1 : ℝ) * (t : ℝ)) P ∧
      HasLevyTriplet (P.map fun _ ↦ (1 : ℝ) * ((1 : ℝ≥0) : ℝ)) (LevyTriplet.gaussian 1 0) ∧
      P {_ω : Ω | ∀ s ≤ (1 : ℝ≥0), (1 : ℝ) * (s : ℝ) = 0} ≠
        ENNReal.expNeg ((1 : ℝ≥0) * (LevyTriplet.gaussian 1 0).levyMeasure univ) := by
  refine ⟨.drift 1, by simp, ?_⟩
  have h : {_ω : Ω | ∀ s ≤ (1 : ℝ≥0), (1 : ℝ) * (s : ℝ) = 0} = ∅ :=
    eq_empty_of_forall_notMem fun _ h ↦ by simpa using h 1 le_rfl
  rw [h]
  simp

/-- **A drift alone.** The process `t ↦ c t` has the triplet `(c, 0, 0)`; the drift in the
representation is `c`, so the integral of the jumps vanishes. -/
example [IsProbabilityMeasure P] (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure (fun t (_ : Ω) ↦ c * (t : ℝ)) ω = 0 := by
  have hX := IsLevyProcess.drift (P := P) c
  filter_upwards [hX.ae_forall_eq_drift_add_setIntegral_levyJumpMeasure
    (T := LevyTriplet.gaussian c 0) (by simp) (by simp) (by simp)] with ω hω t
  simpa using hω t

/-- **An additional drift.** If `X` is a Poisson process of rate `r`, then `X t + t` has the triplet
`(r + 1, 0, r δ₁)`. Its drift is not the compensation `r` of its jumps, so it is not almost surely
the sum of finitely many jumps on every `[0, t]`. -/
example (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) :
    ¬ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, levyJumpMeasure (fun t ω ↦ X t ω + t) ω (Iic t ×ˢ univ) < ∞ ∧
      X t ω + t = ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure (fun t ω ↦ X t ω + t) ω := by
  have hY : IsLevyProcess (fun t ω ↦ X t ω + t) P := by
    simpa [add_comm] using hX.affine 1 1
  have hYT : HasLevyTriplet (P.map fun ω ↦ X 1 ω + (1 : ℝ≥0))
      ((LevyTriplet.poisson r).mapAffine one_ne_zero 1) := by
    have h := hT.map_mul_add one_ne_zero (1 : ℝ)
    rw [Measure.map_map (by fun_prop) (hX.measurable 1)] at h
    simpa [Function.comp_def] using h
  intro h
  have hb := ((hY.ae_forall_levyJumpMeasure_lt_top_and_eq_setIntegral_iff hYT).1 h).2.2
  simp [NNReal.smul_def] at hb

/-- **Brownian motion.** Brownian motion has the triplet `(0, 1, 0)`. Because of the
Gaussian variance, it is not almost surely the sum of finitely many jumps on every `[0, t]`. -/
example (hX : IsLevyProcess X P) (h1 : P.map (X 1) = gaussianReal 0 1) :
    ¬ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, levyJumpMeasure X ω (Iic t ×ˢ univ) < ∞ ∧
      X t ω = ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω := fun h ↦ by
  simpa using ((hX.ae_forall_levyJumpMeasure_lt_top_and_eq_setIntegral_iff
    (hasLevyTriplet_gaussian_iff.2 h1)).1 h).1

end TauCeti.Examples.SummableJumps
