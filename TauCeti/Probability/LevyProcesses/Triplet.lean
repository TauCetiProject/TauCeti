/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Representation
import TauCeti.Probability.InfinitelyDivisible.Uniqueness

/-!
# The law at time `t` of a Lévy process in law, in triplet form

Let `X` be a Lévy process in law whose law at time `1` has the Lévy–Khintchine triplet `T`, with
exponent `ψ`. Then the characteristic function of `X t` is `exp (t ψ)` for every `t ≥ 0`;
equivalently, the law of `X t` has the triplet `t • T`. This is
`TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog` once the distinguished logarithm
of `exp ∘ ψ` is identified with `ψ`, which holds because `ψ` is continuous and vanishes at `0`
(`TauCeti.distLog_cexp`).

Such a triplet always exists: `X t` is the sum of `n` independent increments with the law of
`X (t / n)`, so its law is infinitely divisible, and the Lévy–Khintchine representation applies.

## Main results

* `TauCeti.IsLevyProcessInLaw.charFun_map`: `charFun (P.map (X t)) u = exp (t ψ(u))`.
* `TauCeti.IsLevyProcessInLaw.hasLevyTriplet_map`: the law of `X t` has triplet `t • T`.
* `TauCeti.IsLevyProcessInLaw.map_eq_gaussianReal_conv_compoundPoissonMeasure`: for finite jump
  intensity, the law of `X t` is a Gaussian law convolved with a compound Poisson law.
* `TauCeti.IsLevyProcessInLaw.isInfinitelyDivisible_map`: the law of `X t` is infinitely divisible.
* `TauCeti.IsLevyProcessInLaw.exists_hasLevyTriplet`: the law of `X 1` has a triplet.

The finite-intensity formula uses `TauCeti.hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure`
for the scaled triplet.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
* A. Papapantoleon, *An introduction to Lévy processes with applications in finance*, lecture
  notes, 2008, Theorem 4.9.
-/

public section

open MeasureTheory ProbabilityTheory Complex Set TauCeti.Probability
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

variable {T : LevyTriplet}

/-- **The law at time `t`.** If the law of `X 1` has the Lévy–Khintchine triplet `T`, with
exponent `ψ`, then the characteristic function of `X t` is `exp (t ψ)`. -/
theorem charFun_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) (u : ℝ) : charFun (P.map (X t)) u = cexp (t * T.exponent u) := by
  rw [hX.charFun_map_eq_cexp_mul_distLog, hT.distLog_charFun]

/-- **The law at time `t`, as a triplet.** If the law of `X 1` has the triplet `T`, then the law
of `X t` has the triplet `t • T`. -/
theorem hasLevyTriplet_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) : HasLevyTriplet (P.map (X t)) (t • T) :=
  hasLevyTriplet_iff.2 fun u ↦ by rw [hX.charFun_map hT, LevyTriplet.exponent_smul]

/-- With finite jump intensity, the marginal at time `t` is a Gaussian law, with mean
`t` times the uncompensated drift and variance `t * T.gaussVar`, convolved with a compound
Poisson law of rate `t * T.levyMeasure univ`. The jump law is the normalized Lévy measure
at every time. At `t = 0` both factors reduce to the point mass at zero. -/
theorem map_eq_gaussianReal_conv_compoundPoissonMeasure (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) [IsFiniteMeasure T.levyMeasure] (t : ℝ≥0) :
    P.map (X t) =
      gaussianReal (t * (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure)) (t * T.gaussVar) ∗
        compoundPoissonMeasure (t * (T.levyMeasure univ).toNNReal)
          (cond T.levyMeasure univ) := by
  have : IsFiniteMeasure (t • T).levyMeasure := by
    rw [LevyTriplet.smul_levyMeasure]
    infer_instance
  have h := (hX.hasLevyTriplet_map hT t).measure_eq
    (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure (t • T))
  simp only [LevyTriplet.smul_gaussVar, LevyTriplet.smul_drift, LevyTriplet.smul_levyMeasure,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub,
    Measure.coe_nnreal_smul_apply, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at h
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h
  · rw [← Measure.coe_nnreal_smul, cond_smul (ENNReal.coe_ne_zero.2 ht) ENNReal.coe_ne_top] at h
    exact h

/-- **The laws of a Lévy process are infinitely divisible.** For `n ≥ 1`, the law of `X (t / n)`
is an `n`-th root of the law of `X t`. -/
theorem isInfinitelyDivisible_map (hX : IsLevyProcessInLaw X P) (t : ℝ≥0) :
    IsInfinitelyDivisible (P.map (X t)) := by
  have := hX.isProbabilityMeasure
  have hprob (s : ℝ≥0) : IsProbabilityMeasure (P.map (X s)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.aemeasurable s)).2 ‹_›
  refine isInfinitelyDivisible_of_forall_iidSumLaw_eq (ν := fun n ↦ P.map (X (t / n)))
    fun n hn ↦ Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_iidSumLaw, ← Pi.pow_apply, ← hX.charFun_map_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

/-- **Every Lévy process has a triplet.** The law of `X 1` has a Lévy–Khintchine triplet. -/
theorem exists_hasLevyTriplet (hX : IsLevyProcessInLaw X P) :
    ∃ T : LevyTriplet, HasLevyTriplet (P.map (X 1)) T :=
  (hX.isInfinitelyDivisible_map 1).exists_hasLevyTriplet

end TauCeti.IsLevyProcessInLaw
