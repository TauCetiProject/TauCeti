/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
public import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Probability.InfinitelyDivisible.HalfLine

/-!
# The Laplace exponent of a Lévy process without negative jumps

Let `X` be a Lévy process in law whose law at time `1` has the triplet `T = (b, σ², ν)`, with `ν`
carried by `[0, ∞)`. Then for all `t, s ≥ 0` the exponential `e^{-s X_t}` is integrable and

`E e^{-s X_t} = exp (t ψ_T(s))`, that is, `ψ_{X_t}(s) = t ψ_T(s)`,

where `ψ_T` is the Laplace exponent `TauCeti.tripletLogLaplace` of the triplet. This is the law at
time `t` having the triplet `t • T`, combined with the Laplace transform of a law without negative
jumps (`TauCeti.HasLevyTriplet.mgf_id_neg`). For a spectrally positive Lévy process, `ψ_T` is the
Laplace exponent `ψ` on which its fluctuation theory rests.

If `X 1 ≥ 0` almost surely, then `σ² = 0` and `ν` is carried by `[0, ∞)` and integrates
`min 1 x`, by the characterisation of the laws on `[0, ∞)` through their triplets
(`TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero_iff`).
Then `ψ_T(s) = -Φ_T(s)`, where `Φ_T(s) = (b - ∫_{(0, 1]} x dν) s + ∫ (1 - e^{-s x}) dν(x)` is the
subordinator Laplace exponent `TauCeti.laplaceExponent`, and

`E e^{-s X_t} = exp (-t Φ_T(s))`.

The hypothesis `X 1 ≥ 0` cannot be dropped: Brownian motion has the triplet `(0, 1, 0)`, for which
`Φ_T = 0`, while `E e^{-s B_t} = e^{s² t / 2}`. Nor can `s ≥ 0`: if `X 1` is exponential of mean
`1`, then `e^{2 X 1}` is not integrable, so at `s = -2`, `t = 1` the left side is the Bochner
integral `0`, while the right side is positive.

## Main results

* `TauCeti.IsLevyProcessInLaw.integrable_exp_neg_mul`: `e^{-s X_t}` is integrable.
* `TauCeti.IsLevyProcessInLaw.mgf_neg`: `E e^{-s X_t} = exp (t ψ_T(s))`.
* `TauCeti.IsLevyProcessInLaw.logLaplace_map`: `ψ_{X_t}(s) = t ψ_T(s)`.
* `TauCeti.IsLevyProcessInLaw.integral_exp_neg`: if `X 1 ≥ 0` almost surely, then
  `E e^{-s X_t} = exp (-t Φ_T(s))`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  §8.1, (8.1), p. 231 (for the dual process `-X`).
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 24.11.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, §1.1, p. 19.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

variable {T : LevyTriplet} {s : ℝ}

/-- If the law of `X 1` has a triplet whose Lévy measure is carried by `[0, ∞)`, then
`e^{-s X_t}` is integrable for all `t, s ≥ 0`. -/
theorem integrable_exp_neg_mul (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (t : ℝ≥0)
    (hs : 0 ≤ s) : Integrable (fun ω ↦ Real.exp (-s * X t ω)) P :=
  (integrable_map_measure (by fun_prop) (hX.aemeasurable t)).1
    ((hX.hasLevyTriplet_map hT t).integrable_exp_neg_mul (Measure.ae_smul_measure hν t) hs)

/-- **The Laplace transform at time `t`.** If the law of `X 1` has a triplet `T` whose Lévy
measure is carried by `[0, ∞)`, then `E e^{-s X_t} = exp (t ψ_T(s))` for all `t, s ≥ 0`. -/
theorem mgf_neg (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (t : ℝ≥0) (hs : 0 ≤ s) :
    mgf (X t) P (-s) = Real.exp (t * tripletLogLaplace T s) := by
  rw [← mgf_id_map (hX.aemeasurable t),
    (hX.hasLevyTriplet_map hT t).mgf_id_neg (Measure.ae_smul_measure hν t) hs,
    tripletLogLaplace_smul]

/-- **The Laplace exponent at time `t`.** If the law of `X 1` has a triplet `T` whose Lévy
measure is carried by `[0, ∞)`, then the law of `X t` has Laplace exponent `t ψ_T` on `[0, ∞)`. -/
theorem logLaplace_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (t : ℝ≥0) (hs : 0 ≤ s) :
    logLaplace (P.map (X t)) s = t * tripletLogLaplace T s := by
  rw [(hX.hasLevyTriplet_map hT t).logLaplace_eq (Measure.ae_smul_measure hν t) hs,
    tripletLogLaplace_smul]

/-- **The Laplace transform of a subordinator** (Sato, Theorem 24.11). If `X 1 ≥ 0` almost surely
and the law of `X 1` has the triplet `T`, then for all `t, s ≥ 0`,
`E e^{-s X_t} = exp (-t Φ_T(s))`, where `Φ_T` is the subordinator Laplace exponent
`TauCeti.laplaceExponent`. -/
theorem integral_exp_neg (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (h1 : ∀ᵐ ω ∂P, 0 ≤ X 1 ω) (t : ℝ≥0) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * X t ω) ∂P = Real.exp (-(t * laplaceExponent T s)) := by
  -- The law of `X 1` does not charge `(-∞, 0)`, so `σ² = 0` and `ν` is carried by `[0, ∞)` and
  -- integrates `min 1 x`.
  obtain ⟨hσ, hν, hint, -⟩ := hT.measure_Iio_zero_eq_zero_iff.1 <| by
    rw [Measure.map_apply (hX.measurable 1) measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    exact h1.mono fun _ h ↦ by simpa using h
  have h := hX.mgf_neg hT hν t hs
  rwa [tripletLogLaplace_eq_of_integrable_min_one hν hint hs, hσ, NNReal.coe_zero, zero_mul,
    zero_div, zero_sub, mul_neg, mgf] at h

end TauCeti.IsLevyProcessInLaw
