/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.CharFun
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
* `TauCeti.IsLevyProcessInLaw.isInfinitelyDivisible_map`: the law of `X t` is infinitely divisible.
* `TauCeti.IsLevyProcessInLaw.exists_hasLevyTriplet`: the law of `X 1` has a triplet.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
* A. Papapantoleon, *An introduction to Lévy processes with applications in finance*, lecture
  notes, 2008, Theorem 4.9.
-/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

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
