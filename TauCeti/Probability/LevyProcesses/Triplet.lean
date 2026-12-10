/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.CharFun

/-!
# The law at time `t` of a Lévy process in law, in triplet form

Let `X` be a Lévy process in law whose law at time `1` has the Lévy–Khintchine triplet `T`, with
exponent `ψ`. Then the characteristic function of `X t` is `exp (t ψ)` for every `t ≥ 0`;
equivalently, the law of `X t` has the triplet `t • T`. This is
`TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog` once the distinguished logarithm
of `exp ∘ ψ` is identified with `ψ`, which holds because `ψ` is continuous and vanishes at `0`
(`TauCeti.distLog_cexp`).

## Main results

* `TauCeti.IsLevyProcessInLaw.charFun_map`: `charFun (P.map (X t)) u = exp (t ψ(u))`.
* `TauCeti.IsLevyProcessInLaw.hasLevyTriplet_map`: the law of `X t` has triplet `t • T`.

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
  -- The distinguished logarithm of `exp ∘ ψ` is `ψ`, since `ψ` is continuous with `ψ 0 = 0`.
  have hL : distLog (charFun (P.map (X 1))) = T.exponent := by
    rw [funext hT.charFun_eq]
    exact distLog_cexp T.continuous_exponent T.exponent_zero
  rw [hX.charFun_map_eq_cexp_mul_distLog, hL]

/-- **The law at time `t`, as a triplet.** If the law of `X 1` has the triplet `T`, then the law
of `X t` has the triplet `t • T`. -/
theorem hasLevyTriplet_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) : HasLevyTriplet (P.map (X t)) (t • T) :=
  hasLevyTriplet_iff.2 fun u ↦ by rw [hX.charFun_map hT, LevyTriplet.exponent_smul]

end TauCeti.IsLevyProcessInLaw
