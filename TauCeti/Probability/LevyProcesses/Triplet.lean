/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The law at time `t` of a Lévy process in law, in triplet form

Let `X` be a Lévy process in law whose law at time `1` has the Lévy–Khintchine triplet `T`, with
exponent `ψ`. Then the characteristic function of `X t` is `exp (t ψ)` for every `t ≥ 0`;
equivalently, the law of `X t` has the triplet `t • T`. This is
`TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog` once the distinguished logarithm
of `exp ∘ ψ` is identified with `ψ`, which holds because `ψ` is continuous and vanishes at `0`
(`TauCeti.distLog_cexp`).

For the Gaussian triplet `(b, σ², 0)` and the Poisson triplet `(r, 0, r δ₁)` this identifies the
law at time `t`: `N(t b, t σ²)`, and the Poisson law of mean `t r`. Brownian motion with drift `b`
and variance `σ²` has the triplet `(b, σ², 0)`.

## Main results

* `TauCeti.IsLevyProcessInLaw.charFun_map`: `charFun (P.map (X t)) u = exp (t ψ(u))`.
* `TauCeti.IsLevyProcessInLaw.hasLevyTriplet_map`: the law of `X t` has triplet `t • T`.
* `TauCeti.IsLevyProcessInLaw.map_eval_eq_gaussianReal`: if `X 1` has law `N(b, σ²)`, then `X t`
  has law `N(t b, t σ²)`.
* `TauCeti.IsLevyProcessInLaw.map_eval_eq_poissonMeasure`: if `X 1` has the Poisson law of mean
  `r`, then `X t` has the Poisson law of mean `t r`.
* `ProbabilityTheory.IsPreBrownianReal.hasLevyTriplet_map_const_add_const_mul`: Brownian motion
  with drift `b` and variance `σ²`, `t ↦ b t + σ B t`, has the triplet `(b, σ², 0)` at time `1`.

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
    rw [show charFun (P.map (X 1)) = fun u ↦ cexp (T.exponent u) from funext hT.charFun_eq]
    exact distLog_cexp T.continuous_exponent T.exponent_zero
  rw [hX.charFun_map_eq_cexp_mul_distLog, hL]

/-- **The law at time `t`, as a triplet.** If the law of `X 1` has the triplet `T`, then the law
of `X t` has the triplet `t • T`. -/
theorem hasLevyTriplet_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) : HasLevyTriplet (P.map (X t)) (t • T) :=
  hasLevyTriplet_iff.2 fun u ↦ by rw [hX.charFun_map hT, LevyTriplet.exponent_smul]

/-- If `X 1` has the Gaussian law `N(b, v)`, then `X t` has the Gaussian law `N(t b, t v)`. -/
theorem map_eval_eq_gaussianReal (hX : IsLevyProcessInLaw X P) {b : ℝ} {v : ℝ≥0}
    (h1 : P.map (X 1) = gaussianReal b v) (t : ℝ≥0) :
    P.map (X t) = gaussianReal (t * b) (t * v) := by
  rw [← hasLevyTriplet_gaussian_iff, ← LevyTriplet.smul_gaussian]
  exact hX.hasLevyTriplet_map (h1 ▸ hasLevyTriplet_gaussianReal b v) t

/-- If `X 1` has the Poisson law of mean `r`, then `X t` has the Poisson law of mean `t r`. -/
theorem map_eval_eq_poissonMeasure (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (t : ℝ≥0) :
    P.map (X t) = (poissonMeasure (t * r)).map (Nat.cast : ℕ → ℝ) := by
  rw [← hasLevyTriplet_poisson_iff, ← LevyTriplet.smul_poisson]
  exact hX.hasLevyTriplet_map (h1 ▸ hasLevyTriplet_poisson r) t

end TauCeti.IsLevyProcessInLaw

open TauCeti in
/-- **Brownian motion with drift.** For a pre-Brownian motion `X`, the law at time `1` of the
process `t ↦ b t + σ X t` (a Lévy process in law by `TauCeti.IsLevyProcessInLaw.affine`) has the
triplet `(b, σ², 0)`. -/
theorem ProbabilityTheory.IsPreBrownianReal.hasLevyTriplet_map_const_add_const_mul
    (hB : IsPreBrownianReal X P) (b σ : ℝ) :
    HasLevyTriplet (P.map fun ω ↦ b + σ * X 1 ω)
      (LevyTriplet.gaussian b (.mk (σ ^ 2) (sq_nonneg σ))) := by
  have h : P.map (fun ω ↦ b + σ * X 1 ω) = (P.map (X 1)).map (fun x ↦ b + σ * x) :=
    (AEMeasurable.map_map_of_aemeasurable (g := fun x ↦ b + σ * x) (by fun_prop)
      (hB.aemeasurable 1)).symm
  rw [hasLevyTriplet_gaussian_iff, h, (hB.hasLaw_eval 1).map_eq,
    Probability.gaussianReal_map_const_add_const_mul]
  simp
