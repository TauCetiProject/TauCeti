/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.LevyProcesses.Gaussian
import TauCeti.Probability.LevyProcesses.PathLaw
import TauCeti.Probability.LevyProcesses.Poisson.Basic

/-!
# Examples: the laws of a Lévy process

## The law at time `t`

The formula `E e^{iu X_t} = exp (t ψ(u))` of `TauCeti.IsLevyProcessInLaw.charFun_map`, for a Lévy
process in law whose law at time `1` has a triplet with exponent `ψ`, compared with the
characteristic function of `X t` computed from its law.

* Poisson process of rate `r`: `ψ(u) = i r u + r (e^{iu} - 1 - i u) = r (e^{iu} - 1)`, and
  `exp (t ψ(u))` is the sum of the series `∑ e^{-tr} (t r)^k / k! e^{iuk}`.
* Brownian motion with drift `b t + σ B t`: `ψ(u) = i b u - σ² u² / 2`, and `exp (t ψ(u))` is the
  characteristic function of the Gaussian law `N(t b, t σ²)`.
* The sign of the exponent: `exp (-t ψ(u))` has modulus greater than `1` as soon as `t > 0` and
  `Re ψ(u) < 0`, so it is not the value of a characteristic function. For standard Brownian motion
  at `t = u = 1` its modulus is `e^{1/2}`.
* At `t = 0` both sides are `1`.

## The law of the path

By `TauCeti.existsUnique_isLevyProcessInLaw` there is exactly one measure on `ℝ≥0 → ℝ` under which
the coordinates form a Lévy process in law and the coordinate at time `1` has a given triplet `T`.

* For `T = (0, 1, 0)` the coordinates form a pre-Brownian motion under this measure, and it is the
  path law of every pre-Brownian motion with measurable coordinates.
* For `T = (r, 0, r δ₁)` the coordinate at time `t` has the Poisson law of mean `t r` under this
  measure, and it is the path law of every Poisson process of rate `r`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
-/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal Nat

namespace TauCeti.Examples.LevyPathLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-! ### The Poisson process -/

/-- The exponent of the triplet `(r, 0, r δ₁)`, computed from its definition, is
`i r u + r (e^{iu} - 1 - i u) = r (e^{iu} - 1)`: the drift cancels the compensation of the jump
`1`. -/
example (r : ℝ≥0) (u : ℝ) :
    (LevyTriplet.poisson r).exponent u = r * u * I + r * (cexp (u * I) - 1 - u * I) ∧
      r * u * I + r * (cexp (u * I) - 1 - u * I) = r * (cexp (u * I) - 1) :=
  ⟨by simp [LevyTriplet.exponent_def, levyIntegrand_def, NNReal.smul_def], by ring⟩

/-- **The Poisson process.** For a Poisson process of rate `r`, the characteristic function of `X t`
is `exp (t r (e^{iu} - 1))` by the formula. Summing the exponential series gives the same value for
`∑ e^{-tr} (t r)^k / k! e^{iuk}`, the characteristic function of the Poisson law of mean `t r`. -/
example {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} (hX : Probability.IsFilteredPoissonProcess ℱ r X P)
    (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (X t)) u = cexp (t * (r * (cexp (u * I) - 1))) ∧
      HasSum (fun k : ℕ ↦
          ((Real.exp (-(t * r)) * (t * r) ^ k / k ! : ℝ) : ℂ) * cexp (u * k * I))
        (cexp (t * (r * (cexp (u * I) - 1)))) := by
  constructor
  · have hT : HasLevyTriplet (P.map (X 1)) (.poisson r) := by
      simpa using hX.hasLevyTriplet_map_eval 1
    rw [hX.isLevyProcessInLaw.charFun_map hT, LevyTriplet.exponent_poisson]
  · convert (NormedSpace.expSeries_div_hasSum_exp (t * r * cexp (u * I))).mul_left
      (cexp (-(t * r))) using 1
    · ext k
      push_cast
      rw [mul_pow _ (cexp _), ← Complex.exp_natCast_mul, mul_left_comm (k : ℂ), ← mul_assoc]
      ring
    · rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
      ring_nf

/-! ### Brownian motion with drift -/

/-- **Brownian motion with drift.** For `X t = b t + σ B t`, the characteristic function of `X t` is
`exp (t (i b u - σ² u² / 2))` by the formula, and this is the characteristic function of the
Gaussian law `N(t b, t σ²)`. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (b σ : ℝ)
    (t : ℝ≥0) (u : ℝ) :
    charFun (P.map fun ω ↦ b * t + σ * B t ω) u = cexp (t * (b * u * I - σ ^ 2 * u ^ 2 / 2)) ∧
      charFun (gaussianReal (t * b) (t * .mk (σ ^ 2) (sq_nonneg σ))) u =
        cexp (t * (b * u * I - σ ^ 2 * u ^ 2 / 2)) := by
  constructor
  · have h := ((IsLevyProcessInLaw.of_isPreBrownianReal hB hm).affine b σ).charFun_map
      (T := .gaussian b (.mk (σ ^ 2) (sq_nonneg σ)))
      (by simpa using hB.hasLevyTriplet_map_const_add_const_mul b σ) t u
    simpa using h
  · rw [charFun_gaussianReal]
    push_cast
    ring_nf

/-! ### The sign of the exponent -/

/-- **The sign of the exponent.** Let `ψ` be the exponent of a triplet, `t > 0` and `Re ψ(u) < 0`.
Then `exp (-t ψ(u))` is not the value at `u` of the characteristic function of a probability
measure, since its modulus is greater than `1`. -/
theorem charFun_ne_cexp_neg_mul_exponent (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : LevyTriplet)
    {t : ℝ≥0} (ht : 0 < t) {u : ℝ} (hu : (T.exponent u).re < 0) :
    charFun μ u ≠ cexp (-(t * T.exponent u)) := fun h ↦ by
  have h1 := norm_charFun_le_one (μ := μ) u
  rw [h, norm_exp, Real.exp_le_one_iff, neg_re, re_ofReal_mul] at h1
  linarith [mul_neg_of_pos_of_neg (NNReal.coe_pos.2 ht) hu]

/-- For standard Brownian motion at `t = u = 1`, `exp (-t ψ(u))` has modulus `e^{1/2} > 1`, so it is
not the value at `1` of the characteristic function of a probability measure. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ‖cexp (-((1 : ℝ≥0) * (LevyTriplet.gaussian 0 1).exponent 1))‖ = Real.exp (1 / 2) ∧
      1 < Real.exp (1 / 2) ∧
      charFun μ 1 ≠ cexp (-((1 : ℝ≥0) * (LevyTriplet.gaussian 0 1).exponent 1)) := by
  refine ⟨?_, Real.one_lt_exp_iff.2 (by norm_num),
    charFun_ne_cexp_neg_mul_exponent μ _ one_pos ?_⟩ <;>
  norm_num [norm_exp]

/-! ### Time `0` -/

/-- **Time `0`.** Both sides of the formula are `1`, the left one because `X 0 = 0` almost
surely. -/
example (hX : IsLevyProcessInLaw X P) (T : LevyTriplet) (u : ℝ) :
    charFun (P.map (X 0)) u = 1 ∧ cexp ((0 : ℝ≥0) * T.exponent u) = 1 := by
  simp [hX.charFun_map_zero]

/-! ### The law of the path -/

/-- **Brownian motion.** Let `Q` be the measure on `ℝ≥0 → ℝ` with the triplet `(0, 1, 0)`. Under `Q`
the coordinates form a pre-Brownian motion, and `Q` is the path law of every pre-Brownian motion
with measurable coordinates. -/
example {Q : Measure (ℝ≥0 → ℝ)} (hQ : IsLevyProcessInLaw (fun t x ↦ x t) Q)
    (hT : HasLevyTriplet (Q.map fun x ↦ x 1) (.gaussian 0 1)) :
    IsPreBrownianReal (fun t x ↦ x t) Q ∧
      ∀ {B : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal B P → (∀ t, Measurable (B t)) →
        P.map (fun ω ↦ (B · ω)) = Q := by
  rw [hasLevyTriplet_gaussian_iff] at hT
  refine ⟨hQ.isPreBrownianReal hT, fun {B} hB hm ↦ Eq.symm ?_⟩
  exact (IsLevyProcessInLaw.of_isPreBrownianReal hB hm).eq_map_path_iff.2
    ⟨hQ, hT.trans (by simpa using (hB.hasLaw_eval 1).map_eq.symm)⟩

/-- **The Poisson process.** Let `Q` be the measure on `ℝ≥0 → ℝ` with the triplet `(r, 0, r δ₁)`.
Under `Q` the coordinate at time `t` has the Poisson law of mean `t r`, and `Q` is the path law of
every Poisson process of rate `r`. -/
example {r : ℝ≥0} {Q : Measure (ℝ≥0 → ℝ)} (hQ : IsLevyProcessInLaw (fun t x ↦ x t) Q)
    (hT : HasLevyTriplet (Q.map fun x ↦ x 1) (.poisson r)) :
    (∀ t : ℝ≥0, Q.map (fun x ↦ x t) = (poissonMeasure (t * r)).map (Nat.cast : ℕ → ℝ)) ∧
      ∀ {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ},
        Probability.IsFilteredPoissonProcess ℱ r N P → P.map (fun ω ↦ (N · ω)) = Q := by
  rw [hasLevyTriplet_poisson_iff] at hT
  refine ⟨hQ.map_eval_eq_map_cast_poissonMeasure hT, fun {ℱ N} hN ↦ Eq.symm ?_⟩
  exact hN.isLevyProcessInLaw.eq_map_path_iff.2
    ⟨hQ, hT.trans (by simpa using (hN.hasLaw_eval 1).map_eq.symm)⟩

end TauCeti.Examples.LevyPathLaw
