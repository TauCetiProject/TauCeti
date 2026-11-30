/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.NegativeBinomial.Cdf
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observable formulas for the negative-binomial distribution

This file transfers the elementary generating-function, moment, and transform theory of the
negative-binomial measure to random variables carrying that law. The probability-generating
function uses the native natural-valued law, while moments and exponential transforms use its real
cast. The shape-zero formulas are stated separately because this boundary law is Dirac at zero for
valid success probabilities and the zero measure otherwise.

The mean, variance, and native cumulative-probability corollaries already live beside their
measure-level sources in `Transforms` and `Cdf`.

## Main results

* `ProbabilityTheory.HasLaw.integrable_pow_negativeBinomialMeasure_iff` and
  `ProbabilityTheory.HasLaw.pgf_negativeBinomialMeasure` give the native generating-function
  interface on its sharp convergence domain;
* `ProbabilityTheory.HasLaw.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff` and
  `ProbabilityTheory.HasLaw.integrableExpSet_id_map_cast_negativeBinomialMeasure` give the exact
  exponential-integrability domain of the real cast;
* `ProbabilityTheory.HasLaw.mgf_id_map_cast_negativeBinomialMeasure`,
  `ProbabilityTheory.HasLaw.cgf_id_map_cast_negativeBinomialMeasure`, and
  `ProbabilityTheory.HasLaw.charFun_map_cast_negativeBinomialMeasure` give its transforms;
* the corresponding `_zero` theorems cover the totalized shape-zero family.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
  Wiley, 2005, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For positive shape, `t ^ X` is integrable for a natural-valued negative-binomial random
variable exactly on the sharp convergence domain of its generating function. -/
theorem integrable_pow_negativeBinomialMeasure_iff {X : Ω → ℕ} {r p : ℝ}
    (hX : HasLaw X (negativeBinomialMeasure r p) P) (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) (t : ℝ) :
    Integrable (fun ω ↦ t ^ X ω) P ↔ |(1 - p) * t| < 1 := by
  rw [← TauCeti.Probability.integrable_pow_negativeBinomialMeasure_iff hr hp hp1 t,
    ← hX.map_eq, integrable_map_measure (by fun_prop) hX.aemeasurable]
  rfl

/-- A natural-valued negative-binomial random variable of positive shape has the usual
probability-generating function on its sharp convergence domain. -/
theorem pgf_negativeBinomialMeasure {X : Ω → ℕ} {r p : ℝ}
    (hX : HasLaw X (negativeBinomialMeasure r p) P) (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : |(1 - p) * t| < 1) :
    pgf X P t = Real.rpow (p / (1 - (1 - p) * t)) r := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hX,
    TauCeti.Probability.pgf_negativeBinomialMeasure hr hp hp1 ht]

/-- At shape zero, the probability-generating function is one in the valid probability range and
zero outside it, in accordance with the totalized negative-binomial measure. -/
theorem pgf_negativeBinomialMeasure_zero {X : Ω → ℕ} {p : ℝ}
    (hX : HasLaw X (negativeBinomialMeasure 0 p) P) (t : ℝ) :
    pgf X P t = if 0 < p ∧ p ≤ 1 then 1 else 0 := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hX,
    TauCeti.Probability.pgf_negativeBinomialMeasure_zero]

/-- The exponential integrand of a real random variable with a positive-shape negative-binomial
law is integrable exactly below the pole of its moment-generating function. -/
theorem integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P)
    (hr : 0 < r) (hp : 0 < p) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ (1 - p) * Real.exp t < 1 := by
  rw [← TauCeti.Probability.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff hr hp t,
    ← hX.map_eq, integrable_map_measure (by fun_prop) hX.aemeasurable]
  rfl

/-- The exact exponential-integrability domain of a real random variable with a positive-shape
negative-binomial law. -/
theorem integrableExpSet_id_map_cast_negativeBinomialMeasure {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P)
    (hr : 0 < r) (hp : 0 < p) :
    integrableExpSet X P = {t | (1 - p) * Real.exp t < 1} :=
  hX.integrableExpSet_eq.trans
    (TauCeti.Probability.integrableExpSet_id_map_cast_negativeBinomialMeasure hr hp)

/-- A real random variable with a negative-binomial law belongs to every finite `Lᵖ` space,
including for invalid parameters where the totalized law is zero. -/
theorem memLp_id_map_cast_negativeBinomialMeasure {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P) (q : ℝ≥0) :
    MemLp X q P :=
  hX.memLp (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure q)

/-- The second raw moment of a real random variable with a valid negative-binomial law is
`r(1 - p)(1 + r(1 - p)) / p²`. -/
theorem integral_sq_map_cast_negativeBinomialMeasure {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P)
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ ω, X ω ^ 2 ∂P = r * (1 - p) * (1 + r * (1 - p)) / p ^ 2 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure hr hp hp1]

/-- The moment-generating function of a real random variable with negative-binomial parameters
`0 ≤ r` and `0 < p ≤ 1`, below the pole `(1 - p) * exp t < 1`. -/
theorem mgf_id_map_cast_negativeBinomialMeasure {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P)
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : (1 - p) * Real.exp t < 1) :
    mgf X P t = Real.rpow (p / (1 - (1 - p) * Real.exp t)) r := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hr hp hp1 ht]

/-- The cumulant-generating function of a real random variable with negative-binomial parameters
`0 ≤ r` and `0 < p ≤ 1`, below the pole `(1 - p) * exp t < 1`. -/
theorem cgf_id_map_cast_negativeBinomialMeasure {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P)
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : (1 - p) * Real.exp t < 1) :
    cgf X P t = Real.log (Real.rpow (p / (1 - (1 - p) * Real.exp t)) r) := by
  rw [cgf, hX.mgf_id_map_cast_negativeBinomialMeasure hr hp hp1 ht]

/-- The characteristic function of a real random variable with a valid negative-binomial law. -/
theorem charFun_map_cast_negativeBinomialMeasure {X : Ω → ℝ} {r p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P)
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    charFun (P.map X) t =
      ((p : ℂ) / (1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * t))) ^ (r : ℂ) := by
  rw [hX.map_eq,
    TauCeti.Probability.charFun_map_cast_negativeBinomialMeasure hr hp hp1]

/-- At shape zero, every exponential moment of a real random variable with the cast
negative-binomial law is integrable, including where the totalized law is zero. -/
theorem integrableExpSet_id_map_cast_negativeBinomialMeasure_zero {X : Ω → ℝ} {p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure 0 p).map (Nat.cast : ℕ → ℝ)) P) :
    integrableExpSet X P = Set.univ :=
  hX.integrableExpSet_eq.trans
    (TauCeti.Probability.integrableExpSet_id_map_cast_negativeBinomialMeasure_zero p)

/-- At shape zero, the moment-generating function is one in the valid probability range and zero
outside it, in accordance with the totalized negative-binomial measure. -/
theorem mgf_id_map_cast_negativeBinomialMeasure_zero {X : Ω → ℝ} {p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure 0 p).map (Nat.cast : ℕ → ℝ)) P) (t : ℝ) :
    mgf X P t = if 0 < p ∧ p ≤ 1 then 1 else 0 := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure_zero]

/-- At shape zero, the cumulant-generating function is identically zero for every success
parameter. -/
theorem cgf_id_map_cast_negativeBinomialMeasure_zero {X : Ω → ℝ} {p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure 0 p).map (Nat.cast : ℕ → ℝ)) P) (t : ℝ) :
    cgf X P t = 0 := by
  rw [cgf, hX.mgf_id_map_cast_negativeBinomialMeasure_zero]
  split_ifs <;> simp

/-- At shape zero, the characteristic function is one in the valid probability range and zero
outside it, in accordance with the totalized negative-binomial measure. -/
theorem charFun_map_cast_negativeBinomialMeasure_zero {X : Ω → ℝ} {p : ℝ}
    (hX : HasLaw X ((negativeBinomialMeasure 0 p).map (Nat.cast : ℕ → ℝ)) P) (t : ℝ) :
    charFun (P.map X) t = if 0 < p ∧ p ≤ 1 then 1 else 0 := by
  rw [hX.map_eq,
    TauCeti.Probability.charFun_map_cast_negativeBinomialMeasure_zero]

end ProbabilityTheory.HasLaw
