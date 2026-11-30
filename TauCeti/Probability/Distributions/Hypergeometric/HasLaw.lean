/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Hypergeometric.Cdf
public import TauCeti.Probability.Distributions.Hypergeometric.GeneratingFunction
public import TauCeti.Probability.Distributions.Hypergeometric.Moments

import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observable formulas for the hypergeometric distribution

This file transfers the cumulative probabilities, moments, probability-generating function, and
real transforms of the hypergeometric measure to random variables carrying that law. The count is
kept on its native carrier for cumulative probabilities and the probability-generating function;
moments and exponential transforms use the real cast law.

All integrability statements include invalid parameters, where the totalized measure is zero.
The displayed probability, moment, and transform formulas use the same parameter hypotheses as
their measure-level counterparts.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_le_hypergeometricMeasure` gives cumulative probabilities
  for a native hypergeometric count;
* `ProbabilityTheory.HasLaw.pgf_hypergeometricMeasure` gives its probability-generating function;
* `ProbabilityTheory.HasLaw.integral_pow_map_cast_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.integral_map_cast_hypergeometricMeasure`, and
  `ProbabilityTheory.HasLaw.variance_map_cast_hypergeometricMeasure` give the real-cast moments;
* `ProbabilityTheory.HasLaw.integrableExpSet_map_cast_hypergeometricMeasure` identifies the exact
  exponential-integrability domain;
* `ProbabilityTheory.HasLaw.mgf_map_cast_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.cgf_map_cast_hypergeometricMeasure`, and
  `ProbabilityTheory.HasLaw.charFun_map_cast_hypergeometricMeasure` give the real transforms.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 6.
-/

public section

noncomputable section

open MeasureTheory

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A native hypergeometric count is at most `k` with probability equal to the finite sum of its
singleton masses through `k`. -/
theorem measureReal_le_hypergeometricMeasure {X : Ω → ℕ} {N K n : ℕ}
    (hX : HasLaw X (hypergeometricMeasure N K n) P) (hK : K ≤ N) (k : ℕ) :
    P.real {ω | X ω ≤ k} =
      ∑ j ∈ Finset.Iic k,
        if j ≤ n then
          (K.choose j : ℝ) * ((N - K).choose (n - j) : ℝ) / (N.choose n : ℝ)
        else 0 := by
  rw [hX.measureReal_eq (p := fun j : ℕ ↦ j ≤ k) .of_discrete,
    hypergeometricMeasure_real_Iic_eq_sum hK]

/-- The probability-generating function of a native hypergeometric count is the finite polynomial
of its masses. -/
theorem pgf_hypergeometricMeasure {X : Ω → ℕ} {N K n : ℕ}
    (hX : HasLaw X (hypergeometricMeasure N K n) P) (hK : K ≤ N) (z : ℝ) :
    pgf X P z =
      ∑ k ∈ Finset.range (n + 1),
        ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * z ^ k := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hX,
    TauCeti.Probability.pgf_hypergeometricMeasure hK]

/-- Every function of a real random variable with a cast hypergeometric law is integrable.
This includes invalid parameters, where the totalized law is zero. -/
theorem integrable_comp_map_cast_hypergeometricMeasure {E : Type*} [SeminormedAddGroup E]
    {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (f : ℝ → E) : Integrable (fun ω ↦ f (X ω)) P := by
  simpa only [Function.comp_def] using hX.integrable_fun_comp
    (integrable_map_cast_hypergeometricMeasure f N K n)

/-- Every natural power of a real random variable with a cast hypergeometric law is integrable.
This includes invalid parameters, where the totalized law is zero. -/
theorem integrable_pow_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P) (m : ℕ) :
    Integrable (fun ω ↦ X ω ^ m) P := by
  exact hX.integrable_comp_map_cast_hypergeometricMeasure (fun x ↦ x ^ m)

/-- Every natural raw moment of a real random variable with a valid cast hypergeometric law. -/
theorem integral_pow_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (hK : K ≤ N) (hn : n ≤ N) (m : ℕ) :
    ∫ ω, X ω ^ m ∂P =
      ∑ j ∈ Finset.range (m + 1), (Nat.stirlingSecond m j : ℝ) *
        ((n.descFactorial j : ℝ) * (K.descFactorial j : ℝ) /
          (N.descFactorial j : ℝ)) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ m), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_map_cast_hypergeometricMeasure hK hn]

/-- The expectation of a real random variable with a valid cast hypergeometric law is `nK / N`.
The totalized quotient gives zero for an empty population. -/
theorem integral_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (hK : K ≤ N) (hn : n ≤ N) :
    ∫ ω, X ω ∂P = (n : ℝ) * (K : ℝ) / (N : ℝ) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hK hn]

/-- The variance of a real random variable with a valid cast hypergeometric law, including the
populations of size zero and one. -/
theorem variance_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (hK : K ≤ N) (hn : n ≤ N) :
    variance X P =
      (n : ℝ) * ((K : ℝ) / (N : ℝ)) * (1 - (K : ℝ) / (N : ℝ)) *
        (((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1)) := by
  rw [hX.variance_eq,
    TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hK hn]

/-- Every exponential moment of a real random variable with a cast hypergeometric law is
integrable. This includes invalid parameters, where the totalized law is zero. -/
theorem integrable_exp_mul_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  exact hX.integrable_comp_map_cast_hypergeometricMeasure (fun x ↦ Real.exp (t * x))

/-- The exact exponential-integrability domain of a real random variable with a cast
hypergeometric law is all of `ℝ`. -/
theorem integrableExpSet_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P) :
    integrableExpSet X P = Set.univ := by
  exact hX.integrableExpSet_eq.trans
    (TauCeti.Probability.integrableExpSet_id_map_cast_hypergeometricMeasure N K n)

/-- The moment-generating function of a real random variable with a cast hypergeometric law. -/
theorem mgf_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (hK : K ≤ N) (t : ℝ) :
    mgf X P t =
      ∑ k ∈ Finset.range (n + 1),
        (hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ)) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure hK]

/-- The cumulant-generating function of a real random variable with a cast hypergeometric law. -/
theorem cgf_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (hK : K ≤ N) (t : ℝ) :
    cgf X P t = Real.log (∑ k ∈ Finset.range (n + 1),
      (hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ))) := by
  rw [cgf, hX.mgf_map_cast_hypergeometricMeasure hK]

/-- The characteristic function of a real random variable with a cast hypergeometric law. -/
theorem charFun_map_cast_hypergeometricMeasure {X : Ω → ℝ} {N K n : ℕ}
    (hX : HasLaw X ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P)
    (hK : K ≤ N) (t : ℝ) :
    charFun (P.map X) t =
      ∑ k ∈ Finset.range (n + 1),
        (hypergeometricWeight N K n k).toReal *
          Complex.exp (((k : ℝ) * t) * Complex.I) := by
  rw [hX.map_eq, TauCeti.Probability.charFun_map_cast_hypergeometricMeasure hK]

end ProbabilityTheory.HasLaw
