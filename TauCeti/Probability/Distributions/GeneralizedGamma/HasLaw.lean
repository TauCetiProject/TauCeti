/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.GeneralizedGamma.Transforms
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observables of random variables with generalized gamma laws

This file transfers the support, sharp real- and natural-power moment thresholds, moment
formulas, mean, variance, and exact exponential-integrability domain of generalized gamma
measures to random variables carrying those laws.

For a generalized gamma law with shape `a`, power `c`, and scale `s`, the real-power moment of
order `q` exists exactly when `0 < a + q / c`. The exponential-integrability domain is all of
`ℝ` for `1 < c`, the interval below `s⁻¹` for `c = 1`, and the nonpositive half-line for `c < 1`.

## References

* E. W. Stacy, *A Generalization of the Gamma Distribution*, Annals of Mathematical
  Statistics 33 (1962), 1187–1192.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} {X : Omega → ℝ}
  {a c s q : ℝ}

/-- A random variable with a generalized gamma law is almost surely positive. -/
theorem ae_pos_generalizedGammaMeasure
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) : ∀ᵐ omega ∂P, 0 < X omega :=
  hX.ae_iff measurableSet_Ioi.mem |>.2
    (TauCeti.Probability.ae_pos_generalizedGammaMeasure a c s)

/-- A real power of a generalized gamma random variable is integrable exactly when its shifted
Gamma shape is positive. -/
theorem integrable_rpow_generalizedGammaMeasure_iff
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hs : 0 < s) (q : ℝ) :
    Integrable (fun omega ↦ X omega ^ q) P ↔ 0 < a + q / c := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_rpow_generalizedGammaMeasure_iff ha hs q)

/-- The real-power moment of a generalized gamma random variable on its exact integrability
domain. -/
theorem integral_rpow_generalizedGammaMeasure
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hc : c ≠ 0)
    (hs : 0 < s) (hq : 0 < a + q / c) :
    ∫ omega, X omega ^ q ∂P = s ^ q * Real.Gamma (a + q / c) / Real.Gamma a := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_generalizedGammaMeasure ha hc hs hq]

/-- A natural power of a generalized gamma random variable is integrable exactly when its
shifted Gamma shape is positive. -/
theorem integrable_pow_generalizedGammaMeasure_iff
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    Integrable (fun omega ↦ X omega ^ n) P ↔ 0 < a + (n : ℝ) / c := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ n) (by fun_prop)).trans
      (TauCeti.Probability.integrable_pow_generalizedGammaMeasure_iff ha hs n)

/-- The natural moments of a generalized gamma random variable on their exact integrability
domain. -/
theorem integral_pow_generalizedGammaMeasure
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hc : c ≠ 0)
    (hs : 0 < s) (n : ℕ) (hn : 0 < a + (n : ℝ) / c) :
    ∫ omega, X omega ^ n ∂P =
      s ^ n * Real.Gamma (a + (n : ℝ) / c) / Real.Gamma a := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_generalizedGammaMeasure ha hc hs n hn]

/-- A generalized gamma random variable is integrable exactly when its first shifted shape is
positive. -/
theorem integrable_generalizedGammaMeasure_iff
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hs : 0 < s) :
    Integrable X P ↔ 0 < a + c⁻¹ := by
  simpa only [pow_one, Nat.cast_one, one_div] using
    hX.integrable_pow_generalizedGammaMeasure_iff ha hs 1

/-- The expectation of a generalized gamma random variable on its exact first-moment domain. -/
theorem integral_generalizedGammaMeasure
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hc : c ≠ 0)
    (hs : 0 < s) (h : 0 < a + c⁻¹) :
    ∫ omega, X omega ∂P = s * Real.Gamma (a + c⁻¹) / Real.Gamma a := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_generalizedGammaMeasure ha hc hs h]

/-- The variance of a generalized gamma random variable when its second moment is finite. -/
theorem variance_generalizedGammaMeasure
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hc : c ≠ 0)
    (hs : 0 < s) (h : 0 < a + 2 / c) :
    variance X P = s ^ 2 * (Real.Gamma (a + 2 / c) / Real.Gamma a -
      (Real.Gamma (a + c⁻¹) / Real.Gamma a) ^ 2) := by
  rw [hX.variance_eq,
    TauCeti.Probability.variance_id_generalizedGammaMeasure ha hc hs h]

/-- The exact exponential-integrability domain of a generalized gamma random variable. At power
one the reciprocal-scale endpoint is excluded; below power one zero is included. -/
theorem integrableExpSet_generalizedGammaMeasure
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hc : c ≠ 0)
    (hs : 0 < s) :
    integrableExpSet X P =
      if 1 < c then univ else if c = 1 then Iio s⁻¹ else Iic 0 :=
  hX.integrableExpSet_eq.trans
    (TauCeti.Probability.integrableExpSet_id_generalizedGammaMeasure ha hc hs)

/-- A generalized gamma random variable has an exponential moment at `t` exactly when `t`
belongs to its power-dependent exponential-integrability domain. -/
theorem integrable_exp_mul_generalizedGammaMeasure_iff
    (hX : HasLaw X (generalizedGammaMeasure a c s) P) (ha : 0 < a) (hc : c ≠ 0)
    (hs : 0 < s) (t : ℝ) :
    Integrable (fun omega ↦ Real.exp (t * X omega)) P ↔
      t ∈ if 1 < c then univ else if c = 1 then Iio s⁻¹ else Iic 0 := by
  have hmem := Set.ext_iff.mp (hX.integrableExpSet_generalizedGammaMeasure ha hc hs) t
  simpa only [integrableExpSet, Set.mem_ofPred_eq] using hmem

end ProbabilityTheory.HasLaw
