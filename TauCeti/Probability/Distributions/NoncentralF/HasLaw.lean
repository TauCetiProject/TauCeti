/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.NoncentralF.Cdf
public import TauCeti.Probability.Distributions.NoncentralF.Moments

import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observables of random variables with noncentral F laws

This file transfers almost-sure positivity, the cdf, sharp natural-moment thresholds, first and
second moments, variance, and the exact exponential-integrability domain of noncentral F measures
to random variables carrying those laws.

For positive numerator and denominator degrees `m` and `n`, the natural moment of order `q`
exists exactly when `2 * q < n`. Noncentrality changes the moments but not their thresholds, and
the exponential-integrability domain is the nonpositive half-line.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  second edition, Wiley, 1995, chapter 30.
-/

public section

noncomputable section

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.HasLaw

variable {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} {X : Omega → ℝ}
  {m n : ℝ} {l : ℝ≥0}

/-- A random variable with a noncentral F law is almost surely positive. This includes invalid
parameters, where the totalized law is the zero measure. -/
theorem ae_pos_noncentralFMeasure (hX : HasLaw X (noncentralFMeasure m n l) P) :
    ∀ᵐ omega ∂P, 0 < X omega :=
  hX.ae (TauCeti.Probability.ae_pos_noncentralFMeasure m n l)

/-! ### Threshold probabilities -/

/-- The threshold probability of a noncentral F random variable is zero at nonpositive cutoffs
and otherwise is the Poisson-weighted incomplete-Beta series. -/
theorem measureReal_le_noncentralFMeasure
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 0 < n) (x : ℝ) :
    P.real {omega | X omega ≤ x} = if x ≤ 0 then 0 else ∑' j : ℕ,
      (exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ j / j.factorial) *
        TauCeti.regularizedIncompleteBeta ((m + 2 * j) / 2) (n / 2)
          (m * x / (n + m * x)) := by
  let _ := isProbabilityMeasure_noncentralFMeasure hm hn l
  rw [hX.measureReal_le_eq_cdf, cdf_noncentralFMeasure_eq hm hn]

/-! ### Moments -/

/-- A natural power of a noncentral F random variable is integrable exactly when twice its order
is below the denominator degree. -/
theorem integrable_pow_noncentralFMeasure_iff
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 0 < n) (q : ℕ) :
    Integrable (fun omega ↦ X omega ^ q) P ↔ 2 * q < n := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_pow_noncentralFMeasure_iff hm hn l q)

/-- A noncentral F random variable is integrable exactly above two denominator degrees of
freedom. -/
theorem integrable_noncentralFMeasure_iff
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 0 < n) :
    Integrable X P ↔ 2 < n := by
  simpa only [pow_one, Nat.cast_one, mul_one] using
    hX.integrable_pow_noncentralFMeasure_iff hm hn 1

/-- The square of a noncentral F random variable is integrable exactly above four denominator
degrees of freedom. -/
theorem integrable_sq_noncentralFMeasure_iff
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun omega ↦ X omega ^ 2) P ↔ 4 < n := by
  have h := hX.integrable_pow_noncentralFMeasure_iff hm hn 2
  norm_num at h
  exact h

/-- The expectation of a noncentral F random variable when the denominator degree exceeds two. -/
theorem integral_noncentralFMeasure
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 2 < n) :
    ∫ omega, X omega ∂P = n * (m + l) / (m * (n - 2)) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_noncentralFMeasure hm hn]

/-- The second raw moment of a noncentral F random variable when the denominator degree exceeds
four. -/
theorem integral_sq_noncentralFMeasure
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 4 < n) :
    ∫ omega, X omega ^ 2 ∂P =
      n ^ 2 * ((m + l) ^ 2 + 2 * (m + 2 * l)) /
        (m ^ 2 * (n - 2) * (n - 4)) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_noncentralFMeasure hm hn]

/-- The variance of a noncentral F random variable when the denominator degree exceeds four. -/
theorem variance_noncentralFMeasure
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 4 < n) :
    variance X P = 2 * n ^ 2 * ((m + l) ^ 2 + (m + 2 * l) * (n - 2)) /
      (m ^ 2 * (n - 2) ^ 2 * (n - 4)) := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_noncentralFMeasure hm hn]

/-! ### Exponential integrability -/

/-- The exact exponential-integrability domain of a noncentral F random variable is the
nonpositive half-line. -/
theorem integrableExpSet_noncentralFMeasure
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 0 < n) :
    integrableExpSet X P = Iic 0 := by
  rw [hX.integrableExpSet_eq,
    TauCeti.Probability.integrableExpSet_id_noncentralFMeasure hm hn]

/-- The exponential `exp (t * X)` of a noncentral F random variable is integrable exactly when
`t ≤ 0`. -/
theorem integrable_exp_mul_noncentralFMeasure_iff
    (hX : HasLaw X (noncentralFMeasure m n l) P) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    Integrable (fun omega ↦ exp (t * X omega)) P ↔ t ≤ 0 := by
  have hmem := Set.ext_iff.mp (hX.integrableExpSet_noncentralFMeasure hm hn) t
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iic] using hmem

end ProbabilityTheory.HasLaw
