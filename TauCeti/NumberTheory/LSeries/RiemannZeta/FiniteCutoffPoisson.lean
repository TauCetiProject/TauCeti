/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Poisson.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poisson summation for a finite Dirichlet sum

We apply symmetric Poisson summation to the indicator truncation of `x ↦ x^(-s)`
and evaluate the zero-frequency integral. This is the finite identity in the
half-integer approximation of the Riemann zeta function. The unevaluated integral
shows that Poisson summation also applies at the pole exponent `s = 1`.

## References

* Axiom Math, `PrimeNumberTheoremAnd`,
  [`lemma_abadusepoisson`](https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L3506-L3536)
  (statement reference).
-/

public section

open Complex Filter MeasureTheory
open scoped FourierTransform Topology

namespace TauCeti

/-- The nonzero paired Fourier terms of the cutoff `x ↦ x^(-s)` converge to the finite
Dirichlet sum less its integral. The exponent is arbitrary. -/
theorem tendsto_sum_fourier_indicator_Icc_cpow_integral {a b : ℝ} {s : ℂ}
    (ha : 0 < a) (hab : a ≤ b) (haInt : a ∉ Set.range (Int.cast : ℤ → ℝ))
    (hbInt : b ∉ Set.range (Int.cast : ℤ → ℝ)) :
    let f := (Set.Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (𝓕 f (n : ℝ) + 𝓕 f (-(n : ℝ)))) atTop
      (𝓝 (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s) -
        (∫ t in a..b, (t : ℂ) ^ (-s)))) := by
  dsimp only
  have hpos {t : ℝ} (ht : t ∈ Set.uIcc a b) : 0 < t :=
    ha.trans_le ((Set.uIcc_of_le hab ▸ ht).1)
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) :
      DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t := by
    exact differentiableAt_id.ofReal_cpow_const (-s) (ha.trans_le ht.1).ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) (Set.uIcc a b) :=
    continuousOn_const.mul fun t ht ↦
      (continuousAt_ofReal_cpow_const _ _ (Or.inr (hpos ht).ne')).continuousWithinAt
  have hderiv : IntervalIntegrable (deriv (fun t : ℝ ↦ (t : ℂ) ^ (-s))) volume a b :=
    (hcont.congr fun t ht ↦ Complex.deriv_ofReal_cpow_const _ (hpos ht).ne').intervalIntegrable
  simpa only [Complex.ofReal_natCast] using
    tendsto_sum_fourier_indicator_Icc_pair ha.le hab haInt hbInt hdiff hderiv

/-- The nonzero paired Fourier terms of the cutoff `x ↦ x^(-s)` converge to the finite
Dirichlet sum less its explicitly evaluated integral. -/
theorem tendsto_sum_fourier_indicator_Icc_cpow {a b : ℝ} {s : ℂ}
    (ha : 0 < a) (hab : a ≤ b) (haInt : a ∉ Set.range (Int.cast : ℤ → ℝ))
    (hbInt : b ∉ Set.range (Int.cast : ℤ → ℝ)) (hs : s ≠ 1) :
    let f := (Set.Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (𝓕 f (n : ℝ) + 𝓕 f (-(n : ℝ)))) atTop
      (𝓝 (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s) -
        ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s))) := by
  have hpos {t : ℝ} (ht : t ∈ Set.uIcc a b) : 0 < t :=
    ha.trans_le ((Set.uIcc_of_le hab ▸ ht).1)
  have hpow : ∫ t in a..b, (t : ℂ) ^ (-s) =
      ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs (by linear_combination -h), fun h ↦
      (hpos h).ne' rfl⟩), neg_add_eq_sub]
  simpa only [hpow] using
    tendsto_sum_fourier_indicator_Icc_cpow_integral (s := s) ha hab haInt hbInt

end TauCeti
