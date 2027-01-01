/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Algebra.BigOperators.WithTop
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The chi-squared divergence

For measures `P` and `Q` on a measurable space, the *chi-squared divergence* `chiSqDiv P Q` is
`∫⁻ (dP/dQ)² dQ - 1` when `P ≪ Q`, and `∞` otherwise, with values in `ℝ≥0∞`. For probability
measures the truncated subtraction loses nothing, since then `∫⁻ (dP/dQ)² dQ ≥ 1`, and
`1 + chiSqDiv P Q` is the Hellinger integral of order `2`. Without the absolute continuity branch,
`P = (δ₀ + δ₁)/2` and `Q = δ₀` would give `(1/2)² - 1`, truncated to `0`, for two different laws.

## Main definitions

* `TauCeti.chiSqDiv P Q`: the chi-squared divergence of `P` from `Q`.

## Main results

* `TauCeti.one_add_chiSqDiv_of_absolutelyContinuous`: for probability measures with `P ≪ Q`,
  `1 + chiSqDiv P Q = ∫⁻ (dP/dQ)² dQ`.
* `TauCeti.one_add_chiSqDiv_eq_hellingerIntegral`: for probability measures,
  `1 + chiSqDiv P Q = hellingerIntegral 2 P Q`.
* `TauCeti.chiSqDiv_eq_zero_iff`: for probability measures, `chiSqDiv P Q = 0 ↔ P = Q`.
* `TauCeti.one_add_chiSqDiv_pi`: tensorization, for finitely many probability measures `P i` and
  `Q i`, `1 + chiSqDiv (Measure.pi P) (Measure.pi Q) = ∏ i, (1 + chiSqDiv (P i) (Q i))`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Section 2.4,
  p. 86, property (ii) (tensorization).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

open scoped Classical in
/-- The chi-squared divergence `∫⁻ (dP/dQ)² dQ - 1` of `P` from `Q`, with values in `ℝ≥0∞`, when
`P` is absolutely continuous with respect to `Q`, and `∞` otherwise. -/
noncomputable def chiSqDiv (P Q : Measure X) : ℝ≥0∞ :=
  if P ≪ Q then (∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q) - 1 else ∞

open scoped Classical in
/-- The defining formula of the chi-squared divergence. -/
theorem chiSqDiv_def (P Q : Measure X) :
    chiSqDiv P Q = if P ≪ Q then (∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q) - 1 else ∞ :=
  (rfl)

/-- The chi-squared divergence is `∞` unless `P ≪ Q`. -/
theorem chiSqDiv_of_not_absolutelyContinuous {P Q : Measure X} (h : ¬P ≪ Q) :
    chiSqDiv P Q = ∞ := by
  simp [chiSqDiv, h]

/-- For probability measures with `P ≪ Q`, `1 + chiSqDiv P Q` is `∫⁻ (dP/dQ)² dQ`: the integral is
at least `1`, so the truncated subtraction in the definition loses nothing. -/
theorem one_add_chiSqDiv_of_absolutelyContinuous {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : P ≪ Q) :
    1 + chiSqDiv P Q = ∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q := by
  have h1 : 1 ≤ ∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q := by
    have := one_le_hellingerIntegral (P := P) (Q := Q) one_le_two
    simpa [hellingerIntegral_eq_lintegral_rnDeriv_rpow (Or.inr h), ENNReal.rpow_two] using this
  simp only [chiSqDiv, h, ite_true, add_tsub_cancel_of_le h1]

/-- For probability measures, `1 + chiSqDiv P Q` is the Hellinger integral of order `2`. -/
theorem one_add_chiSqDiv_eq_hellingerIntegral (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : 1 + chiSqDiv P Q = hellingerIntegral 2 P Q := by
  by_cases h : P ≪ Q
  · simp [one_add_chiSqDiv_of_absolutelyContinuous h,
      hellingerIntegral_eq_lintegral_rnDeriv_rpow (Or.inr h)]
  · rw [chiSqDiv_of_not_absolutelyContinuous h, add_top,
      hellingerIntegral_eq_top_of_not_absolutelyContinuous one_lt_two h]

/-- The chi-squared divergence of probability measures vanishes exactly on the diagonal. -/
theorem chiSqDiv_eq_zero_iff (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : chiSqDiv P Q = 0 ↔ P = Q := by
  rw [← hellingerIntegral_eq_one_iff (α := 2) two_pos (by norm_num),
    ← one_add_chiSqDiv_eq_hellingerIntegral]
  constructor
  · intro h
    rw [h, add_zero]
  · intro h
    simpa using h

/-- The chi-squared divergence of a probability measure from itself is `0`. -/
@[simp]
theorem chiSqDiv_self (P : Measure X) [IsProbabilityMeasure P] : chiSqDiv P P = 0 :=
  (chiSqDiv_eq_zero_iff P P).2 rfl

/-- **Tensorization of `1 + χ²`**: for finitely many probability measures `P i` and `Q i`,
`1 + chiSqDiv (Measure.pi P) (Measure.pi Q) = ∏ i, (1 + chiSqDiv (P i) (Q i))`. If some `P i` is
not absolutely continuous with respect to `Q i`, both sides are `∞`. -/
theorem one_add_chiSqDiv_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    1 + chiSqDiv (Measure.pi P) (Measure.pi Q) = ∏ i, (1 + chiSqDiv (P i) (Q i)) := by
  by_cases h : ∀ i, P i ≪ Q i
  · have hd : (Measure.pi P).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi Q]
        fun x ↦ ∏ i, (P i).rnDeriv (Q i) (x i) := by
      rw [Measure.pi_eq_withDensity_prod_rnDeriv h]
      exact Measure.rnDeriv_withDensity _ (Finset.measurable_prod _ fun i _ ↦
        ((P i).measurable_rnDeriv (Q i)).comp (measurable_pi_apply i))
    have hpi : Measure.pi P ≪ Measure.pi Q := by
      rw [Measure.pi_eq_withDensity_prod_rnDeriv h]
      exact withDensity_absolutelyContinuous _ _
    simp_rw [one_add_chiSqDiv_of_absolutelyContinuous hpi,
      one_add_chiSqDiv_of_absolutelyContinuous (h _)]
    rw [lintegral_congr_ae (hd.mono fun x hx ↦ by rw [hx]), ← lintegral_fintype_prod_eq_prod Q
      fun i ↦ ((P i).measurable_rnDeriv (Q i)).pow_const 2]
    simp_rw [Finset.prod_pow]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    classical
    have hpi : ¬Measure.pi P ≪ Measure.pi Q := fun hac ↦ hi <| by
      simpa [Measure.pi_map_eval] using hac.map (measurable_pi_apply i)
    rw [chiSqDiv_of_not_absolutelyContinuous hpi, add_top, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ i), chiSqDiv_of_not_absolutelyContinuous hi, add_top, ENNReal.top_mul]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ by simp

end TauCeti
