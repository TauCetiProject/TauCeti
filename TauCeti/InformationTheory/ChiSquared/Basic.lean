/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
public import Mathlib.MeasureTheory.Constructions.Pi

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Chi-squared divergence

The chi-squared divergence of probability measures is the second moment of the likelihood
ratio minus one, with value infinity when absolute continuity fails. Adding one recovers the
Hellinger integral of order two, so the order-two equality case yields the identity of
indiscernibles. The shifted divergence multiplies across independent coordinates, including
when a marginal divergence is infinite.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, p. 86.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The chi-squared divergence is `∫⁻ (dP/dQ)^2 dQ - 1` when `P ≪ Q` and `∞` otherwise. -/
noncomputable def chiSqDiv (P Q : Measure X) : ℝ≥0∞ :=
  open Classical in if P ≪ Q then (∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q) - 1 else ∞

/-- For absolutely continuous measures, the divergence is the second moment minus one. -/
theorem chiSqDiv_of_ac {P Q : Measure X} (h : P ≪ Q) :
    chiSqDiv P Q = (∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q) - 1 := by
  simp [chiSqDiv, h]

/-- The divergence is infinite when the first measure is not absolutely continuous with respect
to the second. -/
theorem chiSqDiv_of_not_ac {P Q : Measure X} (h : ¬P ≪ Q) : chiSqDiv P Q = ∞ := by
  simp [chiSqDiv, h]

/-- One plus the chi-squared divergence of probability measures is the order-two Hellinger
integral. -/
theorem one_add_chiSqDiv_eq_hellingerIntegral (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : 1 + chiSqDiv P Q = hellingerIntegral 2 P Q := by
  by_cases h : P ≪ Q
  · have h₂ : hellingerIntegral 2 P Q = ∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q := by
      simpa only [ENNReal.rpow_two] using
        (hellingerIntegral_eq_lintegral_rnDeriv_rpow (α := 2) (.inr h))
    rw [chiSqDiv_of_ac h, ← h₂, add_tsub_cancel_of_le (one_le_hellingerIntegral (by norm_num))]
  · simp [chiSqDiv_of_not_ac h,
      hellingerIntegral_eq_top_of_not_absolutelyContinuous (by norm_num : (1 : ℝ) < 2) h]

/-- For probability measures with `P ≪ Q`, one plus the divergence is the second moment of
the Radon–Nikodym derivative. -/
theorem one_add_chiSqDiv_of_ac {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : P ≪ Q) :
    1 + chiSqDiv P Q = ∫⁻ x, P.rnDeriv Q x ^ 2 ∂Q := by
  rw [one_add_chiSqDiv_eq_hellingerIntegral]
  simpa only [ENNReal.rpow_two] using
    (hellingerIntegral_eq_lintegral_rnDeriv_rpow (α := 2) (.inr h))

/-- One plus the divergence can be evaluated from a weighting function representing the first
law with respect to the second. -/
theorem one_add_chiSqDiv_eq_lintegral_sq_of_withDensity_eq {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → ℝ≥0∞}
    (h : Q.withDensity f = P) :
    1 + chiSqDiv P Q = ∫⁻ x, f x ^ 2 ∂Q := by
  have hac : P ≪ Q := h ▸ withDensity_absolutelyContinuous Q f
  rw [one_add_chiSqDiv_of_ac hac]
  -- Take one measurable minorant attaining the integral and another attaining the second moment.
  obtain ⟨g, hgm, hgf, hg⟩ := exists_measurable_le_lintegral_eq Q f
  obtain ⟨k, hkm, hkf, hk⟩ := exists_measurable_le_lintegral_eq Q (fun x ↦ f x ^ 2)
  let w (x : X) := max (g x) (k x ^ (2 : ℝ)⁻¹)
  have hwm : Measurable w := hgm.max (hkm.pow_const _)
  have hwf (x : X) : w x ≤ f x := by
    refine max_le (hgf x) ?_
    simpa only [← ENNReal.rpow_two, ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)] using
      ENNReal.rpow_le_rpow (hkf x) (by positivity : 0 ≤ (2 : ℝ)⁻¹)
  have hw : Q.withDensity w = P := by
    have hle : Q.withDensity w ≤ P := h ▸ withDensity_mono (Filter.Eventually.of_forall hwf)
    have : IsFiniteMeasure (Q.withDensity w) := isFiniteMeasure_of_le P hle
    refine Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle _) ?_)
    rw [← h, withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hg]
    exact lintegral_mono fun x ↦ le_max_left _ _
  have hd : P.rnDeriv Q =ᵐ[Q] w := hw ▸ Q.rnDeriv_withDensity hwm
  rw [lintegral_congr_ae (hd.mono fun x hx ↦ congrArg (· ^ 2) hx)]
  refine le_antisymm (lintegral_mono fun x ↦ pow_le_pow_left' (hwf x) 2) ?_
  rw [hk]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  exact le_max_right _ _

/-- The chi-squared divergence between two probability measures vanishes exactly when
they coincide. -/
@[simp]
theorem chiSqDiv_eq_zero_iff (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    chiSqDiv P Q = 0 ↔ P = Q := by
  rw [← hellingerIntegral_eq_one_iff (α := 2) (by norm_num) (by norm_num),
    ← one_add_chiSqDiv_eq_hellingerIntegral]
  simp

/-- **Tensorization.** One plus the chi-squared divergence multiplies over finite products
of probability measures. -/
theorem one_add_chiSqDiv_pi {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (P Q : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    1 + chiSqDiv (Measure.pi P) (Measure.pi Q) = ∏ i, (1 + chiSqDiv (P i) (Q i)) := by
  classical
  by_cases h : ∀ i, P i ≪ Q i
  · have hP (i : ι) := Measure.withDensity_rnDeriv_eq (P i) (Q i) (h i)
    let (i : ι) : SigmaFinite ((Q i).withDensity ((P i).rnDeriv (Q i))) := by
      rw [hP]
      infer_instance
    have hd : (Measure.pi Q).withDensity (fun x ↦ ∏ i, (P i).rnDeriv (Q i) (x i)) =
        Measure.pi P := by
      rw [← pi_withDensity Q (fun i ↦ (P i).measurable_rnDeriv (Q i)), funext hP]
    rw [one_add_chiSqDiv_eq_lintegral_sq_of_withDensity_eq hd]
    simp_rw [← Finset.prod_pow]
    rw [lintegral_fintype_prod_eq_prod Q
      (fun i ↦ ((P i).measurable_rnDeriv (Q i)).pow_const (2 : ℕ))]
    exact Finset.prod_congr rfl fun i _ ↦ (one_add_chiSqDiv_of_ac (h i)).symm
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hprod : ¬Measure.pi P ≪ Measure.pi Q := by
      intro hac
      apply hi
      simpa only [(measurePreserving_eval P i).map_eq, (measurePreserving_eval Q i).map_eq] using
        hac.map (measurable_pi_apply i)
    rw [chiSqDiv_of_not_ac hprod, add_top, eq_comm]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), chiSqDiv_of_not_ac hi, add_top,
      ENNReal.mul_top]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (by positivity)

end TauCeti
