/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Moments.Variance

/-!
# Hoeffding's formula for the variance

For a probability measure `μ` on `ℝ` with finite second moment, with distribution function
`F(s) = μ (-∞, s]` and tail `1 - F(t) = μ (t, ∞)`,
`Var μ = 2 ∫∫_{s < t} F(s) (1 - F(t)) ds dt`.
This is the diagonal case of Hoeffding's covariance identity
`Cov(X, Y) = ∫∫ (P(X ≤ s, Y ≤ t) - P(X ≤ s) P(Y ≤ t)) ds dt` (`TauCeti.hoeffding_covariance`).
It is proved here directly in `[0, ∞]`, as an iterated lower integral over the half-plane
`s < t`: this is the form in which pointwise bounds on `F` and `1 - F` apply, and it needs no
integrability bookkeeping on the plane.

The formula expresses the variance through integrals in Lebesgue measure of the distribution
function, so that pointwise bounds on `F` and `1 - F` in terms of a density turn into bounds on the
variance. It is the route to the bound `(sup g)² Var ≤ 1` for log-concave densities `g` on `ℝ`.

The proof writes `Var μ = (1/2) ∫∫ (x - y)² dμ(x) dμ(y)` and, for `x < y`,
`(y - x)² / 2 = ∫∫_{x ≤ s < t < y} ds dt` (`TauCeti.lintegral_Ici_ofReal_sub`), then exchanges the
order of integration; the inner tail integral is
`MeasureTheory.Measure.lintegral_Ioi_measure_Ioi`.

## Main results

* `MeasureTheory.MemLp.evariance_id_eq_two_mul_lintegral`: Hoeffding's formula, in `[0, ∞]`.

## References

* W. Hoeffding, *Masstabinvariante Korrelationstheorie*, Schriften des Mathematischen Instituts
  und des Instituts für Angewandte Mathematik der Universität Berlin 5 (1940), 181–233.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- `∫∫ ((y - x)⁺)² / 2 dμ(y) dμ(x) = ∫ μ (-∞, s] ∫ (y - s)⁺ dμ(y) ds`. -/
private theorem lintegral_lintegral_ofReal_max_sq (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) ∂μ ∂μ =
      ∫⁻ s, μ (Iic s) * ∫⁻ y, ENNReal.ofReal (y - s) ∂μ := by
  set φ : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ y, ENNReal.ofReal (y - s) ∂μ
  set B : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hφ : Measurable φ :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 - p.1))
      (by fun_prop)
  have hB : Measurable (uncurry fun x s : ℝ ↦ B.indicator (fun p ↦ φ p.2) (x, s)) :=
    (hφ.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) ∂μ ∂μ
      = ∫⁻ x, ∫⁻ y, (∫⁻ s in Ici x, ENNReal.ofReal (y - s)) ∂μ ∂μ := by
        simp_rw [TauCeti.lintegral_Ici_ofReal_sub]
    _ = ∫⁻ x, (∫⁻ s in Ici x, φ s) ∂μ := by
        refine lintegral_congr fun x ↦ lintegral_lintegral_swap (μ := μ)
          (ν := volume.restrict (Ici x)) ?_
        exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 - p.2)).aemeasurable
    _ = ∫⁻ x, (∫⁻ s, B.indicator (fun p ↦ φ p.2) (x, s)) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_Ici]
        exact lintegral_congr fun s ↦ by simp [B, indicator_apply]
    _ = ∫⁻ s, ∫⁻ x, B.indicator (fun p ↦ φ p.2) (x, s) ∂μ :=
        lintegral_lintegral_swap (μ := μ) (ν := volume) hB.aemeasurable
    _ = ∫⁻ s, μ (Iic s) * φ s := by
        refine lintegral_congr fun s ↦ ?_
        rw [mul_comm, ← lintegral_indicator_const measurableSet_Iic]
        exact lintegral_congr fun x ↦ by simp [B, indicator_apply]

namespace MeasureTheory.MemLp

/-- **Hoeffding's formula for the variance.** For a probability measure `μ` on `ℝ` with finite
second moment, `Var μ = 2 ∫ F(s) ∫_{t > s} (1 - F(t)) dt ds`, where `F(s) = μ (-∞, s]` and
`1 - F(t) = μ (t, ∞)`. -/
theorem evariance_id_eq_two_mul_lintegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    evariance id μ = 2 * ∫⁻ s, μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t) := by
  -- The mean squared distance between two independent copies is twice the variance.
  have hprod : ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂μ.prod μ = 2 * evariance id μ := by
    have h := TauCeti.integral_norm_sub_sq_prod hμ
    simp only [id, Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] at h
    rw [← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ ↦ sq_nonneg _), h,
      ← ofReal_variance hμ, variance_eq_sub hμ]
    · simp only [id, Pi.pow_apply]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    · simpa [Real.norm_eq_abs, sq_abs] using hμ.integrable_norm_sub_sq_prod
  -- Split it according to the order of the two points; the two halves agree by symmetry.
  set φ : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (z.2 - z.1) 0 ^ 2 / 2) with hφ_def
  have hφ : Measurable φ := by fun_prop
  have hsplit (z : ℝ × ℝ) : ENNReal.ofReal ((z.1 - z.2) ^ 2) = 2 * φ z + 2 * φ z.swap := by
    simp only [hφ_def, Prod.fst_swap, Prod.snd_swap]
    rw [← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rcases le_total z.1 z.2 with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hsym : ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂μ.prod μ =
      2 * (2 * ∫⁻ z, φ z ∂μ.prod μ) := by
    have hφs : Measurable fun z : ℝ × ℝ ↦ φ z.swap := hφ.comp measurable_swap
    simp_rw [hsplit]
    rw [lintegral_add_left (hφ.const_mul 2), lintegral_const_mul _ hφ,
      lintegral_const_mul _ hφs, lintegral_prod_swap φ, ← two_mul]
  -- Each half is computed by Fubini.
  have hhalf : ∫⁻ z, φ z ∂μ.prod μ = ∫⁻ s, μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t) := by
    rw [lintegral_prod _ hφ.aemeasurable]
    refine (lintegral_lintegral_ofReal_max_sq μ).trans ?_
    simp_rw [Measure.lintegral_Ioi_measure_Ioi]
  rw [hsym, hhalf] at hprod
  exact ((ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hprod).symm

end MeasureTheory.MemLp
