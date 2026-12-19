/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
public import TauCeti.Probability.FreeProbability.Law.SSeries
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

/-!
# The S-series of the Marchenko–Pastur laws

The Marchenko–Pastur law `MP_y`, of mean `1`, has formal S-series
`S_{MP_y}(z) = 1 / (1 + y z)` (`MeasureTheory.Measure.sSeries`). Since `MP_y` is compactly
supported, hence moment-determinate, this identity characterizes `MP_y` among probability
measures with nonzero mean.

## Main results

* `TauCeti.Probability.sSeries_marchenkoPastur`: `S_{MP_y} = (1 + y X)⁻¹`.
* `TauCeti.Probability.eq_marchenkoPastur_of_sSeries_eq`: a probability measure with nonzero mean
  and S-series `(1 + y X)⁻¹` is `MP_y`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 18.
-/

public section

noncomputable section

open MeasureTheory PowerSeries
open scoped NNReal Polynomial

namespace TauCeti.Probability

/-- **The S-series of the Marchenko–Pastur law.** The law `MP_y`, of mean `1`, has S-series
`S_{MP_y}(z) = 1 / (1 + y z)`. -/
@[simp]
theorem sSeries_marchenkoPastur (y : ℝ≥0) :
    (marchenkoPastur y).sSeries (by simp) = (1 + C (y : ℝ) * X)⁻¹ := by
  rw [Measure.sSeries_eq_one_add_X_mul_boxedSSeries,
    PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  set M : ℝ⟦X⟧ := PowerSeries.mk fun n => ∫ x, x ^ n ∂marchenkoPastur y
  have hM₁ : IsUnit (coeff 1 M) := by simp [M]
  have hM₀ : constantCoeff M = 1 := by simp [M]
  -- The quadratic equation `y X M² + ((1 - y) X - 1) M + 1 = 0` states that the reduced moment
  -- series `ψ = M - 1` satisfies `ψ = X (1 + ψ) (1 + y ψ)`.
  have hrec : M - C (constantCoeff M) =
      X * ((1 + (M - C (constantCoeff M))) * (1 + (y : ℝ) • (M - C (constantCoeff M)))) := by
    have hq : C (y : ℝ) * X * M ^ 2 + (C (1 - (y : ℝ)) * X - 1) * M + 1 = 0 :=
      mk_integral_pow_marchenkoPastur_quadratic_eq_zero y
    rw [map_sub, map_one] at hq
    rw [hM₀, map_one, smul_eq_C_mul]
    linear_combination -hq
  -- Substituting the right compositional inverse `X B` of `ψ`, with `B = M.boxedSSeries`, gives
  -- `X = X B (1 + X) (1 + y X)`.
  have hXB : HasSubst (X * M.boxedSSeries hM₁) := .of_constantCoeff_zero' (by simp)
  have key := congrArg (substAlgHom hXB) hrec
  simp only [map_mul, map_add, map_one, map_smul, substAlgHom_X, coe_substAlgHom,
    sub_C_constantCoeff_subst_X_mul_boxedSSeries] at key
  have hB : M.boxedSSeries hM₁ * ((1 + X) * (1 + C (y : ℝ) * X)) = 1 :=
    X_mul_cancel (by rw [mul_one, ← smul_eq_C_mul, ← mul_assoc]; exact key.symm)
  linear_combination hB

/-- **The S-series characterizes the Marchenko–Pastur laws.** A probability measure on `ℝ` with
nonzero mean and S-series `1 / (1 + y X)` is `MP_y`. -/
theorem eq_marchenkoPastur_of_sSeries_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ₀ : ∫ x, x ∂μ ≠ 0) {y : ℝ≥0}
    (h : μ.sSeries hμ₀ = (1 + C (y : ℝ) * X)⁻¹) : μ = marchenkoPastur y :=
  Measure.ext_of_sSeries_eq
    (.of_isCompact_of_measure_compl_eq_zero (isCompact_support_marchenkoPastur y)
      Measure.measure_compl_support) (by simp) hμ₀ (by simp)
    (h.trans (sSeries_marchenkoPastur y).symm)

end TauCeti.Probability
