/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic

/-!
# Regularized Riesz symbols

The symbol `-i ⟪ξ, v⟫ / sqrt(a + ‖ξ‖²)`, with `a ≥ 0`, is bounded by `‖v‖` and
recovers the homogeneous Riesz symbol at `a = 0`. Its high-frequency dilation limit is the
homogeneous symbol. This limit is useful for comparing regularized and homogeneous Riesz
multiplier norms, without any assumptions on the Banach space on which the multipliers act.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5.
-/

public noncomputable section

open Filter TauCeti
open scoped Topology RealInnerProductSpace NNReal

namespace NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Riesz symbol with nonnegative regularization parameter `a`. -/
def regularizedRieszSymbol (a : ℝ≥0) (v ξ : V) : ℂ :=
  -Complex.I * ((⟪ξ, v⟫ / Real.sqrt (a + ‖ξ‖ ^ 2) : ℝ) : ℂ)

/-- The defining formula of the regularized Riesz symbol. -/
theorem regularizedRieszSymbol_apply (a : ℝ≥0) (v ξ : V) :
    regularizedRieszSymbol a v ξ =
      -Complex.I * ((⟪ξ, v⟫ / Real.sqrt (a + ‖ξ‖ ^ 2) : ℝ) : ℂ) := (rfl)

/-- Zero regularization recovers the homogeneous Riesz symbol. -/
@[simp]
theorem regularizedRieszSymbol_zero (v ξ : V) :
    regularizedRieszSymbol 0 v ξ = rieszSymbol v ξ := by
  simp [regularizedRieszSymbol_apply, rieszSymbol_apply, Real.sqrt_sq]

/-- The symbol vanishes in the zero direction. -/
@[simp]
theorem regularizedRieszSymbol_zero_left (a : ℝ≥0) (ξ : V) :
    regularizedRieszSymbol a 0 ξ = 0 := by
  simp [regularizedRieszSymbol_apply]

/-- The symbol vanishes at zero frequency. -/
@[simp]
theorem regularizedRieszSymbol_zero_right (a : ℝ≥0) (v : V) :
    regularizedRieszSymbol a v 0 = 0 := by
  simp [regularizedRieszSymbol_apply]

/-- The regularized Riesz symbol is odd in frequency. -/
@[simp]
theorem regularizedRieszSymbol_neg_right (a : ℝ≥0) (v ξ : V) :
    regularizedRieszSymbol a v (-ξ) = -regularizedRieszSymbol a v ξ := by
  simp [regularizedRieszSymbol_apply, neg_div]

/-- Conjugating the regularized Riesz symbol negates it. -/
@[simp]
theorem star_regularizedRieszSymbol (a : ℝ≥0) (v ξ : V) :
    star (regularizedRieszSymbol a v ξ) = -regularizedRieszSymbol a v ξ := by
  simp [regularizedRieszSymbol_apply]

/-- The regularized Riesz symbol has the same pointwise upper bound as the homogeneous one. -/
theorem norm_regularizedRieszSymbol_le (a : ℝ≥0) (v ξ : V) :
    ‖regularizedRieszSymbol a v ξ‖ ≤ ‖v‖ := by
  rw [regularizedRieszSymbol_apply, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_of_le_mul₀ (Real.sqrt_nonneg _) (norm_nonneg _)
  calc
    |⟪ξ, v⟫| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt (a + ‖ξ‖ ^ 2) * ‖v‖ := by
      gcongr
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left a.coe_nonneg)
    _ = _ := mul_comm _ _

/-- The regularized symbol is Borel measurable, including at the origin. -/
@[fun_prop]
theorem measurable_regularizedRieszSymbol [MeasurableSpace V] [OpensMeasurableSpace V]
    (a : ℝ≥0) (v : V) : Measurable (regularizedRieszSymbol a v) := by
  unfold regularizedRieszSymbol
  fun_prop

/-- Scaling frequency divides the regularization parameter by the square of the scale. -/
theorem regularizedRieszSymbol_smul_right (a : ℝ≥0) (v ξ : V) {t : ℝ≥0} (ht : 0 < t) :
    regularizedRieszSymbol a v ((t : ℝ) • ξ) = regularizedRieszSymbol (a / t ^ 2) v ξ := by
  have ht' : 0 < (t : ℝ) := ht
  have he : (a : ℝ) + ‖(t : ℝ) • ξ‖ ^ 2 =
      (t : ℝ) ^ 2 * ((a : ℝ) / (t : ℝ) ^ 2 + ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg ht'.le]
    field_simp
  rw [regularizedRieszSymbol_apply, regularizedRieszSymbol_apply, he,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht'.le, real_inner_smul_left]
  simp only [NNReal.coe_div, NNReal.coe_pow]
  congr 1
  exact congrArg Complex.ofReal (mul_div_mul_left _ _ ht'.ne')

/-- The high-frequency dilation limit of a regularized Riesz symbol is the homogeneous symbol.
Convergence holds at every frequency, including the origin. -/
theorem tendsto_regularizedRieszSymbol_natCast_smul (a : ℝ≥0) (v ξ : V) :
    Tendsto (fun n : ℕ ↦ regularizedRieszSymbol a v (((n : ℝ) + 1) • ξ)) atTop
      (𝓝 (rieszSymbol v ξ)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hε : Tendsto (fun n : ℕ ↦ (a : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (a : ℝ)
  have hs : Tendsto (fun n : ℕ ↦
      Real.sqrt ((a : ℝ) / ((n : ℝ) + 1) ^ 2 + ‖ξ‖ ^ 2)) atTop (𝓝 ‖ξ‖) := by
    have h := (hε.add_const (‖ξ‖ ^ 2)).sqrt
    rw [zero_add, Real.sqrt_sq (norm_nonneg ξ)] at h
    exact h
  have hd : Tendsto (fun n : ℕ ↦
      ⟪ξ, v⟫ / Real.sqrt ((a : ℝ) / ((n : ℝ) + 1) ^ 2 + ‖ξ‖ ^ 2)) atTop
      (𝓝 (⟪ξ, v⟫ / ‖ξ‖)) := tendsto_const_nhds.div hs (norm_ne_zero_iff.mpr hξ)
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hd).const_mul (-Complex.I)
  convert hc using 1
  · funext n
    have he := regularizedRieszSymbol_smul_right a v ξ
      (t := (n : ℝ≥0) + 1) (by positivity)
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      regularizedRieszSymbol_apply, NNReal.coe_div, NNReal.coe_pow,
      Function.comp_apply] using he
  · rw [rieszSymbol_apply]

end NNReal
