/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.Doubling

/-!
# Hörmander's condition for Calderón–Zygmund kernels on doubling spaces

On a space of homogeneous type the size of a Calderón–Zygmund kernel `K` at `(x, y)` is measured
against `V(x, y) = μ(B(x, d(x, y)))` rather than a power of `d(x, y)`. Its smoothness estimate in
the second variable reads

`‖K x y - K x y'‖ μ(B(x, d(x, y))) ≤ C (d(y, y') / d(x, y)) ^ ε` whenever `2 d(y, y') ≤ d(x, y)`,

for an exponent `ε`. This estimate implies **Hörmander's condition**

`∫_{d(x, y') > 2 d(y, y')} ‖K x y - K x y'‖ dμ(x) ≤ D² C / (1 - 2 ^ (-ε))`
(`TauCeti.IsDoubling.setLIntegral_enorm_sub_le_of_enorm_sub_mul_measure_ball_le`), where `D` is the
doubling constant of `μ`; the bound is finite when `C < ∞` and `ε > 0`. This is the kernel input
of the weak type `(1, 1)` bound for Calderón–Zygmund operators on doubling spaces.

The proof is the summation over the annuli `2ⁿ d(y, y') ≤ d(x, y') < 2ⁿ⁺¹ d(y, y')` of
`TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le`, applied to `x ↦ ‖K x y - K x y'‖`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* E. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Chapter I.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

/-- **The Calderón–Zygmund smoothness estimate implies Hörmander's condition** on a doubling
space. Let `μ` be a doubling measure with constant `D`, and let `K` satisfy

`‖K x y - K x y'‖ μ(B(x, d(x, y))) ≤ C (d(y, y') / d(x, y)) ^ ε` whenever `2 d(y, y') ≤ d(x, y)`.

Then `∫_{d(x, y') > 2 d(y, y')} ‖K x y - K x y'‖ dμ(x) ≤ D² C / (1 - 2 ^ (-ε))` for all `y`,
`y'`. The bound is finite when `C < ∞` and `ε > 0`. -/
theorem setLIntegral_enorm_sub_le_of_enorm_sub_mul_measure_ball_le (hD : IsDoubling μ D)
    {E : Type*} [SeminormedAddCommGroup E]
    {K : X → X → E} {C : ℝ≥0∞} {ε : ℝ}
    (hK : ∀ x y y', 2 * dist y y' ≤ dist x y →
      ‖K x y - K x y'‖ₑ * μ (ball x (dist x y)) ≤ C * ENNReal.ofReal ((dist y y' / dist x y) ^ ε))
    (y y' : X) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ :=
  hD.setLIntegral_le_of_mul_measure_ball_le dist_nonneg fun x hx ↦ by
    have h := hK x y' y (by rw [dist_comm]; exact hx.le)
    rwa [eNorm_sub_rev, dist_comm y' y] at h

/-- The smoothness estimate in one variable suffices for Hörmander's integral bound at
the given pair of points. No size estimate or measurability of the kernel is needed. -/
theorem setLIntegral_enorm_sub_le_of_norm_sub_le_div_measureReal
    {X G : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}
    [SeminormedAddGroup G] {K : X → X → G} {C : ℝ≥0} {δ : ℝ}
    (hD : IsDoubling μ D) {y y' : X} (hδ : 0 < δ)
    (hK : ∀ x, x ≠ y' → 2 * dist y y' ≤ dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' / dist x y') ^ δ / μ.real (ball x (dist x y'))) :
    ∫⁻ x in {x | 2 * dist y y' ≤ dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  by_cases hy : y = y'
  · simp [hy]
  refine hD.setLIntegral_compl_ball_le_of_mul_measure_ball_le (dist_pos.2 hy) hδ fun x hx ↦ ?_
  have hxy := dist_pos.1 ((mul_pos two_pos (dist_pos.2 hy)).trans_le hx)
  have h := hK x hxy hx
  rcases measureReal_nonneg (μ := μ) (s := ball x (dist x y')) |>.eq_or_lt with ht | ht
  · rw [← ht, div_zero] at h
    simp [← ofReal_norm, ENNReal.ofReal_of_nonpos h]
  rw [← ofReal_norm, ← ofReal_measureReal (ENNReal.toReal_pos_iff.mp ht).2.ne,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).1 h)

end TauCeti.IsDoubling
