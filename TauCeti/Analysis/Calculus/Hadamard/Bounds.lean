/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# Bounds for the derivatives of the Hadamard factor

The Hadamard factor `hadamardFactor f x y` of a map `f` is the average of the derivative of
`f` along the segment from `x` to `y`. Its `n`-th derivative in the endpoint `y` is therefore
bounded by any bound for the `(n + 1)`-st derivative of `f` along that segment
(`ContDiff.norm_iteratedFDeriv_hadamardFactor_le`). At `y = x` the segment is a point, so if the
derivatives of `f` of orders `1` to `n` vanish at `x`, those of the factor of orders below `n` do
too (`ContDiff.iteratedFDeriv_hadamardFactor_self_eq_zero`). Only the `n + 1` derivatives of `f`
that appear in the statements are assumed to exist.

## Main declarations

* `ContDiff.norm_iteratedFDeriv_hadamardFactor_le`: the pointwise bound along the segment.
* `ContDiff.iteratedFDeriv_hadamardFactor_self_eq_zero`: if the derivative of order `n + 1` of `f`
  vanishes at `x`, so does the derivative of order `n` of the Hadamard factor based at `x`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Theorem 1.1.9.
-/

public section

open MeasureTheory Set

universe u v

/-- The `n`-th derivative of a segment average with a weight bounded by `1` is bounded by any bound
for the `n`-th derivative of the integrand along the segment. The codomain lives in a universe
that is stable under passing to the derivative. -/
private theorem norm_iteratedFDeriv_segmentAverage_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x v : E} {C : ℝ} : ∀ (n : ℕ) {G : Type max u v} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} {w : ℝ → ℝ}, ContDiff ℝ n g → Continuous w →
    (∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n g (x + t • v)‖ ≤ C) →
    ‖iteratedFDeriv ℝ n (segmentAverage w g x) v‖ ≤ C
  | 0, G, _, _, g, w, _, _, hw1, hC => by
    rw [norm_iteratedFDeriv_zero, segmentAverage_eq_integral_Icc]
    refine (norm_setIntegral_le_of_norm_le_const (C := C) isCompact_Icc.measure_lt_top
      fun t ht ↦ ?_).trans_eq (by simp)
    have h := hC t ht
    rw [norm_iteratedFDeriv_zero] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hw1 t ht) h (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  | n + 1, G, _, _, g, w, hg, hw, hw1, hC => by
    have hd : fderiv ℝ (segmentAverage w g x) =
        segmentAverage (fun t ↦ w t * t) (fderiv ℝ g) x := funext fun u ↦
      ((hg.of_le (mod_cast Nat.succ_pos n)).hasFDerivAt_segmentAverage
        (hw.intervalIntegrable 0 1) x u).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine norm_iteratedFDeriv_segmentAverage_le n (G := E →L[ℝ] G)
      (hg.fderiv_right (mod_cast le_rfl)) (hw.mul continuous_id) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul (hw1 t ht) ht.2 ht.1 zero_le_one).trans_eq (one_mul 1)
    · rw [norm_iteratedFDeriv_fderiv]
      exact hC t ht

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Derivative bounds for the Hadamard factor.** If the derivative of order `n + 1` of a
`C^(n + 1)` map `f` is bounded by `C` along the segment from `x` to `y`, then the derivative of
order `n` of the Hadamard factor `hadamardFactor f x` is bounded by `C` at `y`. -/
theorem ContDiff.norm_iteratedFDeriv_hadamardFactor_le {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (x y : E) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • (y - x))‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (hadamardFactor f x) y‖ ≤ C := by
  have h : hadamardFactor f x =
      fun z ↦ segmentAverage (fun _ ↦ 1) (fderiv ℝ f) x (z - x) := by
    funext z
    simp only [hadamardFactor_eq_integral_Icc, segmentAverage_eq_integral_Icc, one_smul]
  rw [h, iteratedFDeriv_comp_sub']
  refine norm_iteratedFDeriv_segmentAverage_le n (hf.fderiv_right (mod_cast le_rfl))
    continuous_const (fun _ _ ↦ abs_one.le) fun t ht ↦ ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact hC t ht

/-- **Hadamard division lowers the order of vanishing by at most one.** If the derivative of order
`n + 1` of a `C^(n + 1)` map `f` vanishes at `x`, then the derivative of order `n` of the Hadamard
factor `hadamardFactor f x` vanishes at `x`. -/
theorem ContDiff.iteratedFDeriv_hadamardFactor_self_eq_zero {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (h : iteratedFDeriv ℝ (n + 1) f x = 0) :
    iteratedFDeriv ℝ n (hadamardFactor f x) x = 0 := by
  refine norm_le_zero_iff.mp (hf.norm_iteratedFDeriv_hadamardFactor_le x x fun t _ ↦ ?_)
  rw [sub_self, smul_zero, add_zero, h, norm_zero]
