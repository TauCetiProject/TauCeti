/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moments of the square-root symmetrization

The square-root symmetrization `μ.sqrtSymmetrization` of a measure `μ` on `ℝ` is the image of `μ`
under `x ↦ ±√x` with equal weights. Its moment of order `n` is `(1 + (-1) ^ n) / 2` times the
moment of order `n` of `√x` under `μ`: the odd moments vanish, and for `μ` carried by `[0, ∞)` the
moment of order `2 n` is the moment of order `n` of `μ`. This turns a Stieltjes moment problem on
`[0, ∞)` into a symmetric Hamburger moment problem on `ℝ`.

## Main results

* `MeasureTheory.Integrable.sqrt_pow`: for a finite measure, integrability of `f ^ n` for a real
  function `f` gives integrability of `√f ^ n`.
* `MeasureTheory.Measure.integrable_pow_sqrtSymmetrization_iff`,
  `MeasureTheory.Measure.integrable_pow_sqrtSymmetrization`: `x ^ n` is integrable against the
  symmetrization exactly when `√x ^ n` is integrable against the measure, so the symmetrization of
  a measure with finite moments has finite moments.
* `MeasureTheory.Measure.integral_pow_sqrtSymmetrization`: its moments, in terms of those of
  `√x`.
* `MeasureTheory.Measure.integral_pow_two_mul_sqrtSymmetrization`: for a measure carried by
  `[0, ∞)`, its moments of order `2 n` are the moments of order `n` of the measure.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Propositions 3.18–3.19, p. 68.

The proofs are adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>).
-/

public section

open MeasureTheory

/-- For a finite measure and an almost everywhere strongly measurable real function `f`,
integrability of `f ^ n` implies integrability of `√f ^ n`. -/
theorem MeasureTheory.Integrable.sqrt_pow {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {n : ℕ} (hf : AEStronglyMeasurable f μ)
    (hn : Integrable (fun x ↦ f x ^ n) μ) : Integrable (fun x ↦ √(f x) ^ n) μ := by
  refine ((integrable_const (1 : ℝ)).add hn.norm).mono'
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hf).pow n) (.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ √(f x) := Real.sqrt_nonneg _
  simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg h0, Pi.add_apply]
  rcases le_total √(f x) 1 with h1 | h1
  · exact (pow_le_one₀ h0 h1).trans (le_add_of_nonneg_right (by positivity))
  · have hx : √(f x) ≤ |f x| := by
      nlinarith [Real.sq_sqrt (Real.sqrt_pos.1 (one_pos.trans_le h1)).le, le_abs_self (f x)]
    exact (pow_le_pow_left₀ h0 hx n).trans (le_add_of_nonneg_left zero_le_one)

namespace MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- The power `x ^ n` is integrable against the square-root symmetrization of `μ` exactly when
`√x ^ n` is integrable against `μ`. -/
theorem integrable_pow_sqrtSymmetrization_iff (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ.sqrtSymmetrization ↔ Integrable (fun x ↦ √x ^ n) μ := by
  rw [sqrtSymmetrization_def, integrable_smul_measure (by simp) (by simp), integrable_add_measure,
    integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, neg_pow √_ n]
  exact ⟨And.left, fun h ↦ ⟨h, h.const_mul _⟩⟩

/-- A finite measure with a finite moment of order `n` has a square-root symmetrization
with a finite moment of order `n`. -/
theorem integrable_pow_sqrtSymmetrization [IsFiniteMeasure μ] {n : ℕ}
    (hn : Integrable (fun x : ℝ ↦ x ^ n) μ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ.sqrtSymmetrization :=
  (integrable_pow_sqrtSymmetrization_iff n).2 (hn.sqrt_pow aestronglyMeasurable_id)

/-- The moments of the square-root symmetrization, in terms of those of `√x`: the moment of
order `n` is `(1 + (-1) ^ n) / 2 * ∫ √x ^ n ∂μ`. If `√x ^ n` is not integrable, both sides are
`0`. -/
theorem integral_pow_sqrtSymmetrization (n : ℕ) :
    ∫ x, x ^ n ∂μ.sqrtSymmetrization = (1 + (-1) ^ n) / 2 * ∫ x, √x ^ n ∂μ := by
  by_cases hi : Integrable (fun x ↦ √x ^ n) μ
  swap
  · rw [integral_undef (mt (integrable_pow_sqrtSymmetrization_iff n).1 hi), integral_undef hi,
      mul_zero]
  have h := (integrable_pow_sqrtSymmetrization_iff n).2 hi
  rw [sqrtSymmetrization_def, integrable_smul_measure (by simp) (by simp),
    integrable_add_measure] at h
  rw [sqrtSymmetrization_def, integral_smul_measure, integral_add_measure h.1 h.2,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [neg_pow √_ n, integral_const_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

/-- For a measure carried by `[0, ∞)`, the moments of order `2 n` of its square-root
symmetrization are its moments of order `n`. -/
theorem integral_pow_two_mul_sqrtSymmetrization (hμ0 : ∀ᵐ t ∂μ, 0 ≤ t) (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂μ.sqrtSymmetrization = ∫ x, x ^ n ∂μ := by
  rw [integral_pow_sqrtSymmetrization, (even_two_mul n).neg_one_pow,
    one_add_one_eq_two, div_self two_ne_zero, one_mul]
  exact integral_congr_ae (hμ0.mono fun x hx ↦ by simp only [pow_mul, Real.sq_sqrt hx])

end MeasureTheory.Measure
