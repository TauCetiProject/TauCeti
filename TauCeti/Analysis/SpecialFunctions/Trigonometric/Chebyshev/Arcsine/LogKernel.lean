/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.LogAbsCosSubCos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer
import TauCeti.Probability.Distributions.Arcsine.Geometry

/-!
# The logarithmic kernel and the Chebyshev polynomials

For `x ∈ [-1, 1]` the logarithmic kernel `log |x - y|` is integrated against the products of the
Chebyshev polynomials with the Chebyshev weight `measureT`, that is, `dy / √(1 - y²)`. For `k ≠ 0`
the polynomial `T ℝ k` is an eigenfunction of the resulting integral operator, with eigenvalue
`-π / k`.

So the sum of `T ℝ k` over finitely many points of `[-1, 1]` is, up to the factor `-k / π`, the
integral of `T ℝ k` times the logarithm of the product `d y` of the distances from `y` to the
points. Since the integral of `log (d y)` depends only on the number of points, an upper bound for
`d` on `[-1, 1]` bounds the sum.

## Main results

* `Polynomial.Chebyshev.integrable_log_abs_sub_mul_eval_T_real_measureT`: for every real `x` and
  every `k`, `log |x - y| T ℝ k (y)` is integrable in `y` against `measureT`.
* `Polynomial.Chebyshev.integral_log_abs_sub_mul_eval_T_real_measureT`: for `x ∈ [-1, 1]` and
  `k ≠ 0`, `∫ log |x - y| T ℝ k (y) d measureT(y) = -(π / k) T ℝ k (x)`.
* `Polynomial.Chebyshev.abs_sum_eval_T_real_le`: if the product of the distances from `y` to `m`
  points of `[-1, 1]` is at most `M` for every `y ∈ [-1, 1]`, then for `k ≠ 0` the sum of `T ℝ k`
  over the points is at most `k (log M + m log 2)` in absolute value.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2003, Chapter 9.
-/

public section

open MeasureTheory Real Set

namespace Polynomial.Chebyshev

/-- The integral of `f` against `measureT` is half the integral of `f (cos θ)` over a full
period. -/
private lemma integral_measureT_eq_integral_zero_two_pi (f : ℝ → ℝ) :
    ∫ x, f x ∂measureT = 2⁻¹ * ∫ θ in 0..2 * π, f (cos θ) := by
  rw [integral_measureT_eq_integral_arcsineMeasure,
    TauCeti.Probability.integral_arcsineMeasure_eq_intervalIntegral, smul_eq_mul, ← mul_assoc]
  congr 1
  · field_simp
  · exact intervalIntegral.integral_congr fun θ _ ↦ by congr 1; ring

/-- For every real `x`, the logarithmic kernel `y ↦ log |x - y|` is integrable against the
Chebyshev weight. -/
private lemma integrable_log_abs_sub (x : ℝ) :
    Integrable (fun y ↦ log |x - y|) measureT := by
  by_cases hx : x ∈ Icc (-1) 1
  · rw [← TauCeti.measurePreserving_cos_chebyshev.integrable_comp
      (by fun_prop : Measurable fun y ↦ log |x - y|).aestronglyMeasurable,
      TauCeti.chebyshevAngleMeasure_def]
    have h := intervalIntegrable_log_abs_cos_sub_cos (arccos x) (a := 0) (b := π)
    rw [cos_arccos hx.1 hx.2] at h
    exact h.1
  · -- Off `[-1, 1]` the kernel is continuous on `[-1, 1]`.
    exact integrable_measureT (ContinuousOn.log (by fun_prop) fun y hy ↦
      abs_ne_zero.2 (sub_ne_zero.2 fun h ↦ hx (h ▸ hy)))

/-- For `x ∈ [-1, 1]`, `∫ log |x - y| d measureT(y) = -π log 2`: the logarithmic potential of the
Chebyshev weight is constant on `[-1, 1]`. -/
private lemma integral_log_abs_sub {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ y, log |x - y| ∂measureT = -(π * log 2) := by
  have h := integral_log_abs_cos_sub_cos (arccos x)
  rw [cos_arccos hx.1 hx.2] at h
  rw [integral_measureT_eq_integral_zero_two_pi, h]
  ring

/-- On `[-1, 1]`, and so `measureT`-almost everywhere, `T ℝ k` is at most `1` in absolute value. -/
private lemma ae_norm_eval_T_real_le_one (k : ℕ) : ∀ᵐ y ∂measureT, ‖(T ℝ k).eval y‖ ≤ 1 :=
  TauCeti.ae_mem_Icc_measureT.mono fun _ hy ↦ abs_eval_T_real_le_one k (abs_le.2 hy)

/-- For every real `x` and every `k`, `y ↦ log |x - y| T ℝ k (y)` is integrable against the
Chebyshev weight. -/
theorem integrable_log_abs_sub_mul_eval_T_real_measureT (x : ℝ) (k : ℕ) :
    Integrable (fun y ↦ log |x - y| * (T ℝ k).eval y) measureT :=
  (integrable_log_abs_sub x).mul_bdd (T ℝ k).continuous.aestronglyMeasurable
    (ae_norm_eval_T_real_le_one k)

/-- For `x ∈ [-1, 1]` and `k ≠ 0`, `∫ log |x - y| T ℝ k (y) d measureT(y) = -(π / k) T ℝ k (x)`:
the Chebyshev polynomials are eigenfunctions of the logarithmic kernel for the Chebyshev
weight. -/
theorem integral_log_abs_sub_mul_eval_T_real_measureT {k : ℕ} (hk : k ≠ 0) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ y, log |x - y| * (T ℝ k).eval y ∂measureT = -(π / k * (T ℝ k).eval x) := by
  have hcos := cos_arccos hx.1 hx.2
  have h := integral_log_abs_cos_sub_cos_mul_cos hk (arccos x)
  have hT := T_real_cos (θ := arccos x) (n := k)
  rw [hcos, Int.cast_natCast] at hT
  rw [hcos, ← hT] at h
  rw [integral_measureT_eq_integral_zero_two_pi]
  simp only [T_real_cos, Int.cast_natCast]
  rw [h]
  ring

/-- Let `r i` be finitely many points of `[-1, 1]`, repetitions allowed. If the product of the
distances from `y` to the points is at most `M` for every `y ∈ [-1, 1]`, then for every `k ≠ 0` the
sum of `T ℝ k` over the points is at most `k (log M + m log 2)` in absolute value, with `m` the
number of points. -/
theorem abs_sum_eval_T_real_le {ι : Type*} [Fintype ι] {r : ι → ℝ}
    (hr : ∀ i, r i ∈ Icc (-1 : ℝ) 1) {M : ℝ} (hM : ∀ y ∈ Icc (-1 : ℝ) 1, ∏ i, |r i - y| ≤ M)
    {k : ℕ} (hk : k ≠ 0) :
    |∑ i, (T ℝ k).eval (r i)| ≤ k * (log M + Fintype.card ι * log 2) := by
  have hsum : Integrable (fun y ↦ ∑ i, log |r i - y|) measureT :=
    integrable_finsetSum _ fun i _ ↦ integrable_log_abs_sub (r i)
  -- `D` is `log M` minus the logarithm of the product of the distances; it is nonnegative.
  set D : ℝ → ℝ := fun y ↦ log M - ∑ i, log |r i - y|
  have hD0 : ∀ᵐ y ∂measureT, 0 ≤ D y := by
    filter_upwards [TauCeti.ae_mem_Icc_measureT,
      measure_eq_zero_iff_ae_notMem.1 ((finite_range r).measure_zero measureT)] with y hy hyr
    have h0 (i : ι) : 0 < |r i - y| := abs_pos.2 (sub_ne_zero.2 fun h ↦ hyr ⟨i, h⟩)
    rw [sub_nonneg, ← log_prod fun i _ ↦ (h0 i).ne']
    exact log_le_log (Finset.prod_pos fun i _ ↦ h0 i) (hM y hy)
  have hint : ∫ y, D y ∂measureT = π * (log M + Fintype.card ι * log 2) := by
    simp only [D]
    rw [integral_sub (integrable_const _) hsum,
      integral_finsetSum _ fun i _ ↦ integrable_log_abs_sub (r i)]
    simp only [integral_log_abs_sub (hr _), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, integral_const, smul_eq_mul, Measure.real, TauCeti.chebyshevMeasureT_univ,
      ENNReal.toReal_ofReal pi_pos.le]
    ring
  have hmom : ∫ y, D y * (T ℝ k).eval y ∂measureT = π / k * ∑ i, (T ℝ k).eval (r i) := by
    have hi (i : ι) := integrable_log_abs_sub_mul_eval_T_real_measureT (r i) k
    simp only [D, sub_mul, Finset.sum_mul]
    rw [integral_sub ((integrable_measureT (T ℝ k).continuous.continuousOn).const_mul _)
        (integrable_finsetSum _ fun i _ ↦ hi i),
      integral_finsetSum _ fun i _ ↦ hi i, integral_const_mul,
      integral_eval_T_real_measureT_of_ne_zero (Nat.cast_ne_zero.2 hk)]
    simp only [integral_log_abs_sub_mul_eval_T_real_measureT hk (hr _), Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    ring
  have hle : ‖∫ y, D y * (T ℝ k).eval y ∂measureT‖ ≤ ∫ y, D y ∂measureT := by
    refine norm_integral_le_of_norm_le ((integrable_const _).sub hsum) ?_
    filter_upwards [hD0, ae_norm_eval_T_real_le_one k] with y h0 h1
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_right h0 h1
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  rw [hmom, hint, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos pi_pos hk'),
    div_mul_eq_mul_div, mul_div_assoc, mul_le_mul_iff_right₀ pi_pos, div_le_iff₀ hk'] at hle
  rwa [mul_comm (k : ℝ)]

end Polynomial.Chebyshev
