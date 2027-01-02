/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.Analysis.SpecialFunctions.Jacobi.HilbertBasis
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Primitives of functions orthogonal to polynomials on `(-1, 1)`

Let `g` be orthogonal in `L²(-1, 1)` to all polynomials of degree less than `n`, and let
`e(x) = ∫ g` over `(-1, x)`. This file proves the inequality

`n (n + 1) ∫ e(x)² / (1 - x²) dx ≤ ∫ g(x)² dx`,

with equality for the Legendre polynomial `g = Pₙ`, `n ≠ 0`. It says that orthogonality to
polynomials of low degree makes the primitive small, by a factor of order `1 / n`, in a norm that
also controls its decay at the end points `±1`. In a polynomial Galerkin method the derivative of
the error has this orthogonality, so the inequality bounds the error itself by its derivative, with
a gain of one power of the degree; it takes the place of a duality argument.

The weight `(1 - x²)⁻¹` is that of the Jacobi measure for `α = β = -1`. This measure is infinite, so
the Hilbert bases of Jacobi polynomials do not apply to it. The proof uses instead the function
`e / (1 - x²)` and the weight `1 - x²`: the polynomials `Pₖ₊₁'` are orthogonal for this weight, and
integration by parts gives `∫ e Pₖ₊₁' = -∫ g Pₖ₊₁`. Parseval's identity for `e / (1 - x²)` is
therefore

`∫ e(x)² / (1 - x²) dx = ∑ₖ (∫ g Pₖ₊₁)² / ((k + 1) (k + 2) ‖Pₖ₊₁‖²)`,

in which the terms with `k + 1 < n` vanish, and Bessel's inequality for `g` bounds the others.

## Main statements

* `TauCeti.mul_lintegral_enorm_sq_primitive_le`: the inequality.
* `TauCeti.mul_lintegral_enorm_sq_primitive_jacobi_eq`: equality for the Legendre polynomials.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, 2011, Corollary 3.5, p. 71, for the
  orthogonality of the derivatives of the Jacobi polynomials and their norms.
-/

public section

open MeasureTheory Polynomial Set
open TauCeti.OrthogonalPolynomials
open scoped ENNReal

namespace TauCeti

variable {g : ℝ → ℝ} {n : ℕ}

/-- Integration by parts of a primitive against a polynomial, for `∫ g = 0`. -/
private theorem integral_primitive_mul_eval_derivative (hg : IntervalIntegrable g volume (-1) 1)
    (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, (∫ t in (-1 : ℝ)..x, g t) * (derivative q).eval x =
      -∫ x in (-1 : ℝ)..1, g x * q.eval x := by
  have hae : ∀ᵐ x : ℝ, x ∈ uIoc (-1 : ℝ) 1 → deriv (fun x ↦ ∫ t in (-1 : ℝ)..x, g t) x = g x := by
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx hmem
    exact (hx (uIoc_subset_uIcc hmem) (-1) left_mem_uIcc).deriv
  have h := (hg.absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc).integral_mul_deriv_eq_deriv_mul
      (Polynomial.contDiff_aeval q 1).contDiffOn.absolutelyContinuousOnInterval
  simp only [coe_aeval_eq_eval, Polynomial.deriv, h0, intervalIntegral.integral_same, zero_mul,
    sub_zero, zero_sub] at h
  rw [h]
  exact congrArg Neg.neg (intervalIntegral.integral_congr_ae
    (hae.mono fun x hx hmem ↦ by simp only [hx hmem]))

/-- The Cauchy–Schwarz inequality from both end points: a primitive of `g ∈ L²(-1, 1)` that
vanishes at `±1` satisfies `e(x)² ≤ (1 - x²) ∫ g²`. -/
private theorem sq_primitive_le (hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)))
    (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∫ t in (-1 : ℝ)..x, g t) ^ 2 ≤ (1 - x ^ 2) * ∫ t in (-1 : ℝ)..1, g t ^ 2 := by
  have hmem : ∀ y ∈ ({-1, x, 1} : Set ℝ), y ∈ Icc (-1 : ℝ) 1 := by
    rintro y (rfl | rfl | rfl) <;> constructor <;> linarith [hx.1, hx.2]
  have hi {s t : ℝ} := intervalIntegrable_of_integrable_restrict_Ioo
    (hg.integrable one_le_two) (s := s) (t := t)
  have hi2 {s t : ℝ} := intervalIntegrable_of_integrable_restrict_Ioo hg.integrable_sq
    (s := s) (t := t)
  have hcs {s t : ℝ} (hst : s ≤ t) (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
      (∫ r in s..t, g r) ^ 2 ≤ (t - s) * ∫ r in s..t, g r ^ 2 := by
    have h := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume) g (Ioc s t)
      measure_Ioc_lt_top.ne (hi2 hs ht).1
    rwa [Real.volume_real_Ioc_of_le hst, ← intervalIntegral.integral_of_le hst,
      ← intervalIntegral.integral_of_le hst] at h
  have h₁ := hmem (-1) (by simp)
  have h₂ := hmem x (by simp)
  have h₃ := hmem 1 (by simp)
  have hl := hcs hx.1.le h₁ h₂
  have hr := hcs hx.2.le h₂ h₃
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hi h₁ h₂) (hi h₂ h₃)
  have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hi2 h₁ h₂) (hi2 h₂ h₃)
  rw [h0] at hsum
  rw [eq_neg_of_add_eq_zero_right hsum, neg_sq] at hr
  rw [← hsum2]
  -- Multiply the two estimates by the distances to the opposite end points and add.
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.2 hx.2.le),
    mul_le_mul_of_nonneg_left hr (neg_le_iff_add_nonneg.1 hx.1.le),
    sq_nonneg (∫ t in (-1 : ℝ)..x, g t)]

/-- The primitive divided by `1 - x²` is square integrable for the weight `1 - x²`. -/
private theorem memLp_primitive_div (hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)))
    (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) :
    MemLp (fun x ↦ (∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2)) 2 (jacobiMeasure 1 1) := by
  have hi := intervalIntegrable_of_integrable_restrict_Ioo (hg.integrable one_le_two)
    (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
  have hc : ContinuousOn (fun x ↦ ∫ t in (-1 : ℝ)..x, g t) (Ioo (-1) 1) :=
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.mono
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
  have hpos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hm : AEStronglyMeasurable (fun x ↦ (∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2))
      (volume.restrict (Ioo (-1) 1)) :=
    (hc.div (by fun_prop) fun x hx ↦ (hpos hx).ne').aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq (by
    rw [jacobiMeasure_def]; exact hm.mono_ac (withDensity_absolutelyContinuous _ _)),
    integrable_jacobiMeasure_iff]
  refine Integrable.of_bound (by fun_prop) (∫ t in (-1 : ℝ)..1, g t ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' := hpos hx
  calc ‖((1 - x) ^ (1 : ℝ) * (1 + x) ^ (1 : ℝ)) •
        ((∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2)) ^ 2‖
      = (∫ t in (-1 : ℝ)..x, g t) ^ 2 / (1 - x ^ 2) := by
        rw [Real.rpow_one, Real.rpow_one, smul_eq_mul,
          show (1 - x) * (1 + x) = 1 - x ^ 2 by ring, Real.norm_of_nonneg (by positivity)]
        field_simp
    _ ≤ ∫ t in (-1 : ℝ)..1, g t ^ 2 := by
        rw [div_le_iff₀' hx']
        exact sq_primitive_le hg h0 hx

/-- The Jacobi coefficients of `e / (1 - x²)` for the weight `1 - x²` are multiples of the Legendre
coefficients of `e' = g`. -/
private theorem integral_primitive_div_mul_jacobi (hg : IntervalIntegrable g volume (-1) 1)
    (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) (k : ℕ) :
    ∫ x, (∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2) * (jacobi 1 1 k).eval x ∂jacobiMeasure 1 1 =
      -(2 / (k + 2)) * ∫ x, g x * (jacobi 0 0 (k + 1)).eval x ∂jacobiMeasure 0 0 := by
  have hd : derivative (jacobi (0 : ℝ) 0 (k + 1)) = C (((k : ℝ) + 2) / 2) * jacobi 1 1 k := by
    rw [derivative_jacobi, Algebra.smul_def, ← mul_assoc]
    congr 1
    · rw [IsScalarTower.algebraMap_apply ℚ ℝ ℝ[X], algebraMap_eq, ← C_mul]
      congr 1
      simp
      ring
    · simp
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  have h := integral_primitive_mul_eval_derivative hg h0 (jacobi 0 0 (k + 1))
  simp only [hd, eval_mul, eval_C, mul_left_comm _ (((k : ℝ) + 2) / 2),
    intervalIntegral.integral_const_mul] at h
  rw [integral_jacobiMeasure, jacobiMeasure_zero_zero, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo (f := fun x ↦ g x * _),
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num), neg_mul, ← mul_neg, ← h, ← mul_assoc,
    div_mul_div_cancel₀ hk, div_self two_ne_zero, one_mul]
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx' : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  simp only [Real.rpow_one, smul_eq_mul]
  rw [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
  field_simp

/-- Parseval's identity for `e / (1 - x²)`, where `e' = g`, in terms of the Legendre coefficients
of `g`. -/
private theorem hasSum_sq_integral_mul_jacobi_div
    (hg : MemLp g 2 (volume.restrict (Ioo (-1) 1))) (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) :
    HasSum (fun k : ℕ ↦ (∫ x, g x * (jacobi 0 0 (k + 1)).eval x ∂jacobiMeasure 0 0) ^ 2 /
        ((k + 1) * (k + 2) * jacobiNormSq 0 0 (k + 1)))
      (∫ x, ((∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2)) ^ 2 ∂jacobiMeasure 1 1) := by
  have hi := intervalIntegrable_of_integrable_restrict_Ioo (hg.integrable one_le_two)
    (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
  have hf := memLp_primitive_div hg h0
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiMeasure (𝕜 := ℝ) (α := 1) (β := 1)
    (by norm_num) (by norm_num)
  have h := b.hasSum_norm_inner_sq (hf.toLp _)
  rw [Lp.norm_sq_eq_integral_of_ae_eq hf.coeFn_toLp] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine h.congr_fun fun k ↦ ?_
  have hN := mul_jacobiNormSq_add_one_add_one (α := 0) (β := 0) (n := k) (by positivity)
  have hp := jacobiNormSq_pos (α := 0) (β := 0) (by norm_num) (by norm_num) (k + 1)
  have hp' := jacobiNormSq_pos (α := 1) (β := 1) (by norm_num) (by norm_num) k
  have hinner (r : ℝ) (x y : ℝ) : inner ℝ x (algebraMap ℝ ℝ (y / r)) = x * y / r := by
    simp [mul_comm, mul_div_assoc]
  rw [real_inner_comm, L2.toLp_inner_of_ae_eq hf (hb k)]
  simp only [hinner]
  rw [integral_div, integral_primitive_div_mul_jacobi hi h0, div_pow, Real.sq_sqrt hp'.le]
  simp only [add_zero, zero_add] at hN
  rw [mul_pow, div_eq_div_iff (by positivity) hp'.ne']
  field_simp
  linear_combination (∫ x, g x * (jacobi 0 0 (k + 1)).eval x ∂jacobiMeasure 0 0) ^ 2 * hN

/-- The inequality `mul_lintegral_enorm_sq_primitive_le` for `g ∈ L²(-1, 1)`, with real
integrals. -/
private theorem mul_integral_sq_primitive_div_le (hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)))
    (horth : ∀ q : ℝ[X], q.degree < n → ∫ x in (-1 : ℝ)..1, g x * q.eval x = 0)
    (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) :
    n * (n + 1) * ∫ x, ((∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2)) ^ 2 ∂jacobiMeasure 1 1 ≤
      ∫ x in Ioo (-1) 1, g x ^ 2 := by
  refine hasSum_le_of_sum_le ((hasSum_sq_integral_mul_jacobi_div hg h0).mul_left _) fun s ↦ ?_
  -- Bessel's inequality for `g`; the first `n` Legendre coefficients vanish.
  have hbessel := sum_normSq_mul_sq_le_integral_sq (p := jacobi 0 0)
    (s := s.map (addRightEmbedding 1)) (fun i _ j _ hij ↦
      (isOrthogonal_jacobi (α := 0) (β := 0) (by norm_num) (by norm_num)).pairing_eq_zero _ _ hij)
      (f := g) (jacobiMeasure_zero_zero ▸ hg)
  rw [Finset.sum_map, jacobiMeasure_zero_zero] at hbessel
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hbessel
  have hp := jacobiNormSq_pos (α := 0) (β := 0) (by norm_num) (by norm_num) (k + 1)
  rw [addRightEmbedding_apply, ← jacobiMeasure_zero_zero,
    normSq_jacobi (by norm_num) (by norm_num)]
  rcases lt_or_ge (k + 1) n with hk | hk
  · have h : ∫ x, g x * (jacobi 0 0 (k + 1)).eval x ∂jacobiMeasure 0 0 = 0 := by
      rw [jacobiMeasure_zero_zero, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      exact horth _ ((degree_jacobi_le 0 0 (k + 1)).trans_lt (by exact_mod_cast hk))
    simp only [h]
    simp
  · have hk' : (n : ℝ) ≤ k + 1 := by exact_mod_cast hk
    have hk₂ : (n : ℝ) * (n + 1) ≤ (k + 1) * (k + 2) := by nlinarith [n.cast_nonneg (α := ℝ)]
    generalize ∫ x, g x * (jacobi 0 0 (k + 1)).eval x ∂jacobiMeasure 0 0 = c
    calc (n : ℝ) * (n + 1) * (c ^ 2 / ((k + 1) * (k + 2) * jacobiNormSq 0 0 (k + 1)))
        ≤ (k + 1) * (k + 2) * (c ^ 2 / ((k + 1) * (k + 2) * jacobiNormSq 0 0 (k + 1))) := by
          gcongr
      _ = jacobiNormSq 0 0 (k + 1) * (c / jacobiNormSq 0 0 (k + 1)) ^ 2 := by
          field_simp

/-- For `g ∈ L²(-1, 1)` with `∫ g = 0`, the energy of the primitive of `g` for the weight
`(1 - x²)⁻¹`, as a real integral for the weight `1 - x²`. -/
private theorem lintegral_enorm_sq_primitive_eq
    (hg : MemLp g 2 (volume.restrict (Ioo (-1) 1))) (h0 : ∫ x in (-1 : ℝ)..1, g x = 0) :
    ∫⁻ x, ‖∫ t in (-1 : ℝ)..x, g t‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) =
      ENNReal.ofReal
        (∫ x, ((∫ t in (-1 : ℝ)..x, g t) / (1 - x ^ 2)) ^ 2 ∂jacobiMeasure 1 1) := by
  have hw (a b : ℝ) (f : ℝ → ℝ≥0∞) := lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (aemeasurable_jacobiWeight a b).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f
  rw [ofReal_integral_eq_lintegral_ofReal (memLp_primitive_div hg h0).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _), jacobiMeasure_def, jacobiMeasure_def, hw, hw]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have h₁ : 0 < 1 - x := sub_pos.2 hx.2
  have h₂ : 0 < 1 + x := by linarith [hx.1]
  simp only [Pi.mul_apply, Real.enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_one, Real.rpow_one,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  congr 1
  field_simp

private theorem natCast_mul_eq_ofReal (n : ℕ) :
    (n * (n + 1) : ℝ≥0∞) = ENNReal.ofReal (n * (n + 1)) := by
  norm_cast

/-- **The primitive of a function orthogonal to polynomials.** If `g` is orthogonal on `(-1, 1)` to
all polynomials of degree less than `n`, then its primitive `e` from `-1` satisfies
`n (n + 1) ∫ e(x)² / (1 - x²) dx ≤ ∫ g(x)² dx`. The weight `(1 - x²)⁻¹` is that of
`jacobiMeasure (-1) (-1)`. The constant is optimal, see
`mul_lintegral_enorm_sq_primitive_jacobi_eq`. If `g` is not square integrable, the right side is
infinite. -/
theorem mul_lintegral_enorm_sq_primitive_le
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1) 1)))
    (horth : ∀ q : ℝ[X], q.degree < n → ∫ x in (-1 : ℝ)..1, g x * q.eval x = 0) :
    (n * (n + 1) : ℝ≥0∞) * ∫⁻ x, ‖∫ t in (-1 : ℝ)..x, g t‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
      ∫⁻ x in Ioo (-1) 1, ‖g x‖ₑ ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  by_cases hg2 : MemLp g 2 (volume.restrict (Ioo (-1) 1))
  swap
  · rw [hg.memLp_two_iff_lintegral_enorm_sq_lt_top, not_lt_top_iff] at hg2
    exact hg2 ▸ le_top
  have h0 : ∫ x in (-1 : ℝ)..1, g x = 0 := by
    simpa using horth 1 (by simpa using hn)
  rw [lintegral_enorm_sq_primitive_eq hg2 h0,
    lintegral_congr fun x ↦ Real.enorm_sq_eq_ofReal_sq (g x),
    ← ofReal_integral_eq_lintegral_ofReal hg2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    natCast_mul_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_integral_sq_primitive_div_le hg2 horth h0)

/-- The inequality `mul_lintegral_enorm_sq_primitive_le` is an equality for the Legendre polynomial
`jacobi 0 0 n` of degree `n ≠ 0`. -/
theorem mul_lintegral_enorm_sq_primitive_jacobi_eq (hn : n ≠ 0) :
    (n * (n + 1) : ℝ≥0∞) *
        ∫⁻ x, ‖∫ t in (-1 : ℝ)..x, (jacobi 0 0 n).eval t‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) =
      ∫⁻ x in Ioo (-1 : ℝ) 1, ‖(jacobi (0 : ℝ) 0 n).eval x‖ₑ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have horth := integral_jacobi_mul_jacobi_jacobiMeasure (α := 0) (β := 0) (by norm_num)
    (by norm_num)
  have hg : MemLp (fun x ↦ (jacobi (0 : ℝ) 0 (m + 1)).eval x) 2
      (volume.restrict (Ioo (-1) 1)) := by
    rw [← jacobiMeasure_zero_zero]
    exact memLp_eval (isOrthogonalityMeasure_jacobiMeasure (by norm_num)
      (by norm_num)).integrable_pow (by norm_num) _
  have h0 : ∫ x in (-1 : ℝ)..1, (jacobi (0 : ℝ) 0 (m + 1)).eval x = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      ← jacobiMeasure_zero_zero]
    simpa using horth (m + 1) 0
  -- Only one term of Parseval's identity is nonzero.
  have hsum := (hasSum_sq_integral_mul_jacobi_div hg h0).unique
    (hasSum_single m fun k hk ↦ by rw [horth, ite_eq_right (by omega)]; simp)
  rw [horth, ite_eq_left rfl] at hsum
  have hsq : ∫ x in Ioo (-1) 1, (jacobi (0 : ℝ) 0 (m + 1)).eval x ^ 2 =
      jacobiNormSq 0 0 (m + 1) := by
    simpa only [← jacobiMeasure_zero_zero, sq, ite_true] using horth (m + 1) (m + 1)
  have hp := jacobiNormSq_pos (α := 0) (β := 0) (by norm_num) (by norm_num) (m + 1)
  rw [lintegral_enorm_sq_primitive_eq hg h0, lintegral_congr fun x ↦ Real.enorm_sq_eq_ofReal_sq _,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    natCast_mul_eq_ofReal, ← ENNReal.ofReal_mul (by positivity), hsum, hsq]
  congr 1
  push_cast
  field_simp
  ring

end TauCeti
