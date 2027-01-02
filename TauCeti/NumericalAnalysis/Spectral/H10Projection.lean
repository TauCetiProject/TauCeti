/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.SpecialFunctions.Jacobi.Primitive
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.NumericalAnalysis.Spectral.LegendreGalerkin

/-!
# The `H¹₀` projection onto polynomials

The `H¹₀` projection of degree `N` of a function `u` on `[-1, 1]` is the polynomial `p` of degree at
most `N` with `p(±1) = 0` and

`∫ (u' - p') q' = 0` for all polynomials `q` of degree at most `N` with `q(±1) = 0`.

It is the Ritz projection for `-u''` with Dirichlet conditions, and the standard comparison function
in the error analysis of polynomial Galerkin and collocation methods.

This file proves that the projection exists and is unique, and reduces its error to the
approximation of `u'` by polynomials without boundary conditions. If `u(±1) = 0`, then the
orthogonality extends to all polynomials of degree less than `N` in the place of `q'`, because these
differ from the derivatives `q'` only by constants. So `p'` is the best approximation of `u'` in
`L²(-1, 1)` by polynomials of degree less than `N`, and the error itself satisfies

`N (N + 1) ∫ (u - p)² / (1 - x²) ≤ ∫ (u' - p')²`.

The gain of a power of `N` is what the Aubin–Nitsche duality argument gives in `L²(-1, 1)`; here it
comes from the inequality `TauCeti.mul_lintegral_enorm_sq_primitive_le` and holds in the stronger
norm with the weight `(1 - x²)⁻¹`. The error bounds are stated in `ℝ≥0∞` and assume no
integrability of `u'`: if the right side is infinite, there is nothing to prove.

## Main definitions

* `TauCeti.IsH10Projection N u p`: `p` is the `H¹₀` projection of `u` of degree `N`.

## Main statements

* `TauCeti.existsUnique_isH10Projection`: existence and uniqueness, if `u'` is integrable.
* `TauCeti.IsH10Projection.integral_deriv_sub_mul_eval_eq_zero`: `u' - p'` is orthogonal to all
  polynomials of degree less than `N`.
* `TauCeti.IsH10Projection.lintegral_enorm_sq_deriv_sub_le`: `p'` is the best approximation of `u'`
  in `L²(-1, 1)` by polynomials of degree less than `N`.
* `TauCeti.IsH10Projection.mul_lintegral_enorm_sq_sub_jacobiMeasure_le`,
  `TauCeti.IsH10Projection.mul_lintegral_enorm_sq_sub_le`: the bound of the error by its derivative,
  with the weight `(1 - x²)⁻¹` and in `L²(-1, 1)`.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, 2011, (3.282) and Theorem 3.38, p. 124.
* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in Single
  Domains*, Springer, 2006, (5.4.29)–(5.4.30), p. 288.
-/

public section

open MeasureTheory Polynomial Set
open TauCeti.OrthogonalPolynomials
open scoped ENNReal

namespace TauCeti

variable {N : ℕ} {u : ℝ → ℝ} {p q : ℝ[X]}

/-- `p` is the `H¹₀` projection of `u` onto the polynomials of degree at most `N` that vanish at
`±1`: it is such a polynomial, and `∫ (u' - p') q' = 0` over `(-1, 1)` for every such polynomial
`q`. -/
def IsH10Projection (N : ℕ) (u : ℝ → ℝ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ N ∧ p.eval (-1) = 0 ∧ p.eval 1 = 0 ∧ ∀ q : ℝ[X], q.natDegree ≤ N →
    q.eval (-1) = 0 → q.eval 1 = 0 →
      ∫ x in (-1 : ℝ)..1, (deriv u x - (derivative p).eval x) * (derivative q).eval x = 0

/-- The `H¹₀` projection, unfolded. -/
theorem isH10Projection_iff :
    IsH10Projection N u p ↔
      p.natDegree ≤ N ∧ p.eval (-1) = 0 ∧ p.eval 1 = 0 ∧ ∀ q : ℝ[X], q.natDegree ≤ N →
        q.eval (-1) = 0 → q.eval 1 = 0 →
          ∫ x in (-1 : ℝ)..1, (deriv u x - (derivative p).eval x) * (derivative q).eval x = 0 :=
  Iff.rfl

/-! ### Existence and uniqueness -/

private theorem intervalIntegrable_deriv_mul_eval (hu : IntervalIntegrable (deriv u) volume (-1) 1)
    (q : ℝ[X]) : IntervalIntegrable (fun x ↦ deriv u x * q.eval x) volume (-1) 1 :=
  hu.mul_continuousOn q.continuous.continuousOn

/-- **The `H¹₀` projection exists and is unique** for every function whose derivative is integrable
on `(-1, 1)`. -/
theorem existsUnique_isH10Projection (N : ℕ) (hu : IntervalIntegrable (deriv u) volume (-1) 1) :
    ∃! p, IsH10Projection N u p := by
  let ℓ : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun q := ∫ x in (-1 : ℝ)..1, deriv u x * (derivative q).eval x
      map_add' q r := by
        simp only [derivative_add, eval_add, mul_add]
        exact intervalIntegral.integral_add (intervalIntegrable_deriv_mul_eval hu _)
          (intervalIntegrable_deriv_mul_eval hu _)
      map_smul' c q := by
        simp only [derivative_smul, eval_smul, smul_eq_mul, mul_left_comm _ c,
          intervalIntegral.integral_const_mul, RingHom.id_apply] }
  refine (existsUnique_congr fun p ↦ ?_).1 (existsUnique_galerkin_linearMap le_rfl N ℓ)
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun q _ _ _ ↦ ?_
  simp only [sub_mul, zero_mul, add_zero]
  rw [intervalIntegral.integral_sub (intervalIntegrable_deriv_mul_eval hu _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), sub_eq_zero, eq_comm]
  simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]

/-- A polynomial is its own `H¹₀` projection if and only if it has degree at most `N` and vanishes
at `±1`. -/
@[simp]
theorem isH10Projection_eval_iff :
    IsH10Projection N (fun x ↦ p.eval x) p ↔
      p.natDegree ≤ N ∧ p.eval (-1) = 0 ∧ p.eval 1 = 0 := by
  simp [isH10Projection_iff]

namespace IsH10Projection

/-- The `H¹₀` projection has degree at most `N`. -/
theorem natDegree_le (h : IsH10Projection N u p) : p.natDegree ≤ N :=
  h.1

/-- The `H¹₀` projection vanishes at `-1`. -/
theorem eval_neg_one (h : IsH10Projection N u p) : p.eval (-1) = 0 :=
  h.2.1

/-- The `H¹₀` projection vanishes at `1`. -/
theorem eval_one (h : IsH10Projection N u p) : p.eval 1 = 0 :=
  h.2.2.1

/-- The error of the `H¹₀` projection is orthogonal to the trial space in the `H¹` seminorm. -/
theorem integral_deriv_sub_mul_derivative_eq_zero (h : IsH10Projection N u p)
    (hq : q.natDegree ≤ N) (hq₁ : q.eval (-1) = 0) (hq₂ : q.eval 1 = 0) :
    ∫ x in (-1 : ℝ)..1, (deriv u x - (derivative p).eval x) * (derivative q).eval x = 0 :=
  h.2.2.2 q hq hq₁ hq₂

/-- The derivative of the `H¹₀` projection has degree less than `N`. -/
theorem degree_derivative_lt (h : IsH10Projection N u p) : (derivative p).degree < N := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (Polynomial.degree_derivative_lt hp).trans_le (natDegree_le_iff_degree_le.1 h.1)

end IsH10Projection

/-- Every polynomial of degree less than `N` differs by a constant from the derivative of a
polynomial of degree at most `N` that vanishes at `±1`. -/
private theorem exists_eq_derivative_add_C (hq : q.degree < N) :
    ∃ (r : ℝ[X]) (c : ℝ), r.natDegree ≤ N ∧ r.eval (-1) = 0 ∧ r.eval 1 = 0 ∧
      q = derivative r + C c := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, 0, by simp⟩
  obtain ⟨Q, rfl⟩ := derivative_surjective q
  have hQ : Q.natDegree ≤ N := by
    have h := (natDegree_lt_iff_degree_lt hq0).2 hq
    rw [natDegree_derivative] at h
    omega
  have hN : 1 ≤ N := by
    have h := (natDegree_lt_iff_degree_lt hq0).2 hq
    omega
  refine ⟨Q - (C (Q.eval (-1)) + C ((Q.eval 1 - Q.eval (-1)) / 2) * (X + 1)),
    (Q.eval 1 - Q.eval (-1)) / 2, ?_, by simp, by simp; ring, by simp⟩
  refine (natDegree_sub_le _ _).trans (max_le hQ (le_trans ?_ hN))
  compute_degree

/-! ### The derivative of the projection -/

/-- The fundamental theorem of calculus for the error `u - p`. -/
private theorem integral_deriv_sub_eval (hc : ContinuousOn u (Icc (-1) 1))
    (hd : DifferentiableOn ℝ u (Ioo (-1) 1))
    (hi : IntervalIntegrable (deriv u) volume (-1) 1) (p : ℝ[X]) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..x, (deriv u t - (derivative p).eval t) =
      (u x - p.eval x) - (u (-1) - p.eval (-1)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x ↦ u x - p.eval x) hx.1
    ((hc.mono (Icc_subset_Icc_right hx.2)).sub p.continuous.continuousOn) (fun t ht ↦ ?_) ?_
  · exact ((hd t ⟨ht.1, ht.2.trans_le hx.2⟩).differentiableAt
      (Ioo_mem_nhds ht.1 (ht.2.trans_le hx.2))).hasDerivAt.sub (p.hasDerivAt t)
  · exact (hi.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hx.2)).sub
      ((derivative p).continuous.intervalIntegrable _ _)

/-- **The derivative of the error of the `H¹₀` projection is orthogonal to all polynomials of degree
less than `N`**, for `u` with equal values at `±1`. So `p'` is the orthogonal projection of `u'`
onto these polynomials, without any condition at `±1`. -/
theorem IsH10Projection.integral_deriv_sub_mul_eval_eq_zero (h : IsH10Projection N u p)
    (hc : ContinuousOn u (Icc (-1) 1)) (hd : DifferentiableOn ℝ u (Ioo (-1) 1))
    (hu : u (-1) = u 1) (hi : IntervalIntegrable (deriv u) volume (-1) 1) (hq : q.degree < N) :
    ∫ x in (-1 : ℝ)..1, (deriv u x - (derivative p).eval x) * q.eval x = 0 := by
  obtain ⟨r, c, hr, hr₁, hr₂, rfl⟩ := exists_eq_derivative_add_C hq
  have hi' := hi.sub ((derivative p).continuous.intervalIntegrable _ _)
  simp only [eval_add, eval_C, mul_add]
  rw [intervalIntegral.integral_add
      (hi'.mul_continuousOn (derivative r).continuous.continuousOn) (hi'.mul_const c),
    h.integral_deriv_sub_mul_derivative_eq_zero hr hr₁ hr₂, intervalIntegral.integral_mul_const,
    integral_deriv_sub_eval hc hd hi p (right_mem_Icc.2 (by norm_num)), h.eval_one,
    h.eval_neg_one, hu]
  simp

/-- The error of the derivative is square integrable as soon as `u' - q` is, for one polynomial
`q`. -/
private theorem memLp_deriv_sub_eval (hq : MemLp (fun x ↦ deriv u x - q.eval x) 2
    (volume.restrict (Ioo (-1) 1))) (r : ℝ[X]) :
    MemLp (fun x ↦ deriv u x - r.eval x) 2 (volume.restrict (Ioo (-1) 1)) := by
  have hr : MemLp (fun x ↦ (q - r).eval x) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    rw [← jacobiMeasure_zero_zero]
    exact memLp_eval (isOrthogonalityMeasure_jacobiMeasure (by norm_num)
      (by norm_num)).integrable_pow (by norm_num) _
  convert hq.add hr using 2 with x
  simp

private theorem intervalIntegrable_deriv (hq : MemLp (fun x ↦ deriv u x - q.eval x) 2
    (volume.restrict (Ioo (-1) 1))) : IntervalIntegrable (deriv u) volume (-1) 1 := by
  simpa using intervalIntegrable_of_integrable_restrict_Ioo
    ((memLp_deriv_sub_eval hq 0).integrable one_le_two)
    (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))

private theorem aestronglyMeasurable_deriv_sub_eval (u : ℝ → ℝ) (q : ℝ[X]) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x ↦ deriv u x - q.eval x) μ :=
  ((measurable_deriv u).sub q.continuous.measurable).aestronglyMeasurable

/-- **Best approximation of the derivative.** For `u` with equal values at `±1`, the derivative of
the `H¹₀` projection is at least as close to `u'` in `L²(-1, 1)` as any polynomial of degree less
than `N`. For `q = 0` this is the stability `‖u' - p'‖ ≤ ‖u'‖`. -/
theorem IsH10Projection.lintegral_enorm_sq_deriv_sub_le (h : IsH10Projection N u p)
    (hc : ContinuousOn u (Icc (-1) 1)) (hd : DifferentiableOn ℝ u (Ioo (-1) 1))
    (hu : u (-1) = u 1) (hq : q.degree < N) :
    ∫⁻ x in Ioo (-1) 1, ‖deriv u x - (derivative p).eval x‖ₑ ^ 2 ≤
      ∫⁻ x in Ioo (-1) 1, ‖deriv u x - q.eval x‖ₑ ^ 2 := by
  by_cases hq2 : MemLp (fun x ↦ deriv u x - q.eval x) 2 (volume.restrict (Ioo (-1) 1))
  swap
  · rw [(aestronglyMeasurable_deriv_sub_eval u q _).memLp_two_iff_lintegral_enorm_sq_lt_top,
      not_lt_top_iff] at hq2
    exact hq2 ▸ le_top
  have hp2 := memLp_deriv_sub_eval hq2 (derivative p)
  have hr2 := memLp_deriv_sub_eval hq2 q |>.sub hp2
  have horth := h.integral_deriv_sub_mul_eval_eq_zero hc hd hu (intervalIntegrable_deriv hq2)
    ((degree_sub_le _ _).trans_lt (max_lt h.degree_derivative_lt hq))
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at horth
  have hadd := hp2.integral_add_sq hr2
  simp only [Pi.sub_apply, sub_sub_sub_cancel_left, ← eval_sub, horth] at hadd
  simp only [Real.enorm_sq_eq_ofReal_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hp2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hq2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : 0 ≤ ∫ x in Ioo (-1 : ℝ) 1, (derivative p - q).eval x ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hE : ∫ x in Ioo (-1 : ℝ) 1, (deriv u x - q.eval x) ^ 2 =
      ∫ x in Ioo (-1 : ℝ) 1,
        (deriv u x - (derivative p).eval x + (derivative p - q).eval x) ^ 2 := by
    simp
  linarith

/-- **The error of the `H¹₀` projection is bounded by its derivative, with a gain of a power of
`N`.** For `u(±1) = 0`, `N (N + 1) ∫ (u - p)² / (1 - x²) ≤ ∫ (u' - p')²` over `(-1, 1)`. The weight
`(1 - x²)⁻¹` is that of `jacobiMeasure (-1) (-1)`. -/
theorem IsH10Projection.mul_lintegral_enorm_sq_sub_jacobiMeasure_le (h : IsH10Projection N u p)
    (hc : ContinuousOn u (Icc (-1) 1)) (hd : DifferentiableOn ℝ u (Ioo (-1) 1))
    (hu₁ : u (-1) = 0) (hu₂ : u 1 = 0) :
    (N * (N + 1) : ℝ≥0∞) * ∫⁻ x, ‖u x - p.eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
      ∫⁻ x in Ioo (-1) 1, ‖deriv u x - (derivative p).eval x‖ₑ ^ 2 := by
  have hm := aestronglyMeasurable_deriv_sub_eval u (derivative p)
    (volume.restrict (Ioo (-1) 1))
  by_cases hp2 : MemLp (fun x ↦ deriv u x - (derivative p).eval x) 2
    (volume.restrict (Ioo (-1) 1))
  swap
  · rw [hm.memLp_two_iff_lintegral_enorm_sq_lt_top, not_lt_top_iff] at hp2
    exact hp2 ▸ le_top
  have hi := intervalIntegrable_deriv hp2
  convert mul_lintegral_enorm_sq_primitive_le hm fun q hq ↦
    h.integral_deriv_sub_mul_eval_eq_zero hc hd (hu₁.trans hu₂.symm) hi hq using 2
  refine lintegral_congr_ae ((ae_mem_Ioo_jacobiMeasure _ _).mono fun x hx ↦ ?_)
  simp only [integral_deriv_sub_eval hc hd hi p (Ioo_subset_Icc_self hx), hu₁, h.eval_neg_one,
    sub_zero]

/-- **The error of the `H¹₀` projection in `L²(-1, 1)`.** For `u(±1) = 0`,
`N (N + 1) ∫ (u - p)² ≤ ∫ (u' - p')²` over `(-1, 1)`. -/
theorem IsH10Projection.mul_lintegral_enorm_sq_sub_le (h : IsH10Projection N u p)
    (hc : ContinuousOn u (Icc (-1) 1)) (hd : DifferentiableOn ℝ u (Ioo (-1) 1))
    (hu₁ : u (-1) = 0) (hu₂ : u 1 = 0) :
    (N * (N + 1) : ℝ≥0∞) * ∫⁻ x in Ioo (-1) 1, ‖u x - p.eval x‖ₑ ^ 2 ≤
      ∫⁻ x in Ioo (-1) 1, ‖deriv u x - (derivative p).eval x‖ₑ ^ 2 := by
  refine le_trans ?_ (h.mul_lintegral_enorm_sq_sub_jacobiMeasure_le hc hd hu₁ hu₂)
  rw [← jacobiMeasure_zero_zero]
  gcongr
  exact antitone_jacobiMeasure_self (by norm_num)

end TauCeti
