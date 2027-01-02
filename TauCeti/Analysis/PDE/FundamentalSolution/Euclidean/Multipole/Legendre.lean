/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.Legendre.SchlafliLaplace

/-!
# The exterior multipole expansion in Legendre polynomials

Let `ρ` be a density on `ℝ³`, integrable for a measure `μ` and vanishing outside the closed ball of
radius `a`. At every point `x` with `‖x‖ > a` its Newtonian potential is the sum of the **multipole
expansion**

`∫ ρ(y) / (4π‖x - y‖) dμ(y) = ∑ₗ (4π)⁻¹ ‖x‖^(-(l + 1)) ∫ ρ(y) ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖)) dμ(y)`,

with `Pₗ` the Legendre polynomial, Mathlib's `Polynomial.shiftedLegendre l` evaluated at
`(1 - t)/2`. At `y = 0` the argument of `Pₗ` is the junk value `0`, which is harmless: it
multiplies `‖y‖ˡ = 0` for `l ≥ 1`, and `P₀ = 1`. The measure `μ` is arbitrary: Lebesgue measure
gives a mass density, and a sum of point masses a discrete distribution such as a dipole.

## Main results

* `TauCeti.hasSum_inv_norm_sub_legP`: the expansion of the inverse distance,
  `‖x - y‖⁻¹ = ∑ₗ ‖x‖^(-(l + 1)) ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖))` for `‖y‖ < ‖x‖`, in every real inner
  product space.
* `TauCeti.norm_multipole_integrand_le`: the geometric bound on the integrand of the `l`-th term.
* `MeasureTheory.Integrable.hasSum_multipole`: the exterior multipole expansion of the Newtonian
  potential.

## Method

With `t = ⟪x, y⟫ / (‖x‖ ‖y‖) ∈ [-1, 1]` and `h = ‖y‖ / ‖x‖ < 1`, the law of cosines reads
`‖x - y‖ = ‖x‖ (1 - 2th + h²)^(1/2)`, and the generating function of the Legendre polynomials
(`Real.hasSum_legP_mul_pow_of_abs_le_one`) expands the inverse distance. The bound `|Pₗ| ≤ 1` on
`[-1, 1]` (`Real.abs_legP_le_one`) dominates the `l`-th term by
`|ρ(y)| (a / ‖x‖)ˡ / (4π‖x‖)` (`TauCeti.norm_multipole_integrand_le`), and the
series is integrated termwise (`MeasureTheory.hasSum_integral_of_dominated_convergence`).

## References

* O. D. Kellogg, *Foundations of Potential Theory*, Springer, 1929, Ch. V, §2, p. 124, and §7,
  Theorem V, p. 143.
-/

public section

noncomputable section

open MeasureTheory Polynomial
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The expansion of the inverse distance in Legendre polynomials**: for `‖y‖ < ‖x‖` in a real
inner product space, `‖x - y‖⁻¹ = ∑ₗ ‖x‖^(-(l + 1)) ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖))`.
In `ℝ³`, dividing by `4π` gives the Newtonian kernel. -/
theorem hasSum_inv_norm_sub_legP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hy : ‖y‖ < ‖x‖) :
    HasSum (fun l : ℕ ↦ (‖x‖ ^ (l + 1))⁻¹ * ‖y‖ ^ l *
        ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2))
      ‖x - y‖⁻¹ := by
  have hx : 0 < ‖x‖ := (norm_nonneg y).trans_lt hy
  have hxy : 0 < ‖x - y‖ := (sub_pos.2 hy).trans_le (norm_sub_norm_le x y)
  set t := ⟪x, y⟫ / (‖x‖ * ‖y‖)
  set h := ‖y‖ / ‖x‖
  obtain ⟨ht₀, ht₁⟩ : -1 ≤ t ∧ t ≤ 1 := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)
  have hh : |h| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hx]
    exact hy
  -- the law of cosines: `1 - 2th + h² = (‖x - y‖ / ‖x‖)²`
  have hth : t * h * ‖x‖ ^ 2 = ⟪x, y⟫ := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [h, t]
    · have : 0 < ‖y‖ := norm_pos_iff.2 hy0
      simp only [t, h]
      field_simp
  have hq : 1 - 2 * t * h + h ^ 2 = (‖x - y‖ / ‖x‖) ^ 2 := by
    rw [div_pow ‖x - y‖, norm_sub_sq_real, eq_div_iff (by positivity), ← hth]
    simp only [h]
    field_simp
  clear_value t
  convert (Real.hasSum_legP_mul_pow_of_abs_le_one ht₀ ht₁ hh).mul_left ‖x‖⁻¹ using 1
  · funext l
    simp only [h, div_pow, pow_succ]
    field_simp
  · rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, inv_div]
    field_simp

/-- **The geometric bound on the multipole terms.** In a real inner product space, if `m = 0` or
`‖y‖ ≤ a`, then `(4π)⁻¹ ‖x‖^(-(l + 1)) m ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖))` is at most
`(4π)⁻¹ ‖x‖⁻¹ (a / ‖x‖)ˡ |m|` in absolute value. -/
theorem norm_multipole_integrand_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) {y : E} {a m : ℝ} (hm : a < ‖y‖ → m = 0) (l : ℕ) :
    ‖(4 * Real.pi)⁻¹ * (‖x‖ ^ (l + 1))⁻¹ * (m * ‖y‖ ^ l *
        ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2))‖ ≤
      (4 * Real.pi)⁻¹ * ‖x‖⁻¹ * (a / ‖x‖) ^ l * |m| := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hya : ‖y‖ ≤ a := not_lt.1 (mt hm hm0)
  have ha : 0 ≤ a := (norm_nonneg y).trans hya
  obtain ⟨ht₀, ht₁⟩ := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_norm,
    abs_of_pos Real.pi_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc _ = (4 * Real.pi)⁻¹ * ‖x‖⁻¹ * (‖y‖ / ‖x‖) ^ l * |m| *
        |((shiftedLegendre l).map (Int.castRingHom ℝ)).eval
          ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2)| := by
        rw [div_pow, pow_succ, mul_inv]
        ring
    _ ≤ (4 * Real.pi)⁻¹ * ‖x‖⁻¹ * (a / ‖x‖) ^ l * |m| * 1 := by
        gcongr
        exact Real.abs_legP_le_one l ht₀ ht₁
    _ = _ := mul_one _

/-- **The exterior multipole expansion** (Kellogg, Ch. V, §§2 and 7): let `ρ` be integrable for a
measure `μ` on `ℝ³` and vanish where `‖y‖ > a`. At every `x` with `‖x‖ > a` the Newtonian potential
`∫ ρ(y) / (4π‖x - y‖) dμ(y)` is the sum over `l` of
`(4π)⁻¹ ‖x‖^(-(l + 1)) ∫ ρ(y) ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖)) dμ(y)`, with `Pₗ` the Legendre
polynomial. -/
theorem _root_.MeasureTheory.Integrable.hasSum_multipole
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : Integrable ρ μ) {a : ℝ} (hsupp : ∀ y, a < ‖y‖ → ρ y = 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : a < ‖x‖) :
    HasSum (fun l : ℕ ↦ (4 * Real.pi)⁻¹ * (‖x‖ ^ (l + 1))⁻¹ *
        ∫ y, ρ y * ‖y‖ ^ l * ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval
          ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2) ∂μ)
      (∫ y, newtonianKernel 3 (x - y) * ρ y ∂μ) := by
  set q := max a 0 / ‖x‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rcases (norm_nonneg x).eq_or_lt with h | h
    · simp [q, ← h]
    · exact (div_lt_one h).2 (max_lt hx h)
  set c := (4 * Real.pi)⁻¹ * ‖x‖⁻¹
  refine (hasSum_integral_of_dominated_convergence (fun l y ↦ c * q ^ l * |ρ y|)
    (fun l ↦ ?_) (fun l ↦ .of_forall fun y ↦
      norm_multipole_integrand_le x (fun h ↦ hsupp y ((le_max_left a 0).trans_lt h)) l)
    (.of_forall fun y ↦ ((summable_geometric_of_lt_one hq0 hq1).mul_left c).mul_right _) ?_
    (.of_forall fun y ↦ ?_)).congr_fun fun l ↦ (integral_const_mul _ _).symm
  · refine ((hρ.1.mul (continuous_norm.pow l).aestronglyMeasurable).mul
      (Measurable.aestronglyMeasurable ?_)).const_mul _
    exact (Polynomial.continuous (map (Int.castRingHom ℝ) (shiftedLegendre l))).measurable.comp
      (by fun_prop)
  · simp_rw [tsum_mul_right]
    exact hρ.abs.const_mul _
  · by_cases hy : ‖y‖ < ‖x‖
    · convert (hasSum_inv_norm_sub_legP hy).mul_left ((4 * Real.pi)⁻¹ * ρ y) using 1
      · funext l
        ring
      · rw [newtonianKernel_three, mul_inv]
        ring
    · simp [hsupp y (hx.trans_le (not_lt.1 hy))]

end TauCeti
