/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Multipole.Legendre
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Legendre.SchlafliLaplace
import TauCeti.Analysis.SpecialFunctions.Zonal.Radial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The leading terms of the multipole expansion

Let `ρ` be an integrable density on `ℝ³` vanishing outside the closed ball of radius `a`, and let
`u` be its Newtonian potential. By `TauCeti.hasSum_multipole`, for `‖x‖ > a`,

`u(x) = ∑ₗ (4π)⁻¹ ‖x‖^(-(l + 1)) ∫ ρ(y) ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖)) dy`.

This file computes the first two terms and bounds the remainder. With the total mass `M = ∫ ρ` and
the dipole moment `p = ∫ ρ(y) y dy`, the term `l = 0` is the **monopole** `M / (4π‖x‖)`, the
potential of a point mass at the origin, and the term `l = 1` is the **dipole**
`⟪x, p⟫ / (4π‖x‖³)`. The sum of the terms with `l < N` differs from `u(x)` by at most

`(4π)⁻¹ ‖ρ‖₁ aᴺ / (‖x‖ᴺ (‖x‖ - a))`,

so `u(x) = M / (4π‖x‖) + ⟪x, p⟫ / (4π‖x‖³) + O(‖x‖⁻³)` at infinity.

For a radial density every term with `l ≥ 1` vanishes, and the expansion reduces to the monopole.
This is Newton's theorem that a radial density acts outside its support as a point mass, proved in
every dimension in `TauCeti.integral_newtonianKernel_mul_radial_of_forall_lt_eq_zero`.

## Main statements

* `TauCeti.multipole_term_zero`, `TauCeti.multipole_term_one`: the monopole and dipole terms.
* `TauCeti.integral_fun_norm_mul_norm_pow_mul_legP_eq_zero`: the moments of a radial density of
  degree `l ≥ 1` vanish.
* `TauCeti.abs_integral_newtonianKernel_sub_sum_multipole_le`: the remainder after `N` terms.
* `TauCeti.isBigO_integral_newtonianKernel_sub_monopole_sub_dipole`: the potential agrees with its
  monopole and dipole terms up to `O(‖x‖⁻³)`.

## References

* O. D. Kellogg, *Foundations of Potential Theory*, Springer, 1929, Ch. V, §2, p. 124, and §7,
  Theorem V, p. 143.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The monopole term** of the multipole expansion: the term `l = 0` is `M / (4π‖x‖)`, where
`M = ∫ ρ` is the total mass. -/
theorem multipole_term_zero (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (4 * Real.pi)⁻¹ * (‖x‖ ^ (0 + 1))⁻¹ *
        ∫ y, ρ y * ‖y‖ ^ 0 * ((shiftedLegendre 0).map (Int.castRingHom ℝ)).eval
          ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2) =
      (∫ y, ρ y) / (4 * Real.pi * ‖x‖) := by
  simp only [shiftedLegendre_zero, Polynomial.map_one, eval_one, pow_zero, mul_one, zero_add,
    pow_one, div_eq_mul_inv, mul_inv]
  ring

/-- **The dipole term** of the multipole expansion: if `y ↦ ρ y • y` is integrable, the term
`l = 1` is `⟪x, p⟫ / (4π‖x‖³)`, where `p = ∫ ρ(y) y dy` is the dipole moment. -/
theorem multipole_term_one {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : Integrable fun y ↦ ρ y • y) (x : EuclideanSpace ℝ (Fin 3)) :
    (4 * Real.pi)⁻¹ * (‖x‖ ^ (1 + 1))⁻¹ *
        ∫ y, ρ y * ‖y‖ ^ 1 * ((shiftedLegendre 1).map (Int.castRingHom ℝ)).eval
          ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2) =
      ⟪x, ∫ y, ρ y • y⟫ / (4 * Real.pi * ‖x‖ ^ 3) := by
  have hpt (y : EuclideanSpace ℝ (Fin 3)) : ρ y * ‖y‖ ^ 1 *
      ((shiftedLegendre 1).map (Int.castRingHom ℝ)).eval ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2) =
        ‖x‖⁻¹ * ⟪x, ρ y • y⟫ := by
    rw [legP_one, real_inner_smul_right, pow_one]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have := norm_ne_zero_iff.2 hy
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_inner hρ, div_eq_mul_inv, mul_inv, pow_succ ‖x‖ 2, mul_inv]
  ring

/-- **The moments of a radial density vanish in positive degree.** For `l ≠ 0` and `x ≠ 0` in
`ℝ³`, the integral of `g(‖y‖) ‖y‖ˡ Pₗ(⟪x, y⟫ / (‖x‖ ‖y‖))` is zero, so only the monopole term of
the multipole expansion of a radial density survives. -/
theorem integral_fun_norm_mul_norm_pow_mul_legP_eq_zero (g : ℝ → ℝ) {l : ℕ} (hl : l ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ * ‖y‖ ^ l *
      ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2) = 0 := by
  simpa [zonalPolynomial_three, jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp,
    div_eq_inv_mul] using integral_fun_norm_mul_zonalPolynomial_eq_zero (μ := volume)
      (by norm_num : 3 ≠ 1) hl (fun r ↦ g r * r ^ l) hx

/-- **The remainder of the multipole expansion.** Let `ρ` be integrable on `ℝ³` and vanish where
`‖y‖ > a`. At every `x` with `‖x‖ > a`, the Newtonian potential of `ρ` differs from the sum of the
terms `l < N` of its multipole expansion by at most `(4π)⁻¹ ‖ρ‖₁ aᴺ / (‖x‖ᴺ (‖x‖ - a))`. -/
theorem abs_integral_newtonianKernel_sub_sum_multipole_le {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : Integrable ρ) {a : ℝ} (hsupp : ∀ y, a < ‖y‖ → ρ y = 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : a < ‖x‖) (N : ℕ) :
    |(∫ y, newtonianKernel 3 (x - y) * ρ y) -
        ∑ l ∈ Finset.range N, (4 * Real.pi)⁻¹ * (‖x‖ ^ (l + 1))⁻¹ *
          ∫ y, ρ y * ‖y‖ ^ l * ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval
            ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2)| ≤
      (4 * Real.pi)⁻¹ * (∫ y, |ρ y|) * (a ^ N / (‖x‖ ^ N * (‖x‖ - a))) := by
  rcases lt_or_ge a 0 with ha | ha
  · -- the density is zero
    have h0 : ρ = 0 := funext fun y ↦ hsupp y (ha.trans_le (norm_nonneg y))
    simp [h0]
  have hx0 : 0 < ‖x‖ := ha.trans_lt hx
  -- the `l`-th moment is at most `‖ρ‖₁ aˡ`
  have hmom (l : ℕ) : |∫ y, ρ y * ‖y‖ ^ l * ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval
      ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2)| ≤ (∫ y, |ρ y|) * a ^ l := by
    rw [← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hρ.abs.mul_const _) (ae_of_all _ fun y ↦ ?_)
    by_cases hy : ρ y = 0
    · simp [hy]
    have hya : ‖y‖ ≤ a := not_lt.1 (mt (hsupp y) hy)
    obtain ⟨ht₀, ht₁⟩ := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_norm]
    calc _ ≤ |ρ y| * a ^ l * 1 := by
          gcongr
          exact Real.abs_legP_le_one l ht₀ ht₁
      _ = _ := mul_one _
  -- so the terms are dominated by a geometric series of ratio `a / ‖x‖`
  have hgeom (l : ℕ) : ‖(4 * Real.pi)⁻¹ * (‖x‖ ^ (l + 1))⁻¹ *
      ∫ y, ρ y * ‖y‖ ^ l * ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval
        ((1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) / 2)‖ ≤
      (4 * Real.pi)⁻¹ * (∫ y, |ρ y|) * ‖x‖⁻¹ * (a / ‖x‖) ^ l := by
    have h4 : 0 ≤ (4 * Real.pi)⁻¹ * (‖x‖ ^ (l + 1))⁻¹ := by positivity
    rw [norm_mul, Real.norm_of_nonneg h4, Real.norm_eq_abs]
    calc _ ≤ (4 * Real.pi)⁻¹ * (‖x‖ ^ (l + 1))⁻¹ * ((∫ y, |ρ y|) * a ^ l) := by
          gcongr
          exact hmom l
      _ = _ := by
          rw [div_pow, pow_succ, mul_inv]
          ring
  have h := norm_sub_le_of_geometric_bound_of_hasSum ((div_lt_one hx0).2 hx) hgeom
    (hasSum_multipole hρ hsupp hx) N
  rw [norm_sub_rev, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  have hxa : ‖x‖ - a ≠ 0 := (sub_pos.2 hx).ne'
  have h1 : 1 - a / ‖x‖ = (‖x‖ - a) / ‖x‖ := by field_simp
  rw [h1, div_pow]
  field_simp

/-- **The potential to second order at infinity.** Let `ρ` be integrable on `ℝ³` and vanish where
`‖y‖ > a`. Its Newtonian potential is the sum of the monopole `M / (4π‖x‖)`, with `M = ∫ ρ`, and the
dipole `⟪x, p⟫ / (4π‖x‖³)`, with `p = ∫ ρ(y) y dy`, up to `O(‖x‖⁻³)` as `x → ∞`. -/
theorem isBigO_integral_newtonianKernel_sub_monopole_sub_dipole
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : Integrable ρ) {a : ℝ}
    (hsupp : ∀ y, a < ‖y‖ → ρ y = 0) :
    (fun x ↦ (∫ y, newtonianKernel 3 (x - y) * ρ y) - (∫ y, ρ y) / (4 * Real.pi * ‖x‖) -
        ⟪x, ∫ y, ρ y • y⟫ / (4 * Real.pi * ‖x‖ ^ 3))
      =O[cocompact (EuclideanSpace ℝ (Fin 3))] fun x ↦ (‖x‖ ^ 3)⁻¹ := by
  -- the first moment converges absolutely, as the support is bounded
  have hp : Integrable fun y ↦ ρ y • y := by
    refine (hρ.norm.mul_const a).mono' (hρ.1.smul aestronglyMeasurable_id) (ae_of_all _ fun y ↦ ?_)
    by_cases hy : ρ y = 0
    · simp [hy]
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (not_lt.1 (mt (hsupp y) hy)) (norm_nonneg _)
  refine IsBigO.of_bound ((4 * Real.pi)⁻¹ * (∫ y, |ρ y|) * (2 * a ^ 2)) ?_
  filter_upwards [(tendsto_norm_cocompact_atTop
    (E := EuclideanSpace ℝ (Fin 3))).eventually_gt_atTop (max 0 (2 * a))] with x hx
  obtain ⟨hx0, hxa⟩ := max_lt_iff.1 hx
  have hxa' : ‖x‖ / 2 ≤ ‖x‖ - a := by linarith
  have h := abs_integral_newtonianKernel_sub_sum_multipole_le hρ hsupp
    (by linarith : a < ‖x‖) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, multipole_term_zero, multipole_term_one hp,
    ← sub_sub] at h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine h.trans ?_
  rw [mul_assoc _ (2 * a ^ 2)]
  gcongr
  calc a ^ 2 / (‖x‖ ^ 2 * (‖x‖ - a)) ≤ a ^ 2 / (‖x‖ ^ 2 * (‖x‖ / 2)) := by gcongr
    _ = 2 * a ^ 2 * (‖x‖ ^ 3)⁻¹ := by field_simp

end TauCeti
