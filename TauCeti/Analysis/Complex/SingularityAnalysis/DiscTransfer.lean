/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.SpecialFunctions.Integrals.AddAbsRpow
import TauCeti.Topology.Circle.Metric

/-!
# Coefficients of functions with a large singularity at `1`, without continuation

The transfer theorems of singularity analysis bound the Taylor coefficients `aₙ` of a function `f`
that is holomorphic in a Δ-domain, beyond the unit disc, from its size near `1`. When the
singularity is large, no continuation is needed: if `∑ aₙ zⁿ = f z` on the open unit disc and
`‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` there for some `α > 1`, then `aₙ = O(n ^ (α - 1))`
(`TauCeti.coeff_isBigO_of_norm_le_on_ball`; Flajolet–Sedgewick, Note VI.10). Holomorphy of `f` on
the disc is not a hypothesis, since it follows from the convergence of the series. The order is that
of the coefficients of `(1 - z) ^ (-α)` itself. For values in any complex seminormed space,
`TauCeti.norm_coeff_le_of_norm_le_on_ball` gives the bound
`‖aₙ‖ ≤ e (1 + π) ^ α / (π (α - 1)) * C * (n + 1) ^ (α - 1)` for every `n`.

The proof is Cauchy's estimate in `L¹` form
(`TauCeti.norm_mul_abs_pow_le_integral_norm_circleMap`) on the circle of radius `n / (n + 1)`,
together with the bound
`∫ θ in 0..2π, ‖1 - r e^{iθ}‖ ^ (-α) ≤ 2 (1 + π) ^ α / (α - 1) * (1 - r) ^ (1 - α)` for `0 ≤ r < 1`
(`TauCeti.integral_norm_one_sub_circleMap_rpow_neg_le`), which follows from the comparison
`1 - r + |θ| ≤ (1 + π) ‖1 - r e^{iθ}‖` for `|θ| ≤ π`
(`TauCeti.one_sub_add_abs_le_mul_norm_one_sub_circleMap`).

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note VI.10, p. 392.
-/

public section

open Asymptotics Filter Metric
open scoped Real

namespace TauCeti

/-- For `r ≥ 0` and `|θ| ≤ π`, the distance from `1` to `r e^{iθ}` dominates `1 - r + |θ|` up to
the factor `1 + π`. -/
theorem one_sub_add_abs_le_mul_norm_one_sub_circleMap {r θ : ℝ} (hr : 0 ≤ r) (hθ : |θ| ≤ π) :
    1 - r + |θ| ≤ (1 + π) * ‖1 - circleMap 0 r θ‖ := by
  have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_nonneg hr]
  -- The radial part, and the same bound for the distance from `r e^{iθ}` to `e^{iθ}`.
  have habs : |1 - r| ≤ ‖1 - circleMap 0 r θ‖ := by
    simpa only [norm_one, hnorm] using abs_norm_sub_norm_le (1 : ℂ) (circleMap 0 r θ)
  have hradial : dist (circleMap 0 r θ) (circleMap 0 1 θ) = |1 - r| := by
    rw [dist_comm, dist_eq_norm, circleMap_zero, circleMap_zero, ← sub_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  -- The angular part: the arc `|θ|` is at most `π / 2` times the chord from `1` to `e^{iθ}`.
  have harc : |θ| ≤ π / 2 * dist (circleMap 0 1 θ) 1 := by
    simpa [circleMap_zero] using
      abs_mul_abs_sub_le_pi_div_two_mul_dist_circleMap 0 1 (θ := θ) (θ' := 0) (by simpa using hθ)
  have hchord : dist (circleMap 0 1 θ) 1 ≤ 2 * ‖1 - circleMap 0 r θ‖ := by
    have := dist_triangle_left (circleMap 0 1 θ) 1 (circleMap 0 r θ)
    rw [hradial, dist_comm, dist_comm (circleMap 0 r θ), dist_eq_norm (1 : ℂ) (circleMap 0 r θ)]
      at this
    rw [dist_comm]
    linarith
  calc 1 - r + |θ|
      ≤ ‖1 - circleMap 0 r θ‖ + π / 2 * (2 * ‖1 - circleMap 0 r θ‖) :=
        add_le_add ((le_abs_self _).trans habs) (harc.trans (by gcongr))
    _ = (1 + π) * ‖1 - circleMap 0 r θ‖ := by ring

/-- For `α > 1` and `0 ≤ r < 1`, the integral of `‖1 - z‖ ^ (-α)` over the angle of the circle of
radius `r` about `0` is `O((1 - r) ^ (1 - α))`, with the explicit constant
`2 (1 + π) ^ α / (α - 1)`. -/
theorem integral_norm_one_sub_circleMap_rpow_neg_le {α r : ℝ} (hα : 1 < α) (hr : 0 ≤ r)
    (hr1 : r < 1) :
    ∫ θ in 0..2 * π, ‖1 - circleMap 0 r θ‖ ^ (-α) ≤
      2 * (1 + π) ^ α / (α - 1) * (1 - r) ^ (1 - α) := by
  have hδ : 0 < 1 - r := sub_pos.2 hr1
  have hπ : 0 < 1 + π := by positivity
  have hcont : Continuous fun θ : ℝ ↦ (1 - r + |θ|) ^ (-α) :=
    (continuous_const.add continuous_abs).rpow_const fun θ ↦
      Or.inl (add_pos_of_pos_of_nonneg hδ (abs_nonneg θ)).ne'
  -- Integrate over the period `[-π, π]` centred at the singular direction.
  have hper : Function.Periodic (fun θ ↦ ‖1 - circleMap 0 r θ‖ ^ (-α)) (2 * π) := fun θ ↦ by
    simp only [periodic_circleMap 0 r θ]
  have hshift : ∫ θ in 0..2 * π, ‖1 - circleMap 0 r θ‖ ^ (-α) =
      ∫ θ in -π..π, ‖1 - circleMap 0 r θ‖ ^ (-α) := by
    have h := hper.intervalIntegral_add_eq 0 (-π)
    rwa [zero_add, show -π + 2 * π = π by ring] at h
  have hpoint (θ : ℝ) (hθ : θ ∈ Set.Ioc (-π) π) :
      ‖‖1 - circleMap 0 r θ‖ ^ (-α)‖ ≤ (1 + π) ^ α * (1 - r + |θ|) ^ (-α) := by
    have hpos : 0 < 1 - r + |θ| := add_pos_of_pos_of_nonneg hδ (abs_nonneg θ)
    have hle := one_sub_add_abs_le_mul_norm_one_sub_circleMap hr (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
    have h := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -α ≤ 0)
    rw [Real.mul_rpow hπ.le (norm_nonneg _), Real.rpow_neg hπ.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hπ _)] at h
    rwa [Real.norm_of_nonneg (by positivity)]
  rw [hshift]
  calc ∫ θ in -π..π, ‖1 - circleMap 0 r θ‖ ^ (-α)
      ≤ ∫ θ in -π..π, (1 + π) ^ α * (1 - r + |θ|) ^ (-α) :=
        (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le
          (by linarith [Real.pi_pos]) (.of_forall hpoint)
          ((hcont.const_mul _).intervalIntegrable _ _))
    _ ≤ (1 + π) ^ α * (2 * ((1 - r) ^ (-α + 1) / -(-α + 1))) := by
        rw [intervalIntegral.integral_const_mul]
        gcongr
        exact integral_add_abs_rpow_le_of_lt_neg_one hδ (by linarith) _ _
    _ = 2 * (1 + π) ^ α / (α - 1) * (1 - r) ^ (1 - α) := by
        rw [show -(-α + 1) = α - 1 by ring, show -α + 1 = 1 - α by ring]
        ring

/-- The angle integral of `‖f‖` over the circle of radius `r < 1`, for `f` of size
`C ‖1 - z‖ ^ (-α)` on the open unit disc. No measurability of `f` is needed, since the majorant is
continuous. -/
private theorem integral_norm_circleMap_le_of_norm_le_on_ball {E : Type*}
    [SeminormedAddCommGroup E] {f : ℂ → E} {α C r : ℝ} (hα : 1 < α)
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in 0..2 * π, ‖f (circleMap 0 r θ)‖ ≤
      C * (2 * (1 + π) ^ α / (α - 1) * (1 - r) ^ (1 - α)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hC 0 (by simp))
  have hmem (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr]
  have hne (θ : ℝ) : ‖1 - circleMap 0 r θ‖ ≠ 0 := fun h ↦ by
    have h1 := hmem θ
    rw [← sub_eq_zero.1 (norm_eq_zero.1 h), mem_ball_zero_iff, norm_one] at h1
    exact lt_irrefl _ h1
  have hcont : Continuous fun θ ↦ C * ‖1 - circleMap 0 r θ‖ ^ (-α) :=
    ((continuous_const.sub (continuous_circleMap 0 r)).norm.rpow_const
      fun θ ↦ Or.inl (hne θ)).const_mul _
  calc ∫ θ in 0..2 * π, ‖f (circleMap 0 r θ)‖
      ≤ ∫ θ in 0..2 * π, C * ‖1 - circleMap 0 r θ‖ ^ (-α) :=
        (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le
          Real.two_pi_pos.le (.of_forall fun θ _ ↦ by
            rw [norm_norm]; exact hC _ (hmem θ)) (hcont.intervalIntegrable _ _))
    _ ≤ C * (2 * (1 + π) ^ α / (α - 1) * (1 - r) ^ (1 - α)) := by
        rw [intervalIntegral.integral_const_mul]
        gcongr
        exact integral_norm_one_sub_circleMap_rpow_neg_le hα hr hr1

/-- **Explicit coefficient bound for a large singularity at `1`.** If `∑ zⁿ • aₙ` converges to `f z`
on the open unit disc and `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` there, for some `α > 1`, then
`‖aₙ‖ ≤ e (1 + π) ^ α / (π (α - 1)) * C * (n + 1) ^ (α - 1)` for every `n`. The values lie in any
complex seminormed space, complete or not. -/
theorem norm_coeff_le_of_norm_le_on_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : ℕ → E} {α C : ℝ} (hα : 1 < α)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) (n : ℕ) :
    ‖a n‖ ≤ Real.exp 1 * (1 + π) ^ α / (π * (α - 1)) * C * (n + 1 : ℝ) ^ (α - 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set r : ℝ := n / (n + 1) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hn).2 (lt_add_one _)
  have hδ : 1 - r = (n + 1 : ℝ)⁻¹ := by
    rw [hr_def]
    field_simp
    ring
  -- On the circle of radius `r = n / (n + 1)` the factor `r ^ n` costs at most `e`.
  have hpow : 1 ≤ Real.exp 1 * r ^ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hinv : (1 + (n : ℝ)⁻¹) * r = 1 := by
      rw [hr_def]
      field_simp
    calc (1 : ℝ) = (1 + (n : ℝ)⁻¹) ^ n * r ^ n := by rw [← mul_pow, hinv, one_pow]
      _ ≤ Real.exp 1 * r ^ n := by
        gcongr
        exact Real.one_add_inv_pow_le_exp
  have hmean := integral_norm_circleMap_le_of_norm_le_on_ball hα hC hr0 hr1
  rw [hδ, Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, neg_sub] at hmean
  have hcoeff := norm_mul_abs_pow_le_integral_norm_circleMap
    (by rwa [abs_of_nonneg hr0] : |r| < 1) ha n
  rw [abs_of_nonneg hr0] at hcoeff
  have hα' : α - 1 ≠ 0 := by linarith
  calc ‖a n‖ ≤ ‖a n‖ * (Real.exp 1 * r ^ n) := le_mul_of_one_le_right (norm_nonneg _) hpow
    _ = Real.exp 1 * (‖a n‖ * r ^ n) := by ring
    _ ≤ Real.exp 1 * ((2 * π)⁻¹ *
          (C * (2 * (1 + π) ^ α / (α - 1) * (n + 1 : ℝ) ^ (α - 1)))) :=
        mul_le_mul_of_nonneg_left
          (hcoeff.trans (mul_le_mul_of_nonneg_left hmean (by positivity))) (Real.exp_pos 1).le
    _ = Real.exp 1 * (1 + π) ^ α / (π * (α - 1)) * C * (n + 1 : ℝ) ^ (α - 1) := by
        field_simp

/-- **Transfer for large exponents without continuation** (Flajolet–Sedgewick, Note VI.10): if
`f z = ∑ aₙ zⁿ` satisfies `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` on the whole open unit disc, for some
`α > 1`, then `aₙ = O(n ^ (α - 1))`. -/
theorem coeff_isBigO_of_norm_le_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ} {α C : ℝ} (hα : 1 < α)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    a =O[atTop] fun n ↦ (n : ℝ) ^ (α - 1) := by
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hC 0 (by simp))
  have : 0 < α - 1 := sub_pos.2 hα
  set K : ℝ := Real.exp 1 * (1 + π) ^ α / (π * (α - 1)) * C
  refine IsBigO.of_bound (K * 2 ^ (α - 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖a n‖ ≤ K * (n + 1 : ℝ) ^ (α - 1) :=
        norm_coeff_le_of_norm_le_on_ball hα
          (fun z hz ↦ by simpa only [smul_eq_mul, mul_comm] using ha z hz) hC n
    _ ≤ K * (2 * n : ℝ) ^ (α - 1) := by
        gcongr
        linarith
    _ = K * 2 ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
        rw [Real.mul_rpow zero_le_two (by linarith), mul_assoc K]

end TauCeti
