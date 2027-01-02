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
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Polynomial.L1Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.SpecialFunctions.Integrals.AddAbsRpow
import TauCeti.Topology.Algebra.Polynomial.HasSum
import TauCeti.Topology.Circle.Metric

/-!
# Coefficients of functions with large singularities on the unit circle, without continuation

The transfer theorems of singularity analysis bound the Taylor coefficients `aₙ` of a function `f`
that is holomorphic in a Δ-domain, beyond the unit disc, from its size near `1`. When the
singularity is large, no continuation is needed: if `∑ zⁿ • aₙ = f z` on the open unit disc and
`‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` there for some `α > 1`, then `aₙ = O(n ^ (α - 1))`
(`TauCeti.coeff_isBigO_of_norm_le_on_ball`; Flajolet–Sedgewick, Note VI.10). Holomorphy of `f` on
the disc is not a hypothesis. The order is that of the coefficients of `(1 - z) ^ (-α)` itself. The
values lie in any complex seminormed space `E`. If `E` is a Banach space, then convergence of the
series makes `f` holomorphic on the disc; if `E` is not complete, `f` need not have a derivative in
`E`, and only its composition with the map of `E` into its completion is holomorphic there. The
theorem `TauCeti.norm_coeff_le_of_norm_le_on_ball` gives the explicit bound
`‖aₙ‖ ≤ e (1 + π) ^ α / (π (α - 1)) * C * (n + 1) ^ (α - 1)` for every `n`.

The proof is Cauchy's estimate in `L¹` form
(`TauCeti.norm_mul_abs_pow_le_integral_norm_circleMap`) on the circle of radius `n / (n + 1)`,
together with the bound
`∫ θ in 0..2π, ‖1 - r e^{iθ}‖ ^ (-α) ≤ 2 (1 + π) ^ α / (α - 1) * (1 - r) ^ (1 - α)` for `0 ≤ r < 1`
(`TauCeti.integral_norm_one_sub_circleMap_rpow_neg_le`), which follows from the comparison
`1 - r + |θ| ≤ (1 + π) ‖1 - r e^{iθ}‖` for `|θ| ≤ π`
(`TauCeti.one_sub_add_abs_le_mul_norm_one_sub_circleMap` in `TauCeti.Topology.Circle.Metric`).

The same estimate holds for every measurable scale `U` that is regularly varying at `∞` with index
`α > 1`, such as `U x = x ^ α * (log x) ^ β`: if `f` is bounded on the disc away from `1` and
`‖f z‖ ≤ B U(1/|1 - z|)` as `z → 1` in it, then `‖aₙ‖ ≤ C B U(n) / n` for all large `n`, with `C`
independent of `f` and `B`
(`TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball`). Here the explicit
bound `TauCeti.norm_coeff_le_of_norm_le_on_ball` is applied to the dilate `z ↦ f (r z)`,
`r = 1 - 1 / (2 n)`, for which Potter's bounds compare `U` with a power of exponent in `(1, α)`.

`TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset` gives the
same estimate when `f` is bounded away from a nonempty finite set of points `ζ` on the unit
circle and satisfies `‖f z‖ ≤ B U(1/|1 - z/ζ|)` near each of them in the disc.
By `Finset.Nonempty.exists_sum_eq_one_forall_pow_dvd`, there are polynomials `p_ζ` summing to
`1` such that each `p_ζ` vanishes to high order at every other point. Applying the one-point
estimate to each `p_ζ • f` and adding the bounds gives the result.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note VI.10, p. 392.
-/

public section

open Asymptotics Filter Metric
open scoped Real Topology

namespace TauCeti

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
`f z = ∑ zⁿ • aₙ` satisfies `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` on the whole open unit disc, for some
`α > 1`, then `aₙ = O(n ^ (α - 1))`. The values lie in any complex seminormed space. -/
theorem coeff_isBigO_of_norm_le_on_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : ℕ → E} {α C : ℝ} (hα : 1 < α)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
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
        norm_coeff_le_of_norm_le_on_ball hα ha hC n
    _ ≤ K * (2 * n : ℝ) ^ (α - 1) := by
        gcongr
        linarith
    _ = K * 2 ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
        rw [Real.mul_rpow zero_le_two (by linarith), mul_assoc K]

/-- The coefficient estimate `norm_coeff_le_of_norm_le_on_ball` at a single index `n`, from a bound
assumed only at distance at least `1 / (2 n)` from the singularity. It is applied to the dilate
`z ↦ f (r z)` with `r = 1 - 1 / (2 n)`. -/
private theorem norm_coeff_le_of_norm_le_of_le_norm_one_sub {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {a : ℕ → E} {s M : ℝ} (hs : 1 < s) (hM : 0 ≤ M)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, (2 * n : ℝ)⁻¹ ≤ ‖1 - z‖ → ‖f z‖ ≤ M * ‖1 - z‖ ^ (-s)) :
    ‖a n‖ ≤ 2 * (Real.exp 1 * (1 + π) ^ s / (π * (s - 1))) * 2 ^ s *
      (M * (2 * n : ℝ) ^ (s - 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < 2 * n := by linarith
  have : 0 < s - 1 := by linarith
  set r : ℝ := 1 - (2 * n : ℝ)⁻¹ with hr_def
  have hNinv : (2 * n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith [inv_pos.2 hN]
  have hrn : 1 / 2 ≤ r ^ n := by
    have h := one_add_mul_le_pow (a := -(2 * n : ℝ)⁻¹) (by linarith) n
    have h' : (n : ℝ) * -(2 * n : ℝ)⁻¹ = -(1 / 2) := by field_simp
    rw [h', ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    linarith
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hr1).trans_lt hz
  have hfr (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ‖f (r * z)‖ ≤ M * 2 ^ s * ‖1 - z‖ ^ (-s) := by
    have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
    have hδN := one_sub_le_norm_one_sub_ofReal_mul hz' hr0
    have hδz := norm_one_sub_div_two_le_norm_one_sub_ofReal_mul hz' hr0 hr1
    rw [hr_def, sub_sub_cancel, ← hr_def] at hδN
    have hz1 : 0 < ‖1 - z‖ := norm_pos_iff.2 fun h ↦ by
      rw [← sub_eq_zero.1 h, mem_ball_zero_iff, norm_one] at hz
      exact lt_irrefl _ hz
    refine (hf _ (hmem z hz) hδN).trans ?_
    rw [mul_assoc]
    gcongr
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hδz (by linarith)).trans_eq ?_
    rw [Real.div_rpow hz1.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hcoeff := norm_coeff_le_of_norm_le_on_ball (a := fun k ↦ (r : ℂ) ^ k • a k) hs
    (fun z hz ↦ by
      simpa only [mul_pow, mul_comm ((r : ℂ) ^ _), mul_smul] using ha _ (hmem z hz)) hfr n
  rw [norm_smul, norm_pow, Complex.norm_of_nonneg hr0] at hcoeff
  calc ‖a n‖ ≤ 2 * (r ^ n * ‖a n‖) := by nlinarith [norm_nonneg (a n)]
    _ ≤ 2 * (Real.exp 1 * (1 + π) ^ s / (π * (s - 1)) * (M * 2 ^ s) * (2 * n : ℝ) ^ (s - 1)) := by
        refine mul_le_mul_of_nonneg_left (hcoeff.trans ?_) zero_le_two
        gcongr
        linarith
    _ = _ := by ring

/-- Potter's bound turns a bound by the regularly varying scale `U` near `1`, and a constant bound
away from `1`, into a single power bound at distance at least `1 / N` from `1`. -/
private theorem norm_le_mul_rpow_of_potter {E : Type*} [SeminormedAddCommGroup E]
    {U : ℝ → ℝ} {f : ℂ → E} {ε s x₀ B K η N : ℝ} (hε : 0 < ε) (hs : 0 < s) (hx₀ : 0 < x₀)
    (hB : 0 ≤ B) (hUpos : ∀ x ≥ x₀, 0 < U x)
    (hpotter : ∀ x y, x₀ ≤ x → x₀ ≤ y →
      U y / U x ≤ 2 * max ((y / x) ^ (s + ε + ε)) ((y / x) ^ s))
    (hnear : ∀ z ∈ ball (0 : ℂ) 1, ‖1 - z‖ < η → ‖f z‖ ≤ B * U ‖1 - z‖⁻¹)
    (hfar : ∀ z ∈ ball (0 : ℂ) 1, min η x₀⁻¹ ≤ ‖1 - z‖ → ‖f z‖ ≤ K) (hN : x₀ ≤ N) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hzN : N⁻¹ ≤ ‖1 - z‖) :
    ‖f z‖ ≤ (2 * B * N ^ (-s) * U N + |K| * 2 ^ s) * ‖1 - z‖ ^ (-s) := by
  have hN0 : 0 < N := hx₀.trans_le hN
  have hUN : 0 < U N := hUpos N hN
  set δ := ‖1 - z‖
  have hδ0 : 0 < δ := (inv_pos.2 hN0).trans_le hzN
  rcases lt_or_ge δ (min η x₀⁻¹) with hδ | hδ
  · obtain ⟨hδη, hδx⟩ := lt_min_iff.1 hδ
    have hq : δ⁻¹ / N ≤ 1 := (div_le_one hN0).2 (inv_le_of_inv_le₀ hN0 hzN)
    have hP := hpotter N δ⁻¹ hN ((le_inv_comm₀ hx₀ hδ0).2 hδx.le)
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_ge (by positivity) hq (by linarith)),
      div_le_iff₀ hUN, Real.div_rpow (by positivity) hN0.le, Real.inv_rpow hδ0.le,
      ← Real.rpow_neg hδ0.le, div_eq_mul_inv, ← Real.rpow_neg hN0.le] at hP
    calc ‖f z‖ ≤ B * (2 * (δ ^ (-s) * N ^ (-s)) * U N) := (hnear z hz hδη).trans (by gcongr)
      _ = 2 * B * N ^ (-s) * U N * δ ^ (-s) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have hδ2 : δ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) z
      rw [norm_one] at h
      linarith [mem_ball_zero_iff.1 hz]
    have h2 : 1 ≤ 2 ^ s * δ ^ (-s) := by
      rw [Real.rpow_neg hδ0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    calc ‖f z‖ ≤ |K| := (hfar z hz hδ).trans (le_abs_self K)
      _ ≤ |K| * (2 ^ s * δ ^ (-s)) := le_mul_of_one_le_right (abs_nonneg K) h2
      _ = |K| * 2 ^ s * δ ^ (-s) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- A power of `n` with exponent below the index of `U` is eventually absorbed by `B U(n) / n`. -/
private theorem eventually_mul_rpow_sub_one_le_mul_div {ε s B : ℝ} {U : ℝ → ℝ}
    (hU : IsRegularlyVarying (s + ε) U) (hUm : Measurable U) (hε : 0 < ε) (hB : 0 < B) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (2 * n : ℝ) ^ (s - 1) ≤ B * (U n / n) := by
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually_ge_atTop (K * 2 ^ (s - 1) / B),
    tendsto_natCast_atTop_atTop.eventually
      (hU.eventually_rpow_le_and_le_rpow hUm (half_pos hε)), eventually_gt_atTop 0] with n h1 h2 hn
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hB] at h1
  calc K * (2 * n : ℝ) ^ (s - 1) = K * 2 ^ (s - 1) * (n : ℝ) ^ (s - 1) := by
        rw [Real.mul_rpow zero_le_two hn.le]
        ring
    _ ≤ (n : ℝ) ^ (ε / 2) * B * (n : ℝ) ^ (s - 1) := by gcongr
    _ = B * ((n : ℝ) ^ (s + ε - ε / 2) / n) := by
        rw [← Real.rpow_sub_one hn.ne', mul_right_comm, ← Real.rpow_add hn, mul_comm]
        congr 2
        ring
    _ ≤ B * (U n / n) := by
        gcongr
        exact h2.1

/-- **Transfer for large exponents without continuation**, for a regularly varying scale and with a
constant independent of the function. Let `U` be measurable and regularly varying at `∞` with
index `α > 1`. There is `C > 0` such that, if `f z = ∑ zⁿ • aₙ` on the open unit disc, `f` is
bounded there away from `1`, and `‖f z‖ ≤ B U(1/|1 - z|)` as `z → 1` in the disc, for some `B > 0`,
then `‖aₙ‖ ≤ C B U(n) / n` for all large `n`. -/
theorem exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ} {U : ℝ → ℝ} (hα : 1 < α)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, η ≤ ‖1 - z‖ → ‖f z‖ ≤ K) →
      (∀ᶠ z in 𝓝[ball 0 1] (1 : ℂ), ‖f z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  -- Compare `U` with a power of exponent `s ∈ (1, α)`, by Potter's bounds.
  obtain ⟨ε, s, hε, hs, rfl⟩ : ∃ ε s : ℝ, 0 < ε ∧ 1 < s ∧ s + ε = α :=
    ⟨(α - 1) / 2, (α + 1) / 2, by linarith, by linarith, by ring⟩
  obtain ⟨x₀, hx₀, hUpos, hpotter⟩ := hU.potter_bound hUm hε one_lt_two
  rw [add_sub_cancel_right] at hpotter
  obtain ⟨D, hD, hUD⟩ := hU.exists_pos_eventually_forall_mem_Icc_le_mul hUm (b := 2) one_pos
  have : 0 < s - 1 := by linarith
  set A : ℝ := 2 * (Real.exp 1 * (1 + π) ^ s / (π * (s - 1))) * 2 ^ s
  have : 0 < A := by positivity
  refine ⟨A * (D + 1), by positivity, fun f a B hB ha hbdd hbound ↦ ?_⟩
  obtain ⟨η, hη, hηB⟩ := Metric.mem_nhdsWithin_iff.1 hbound
  obtain ⟨K, hK⟩ := hbdd (min η x₀⁻¹) (by positivity)
  filter_upwards [eventually_mul_rpow_sub_one_le_mul_div hU hUm hε hB (|K| * 2 ^ s),
    tendsto_natCast_atTop_atTop.eventually hUD,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀), eventually_ge_atTop 1]
    with n hnK hnD hnx hn1
  have : (0 : ℝ) < n := by exact_mod_cast hn1
  have hUN : 0 < U (2 * n) := hUpos _ (by linarith)
  have hU2 : U (2 * n) ≤ D * U n := by
    simpa only [mul_comm (n : ℝ)] using hnD 2 ⟨one_le_two, le_rfl⟩
  have hcoeff := norm_coeff_le_of_norm_le_of_le_norm_one_sub hs (by positivity) ha hn1
    fun z hz hzN ↦ norm_le_mul_rpow_of_potter hε (by linarith) hx₀ hB.le hUpos hpotter
      (fun w hw hwη ↦ hηB ⟨by rwa [mem_ball, dist_eq_norm, norm_sub_rev], hw⟩) hK
      (by linarith : x₀ ≤ 2 * n) hz hzN
  have hsplit : (2 * B * (2 * n : ℝ) ^ (-s) * U (2 * n) + |K| * 2 ^ s) * (2 * n : ℝ) ^ (s - 1) =
      B * (U (2 * n) / n) + |K| * 2 ^ s * (2 * n : ℝ) ^ (s - 1) := by
    rw [Real.rpow_sub_one (by positivity), Real.rpow_neg (by positivity)]
    field_simp
  calc ‖a n‖ ≤ A * (B * (U (2 * n) / n) + |K| * 2 ^ s * (2 * n : ℝ) ^ (s - 1)) := by
        rwa [← hsplit]
    _ ≤ A * (B * (D * U n / n) + B * (U n / n)) := by gcongr
    _ = A * (D + 1) * B * (U n / n) := by ring

/-! ### Several points on the unit circle, from the disc alone -/

open _root_.Polynomial Set

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a : ℕ → E}

/-- A zero of order `N` of `q` at `ζ` compensates for the growth of `f` there, if `N` exceeds the
index of the scale. -/
private theorem exists_eventually_norm_eval_smul_le {α B : ℝ} {U : ℝ → ℝ} {N : ℕ} {ζ : ℂ}
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hN : α < N) (hζ : ‖ζ‖ = 1)
    {q : ℂ[X]} (hq : (X - C ζ) ^ N ∣ q)
    (hbound : ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) :
    ∃ K, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖q.eval z • f z‖ ≤ K := by
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨M, hM, hr⟩ := exists_pos_forall_norm_eval_le r 1
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne one_ne_zero)
  have hsub : ball (0 : ℂ) 1 ⊆ {ζ}ᶜ := subset_compl_singleton_iff.2 (by simp [hζ])
  refine ⟨M * B, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin, ((tendsto_inv_norm_one_sub_div_atTop hζ0).mono_left
    (nhdsWithin_mono _ hsub)).eventually
      ((hU.eventually_rpow_le_and_le_rpow hUm (sub_pos.2 hN)).and hU.eventually_pos)]
    with z hz hzb ⟨hzU, hzU0⟩
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) hzU0
  rw [add_sub_cancel, Real.rpow_natCast, norm_one_sub_div_eq hζ] at hzU
  rw [norm_one_sub_div_eq hζ] at hz
  have hz0 : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 (hsub hzb))
  simp only [norm_smul, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow]
  calc ‖z - ζ‖ ^ N * ‖r.eval z‖ * ‖f z‖ ≤ ‖z - ζ‖ ^ N * M * (B * ‖z - ζ‖⁻¹ ^ N) := by
        gcongr
        · exact hr z hzb
        · exact hz.trans (mul_le_mul_of_nonneg_left hzU.2 hB)
    _ = M * B := by
        rw [inv_pow]
        field_simp

/-- If `q` vanishes to high order at the points of `Z` other than `ζ`, then `q * f` is bounded on
the unit disc away from `ζ`. -/
private theorem exists_forall_norm_eval_smul_le {α B : ℝ} {U : ℝ → ℝ} {N : ℕ} {Z : Finset ℂ}
    {ζ : ℂ} (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hN : α < N)
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) {q : ℂ[X]}
    (hq : ∀ ζ' ∈ Z, ζ' ≠ ζ → (X - C ζ') ^ N ∣ q)
    (hbdd : ∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K)
    (hbound : ∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) {η : ℝ}
    (hη : 0 < η) :
    ∃ K, ∀ z ∈ ball (0 : ℂ) 1, η ≤ ‖1 - z / ζ‖ → ‖q.eval z • f z‖ ≤ K := by
  have h (ζ' : ℂ) : ∃ K, ζ' ∈ Z → ζ' ≠ ζ →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ‖1 - z / ζ'‖ < δ → ‖q.eval z • f z‖ ≤ K := by
    by_cases h' : ζ' ∈ Z ∧ ζ' ≠ ζ
    · obtain ⟨K, hK⟩ := exists_eventually_norm_eval_smul_le hU hUm hN (hZ ζ' h'.1)
        (hq ζ' h'.1 h'.2) (hbound ζ' h'.1)
      obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhdsWithin_iff.1 hK
      refine ⟨K, fun _ _ ↦ ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz hzδ
      rw [norm_one_sub_div_eq (hZ ζ' h'.1), ← dist_eq_norm] at hzδ
      exact hεK ⟨hzδ.trans hδ.2, hz⟩
    · exact ⟨0, fun h₁ h₂ ↦ (h' ⟨h₁, h₂⟩).elim⟩
  choose K hK using h
  obtain ⟨δ, hδK, hδ0, hδη⟩ := (((Finset.eventually_all Z).2 fun ζ' hζ' ↦
    eventually_imp_distrib_left.2 (hK ζ' hζ')).and (Ioo_mem_nhdsGT hη)).exists
  obtain ⟨M, hM, hqM⟩ := exists_pos_forall_norm_eval_le q 1
  obtain ⟨K₀, hK₀⟩ := hbdd δ hδ0
  refine ⟨M * |K₀| + ∑ ζ' ∈ Z, |K ζ'|, fun z hz hzη ↦ ?_⟩
  by_cases hfar : ∀ ζ' ∈ Z, δ ≤ ‖1 - z / ζ'‖
  · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [norm_smul]
    gcongr
    · exact hqM z hz
    · exact (hK₀ z hz hfar).trans (le_abs_self _)
  · push Not at hfar
    obtain ⟨ζ', hζ', hzδ⟩ := hfar
    have hne : ζ' ≠ ζ := by
      rintro rfl
      exact (hzδ.trans hδη).not_ge hzη
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact ((hδK ζ' hζ' hne z hz hzδ).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun ζ' ↦ |K ζ'|) (fun _ _ ↦ abs_nonneg _) hζ')

/-- A power series with sum zero near a point of the closed unit disc is zero. -/
private theorem coeff_eq_zero_of_eventuallyEq_zero {x : ℂ} (hx : x ∈ closure (ball (0 : ℂ) 1))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hf : f =ᶠ[𝓝[ball 0 1] x] 0) : a = 0 := by
  rw [← eball_ofReal] at hx ha hf
  exact eq_zero_of_hasSum_pow_smul_of_eventuallyEq_zero (𝕜 := ℂ)
    (by simpa only [zero_add] using ha) hx hf

/-- In a bound `‖f z‖ ≤ B U(1/|1 - z/ζ|)` the constant `B` is nonnegative, and `B = 0` only if all
coefficients vanish. -/
private theorem coeff_eq_zero_of_nonpos {α B : ℝ} {U : ℝ → ℝ} {ζ : ℂ}
    (hU : IsRegularlyVarying α U) (hζ : ‖ζ‖ = 1) (hB : B ≤ 0)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hbound : ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) : a = 0 ∧ B = 0 := by
  have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by simp [closure_ball, hζ]
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne one_ne_zero)
  have hsub : ball (0 : ℂ) 1 ⊆ {ζ}ᶜ := subset_compl_singleton_iff.2 (by simp [hζ])
  obtain ⟨z, hz, hzU⟩ := (hbound.and (((tendsto_inv_norm_one_sub_div_atTop hζ0).mono_left
    (nhdsWithin_mono _ hsub)).eventually hU.eventually_pos)).exists
  have hB0 : B = 0 := hB.antisymm (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) hzU)
  exact ⟨coeff_eq_zero_of_eventuallyEq_zero hcl ha (hbound.mono fun z hz ↦ by simpa [hB0] using hz),
    hB0⟩

/-- The theorem for one point, with constant `C₀`, applied to the product of `f` with a polynomial
`q` that vanishes to high order at the points of `Z` other than `ζ`. -/
private theorem eventually_norm_coeff_eval_smul_le {α B C₀ M : ℝ} {U : ℝ → ℝ} {N : ℕ}
    {Z : Finset ℂ} {ζ : ℂ} {q : ℂ[X]} {b : ℕ → E} (hU : IsRegularlyVarying α U)
    (hUm : Measurable U) (hN : α < N) (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hζ : ζ ∈ Z) (hM0 : 0 < M)
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖q.eval z‖ ≤ M)
    (hq : ∀ ζ' ∈ Z, ζ' ≠ ζ → (X - C ζ') ^ N ∣ q) (hB : 0 < B)
    (h₀ : ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, η ≤ ‖1 - z‖ → ‖f z‖ ≤ K) →
      (∀ᶠ z in 𝓝[ball 0 1] (1 : ℂ), ‖f z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C₀ * B * (U n / n))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • b n) (q.eval z • f z))
    (hbdd : ∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K)
    (hbound : ∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) :
    ∀ᶠ n : ℕ in atTop, ‖b n‖ ≤ C₀ * (M * B) * (U n / n) := by
  have hζ1 := hZ ζ hζ
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ1]; exact one_ne_zero)
  have hmem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ζ * w ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_mul, hζ1, one_mul, ← mem_ball_zero_iff]
  have hlim : Tendsto (ζ * ·) (𝓝[ball 0 1] 1) (𝓝[ball 0 1] ζ) := by
    have h := ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin hmem
    rwa [mul_one] at h
  have h := h₀ (fun w ↦ q.eval (ζ * w) • f (ζ * w)) (fun n ↦ ζ ^ n • b n) (M * B)
    (mul_pos (hM0) hB)
    (fun w hw ↦ by
      simpa only [mul_pow, mul_comm (ζ ^ _), mul_smul] using hb _ (hmem w hw))
    (fun η hη ↦ by
      obtain ⟨K, hK⟩ :=
        exists_forall_norm_eval_smul_le hU hUm hN hZ hq hbdd hbound hη
      exact ⟨K, fun w hw hwη ↦ hK _ (hmem w hw) (by rwa [mul_div_cancel_left₀ _ hζ0])⟩)
    (by
      filter_upwards [hlim.eventually (hbound ζ hζ), self_mem_nhdsWithin] with w hw hwb
      rw [mul_div_cancel_left₀ _ hζ0] at hw
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hM _ (hmem w hwb)) hw (norm_nonneg _) (hM0).le)
  simpa only [norm_smul, norm_pow, hζ1, one_pow, one_mul] using h

private theorem exists_pos_eventually_norm_coeff_le_finset_normed {α : ℝ}
    {U : ℝ → ℝ} (hα : 1 < α) (hU : IsRegularlyVarying α U) (hUm : Measurable U) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hZ0 : Z.Nonempty) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ),
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K) →
      (∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball (E := E) hα hU hUm
  obtain ⟨N, hN⟩ := exists_nat_gt α
  obtain ⟨p, hp1, hpdvd⟩ := hZ0.exists_sum_eq_one_forall_pow_dvd
    (fun _ _ hij ↦ (sub_ne_zero.2 (Subtype.coe_injective.ne hij)).isUnit) N
  choose M hM0 hM using fun ζ ↦ exists_pos_forall_norm_eval_le (p ζ) 1
  refine ⟨C₀ * ∑ ζ ∈ Z, M ζ, mul_pos hC₀ (Finset.sum_pos (fun ζ _ ↦ hM0 ζ) hZ0),
    fun f a B ha hbdd hbound ↦ ?_⟩
  rcases le_or_gt B 0 with hB | hB
  · obtain ⟨ζ, hζ⟩ := hZ0
    obtain ⟨ha0, rfl⟩ := coeff_eq_zero_of_nonpos hU (hZ ζ hζ) hB ha (hbound ζ hζ)
    simp [ha0]
  choose b hb using fun ζ ↦ exists_hasSum_pow_smul_eval_smul (p ζ) ha
  -- The coefficients of `f` are the sums of those of the products `p ζ * f`.
  have hab : (fun n ↦ ∑ ζ ∈ Z, b ζ n - a n) = 0 := by
    refine coeff_eq_zero_of_eventuallyEq_zero (f := fun _ ↦ 0)
      (subset_closure (mem_ball_self one_pos)) (fun z hz ↦ ?_) EventuallyEq.rfl
    have h := (hasSum_sum (s := Z) fun ζ _ ↦ hb ζ z hz).sub (ha z hz)
    rw [← Finset.sum_smul, ← eval_finsetSum, hp1, eval_one, one_smul, sub_self] at h
    simpa only [smul_sub, Finset.smul_sum] using h
  have key (ζ : ℂ) (hζ : ζ ∈ Z) : ∀ᶠ n : ℕ in atTop, ‖b ζ n‖ ≤ C₀ * (M ζ * B) * (U n / n) :=
    eventually_norm_coeff_eval_smul_le hU hUm hN hZ hζ (hM0 ζ) (hM ζ) (hpdvd ζ) hB h₀ (hb ζ) hbdd
      hbound
  filter_upwards [(Finset.eventually_all Z).2 key] with n hn
  rw [← sub_eq_zero.1 (congrFun hab n)]
  refine (norm_sum_le_of_le Z hn).trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ζ _ ↦ by ring

end Normed

/-- **Transfer for large exponents at several points, without continuation.** Let `U` be measurable
and regularly varying at `∞` with index `α > 1`, and let `Z` be a finite nonempty set of points of
the unit circle. There is `C > 0` such that, if `f z = ∑ zⁿ • aₙ` on the open unit disc, `f` is
bounded there away from `Z`, and `‖f z‖ ≤ B U(1/|1 - z/ζ|)` as `z → ζ` in the disc, for some `B`
and every `ζ ∈ Z`, then `‖aₙ‖ ≤ C B U(n) / n` for all large `n`. -/
theorem exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ}
    {U : ℝ → ℝ} (hα : 1 < α) (hU : IsRegularlyVarying α U) (hUm : Measurable U) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hZ0 : Z.Nonempty) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ),
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K) →
      (∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_finset_normed
    (E := UniformSpace.Completion E) hα hU hUm hZ hZ0
  let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  refine ⟨C, hC, fun f a B ha hbdd hbound ↦ ?_⟩
  simpa only [Function.comp_apply, J.norm_map] using h (J ∘ f) (J ∘ a) B
    (fun z hz ↦ by simpa only [Function.comp_def, map_smul] using (ha z hz).map J J.continuous)
    (by simpa only [Function.comp_apply, J.norm_map] using hbdd)
    (by simpa only [Function.comp_apply, J.norm_map] using hbound)

end TauCeti
