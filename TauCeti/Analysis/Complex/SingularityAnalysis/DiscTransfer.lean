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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.SpecialFunctions.Integrals.AddAbsRpow
import TauCeti.Topology.Circle.Metric

/-!
# Coefficients of functions with a large singularity at `1`, without continuation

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

The same estimate holds for every scale `U` that is regularly varying at `∞` with index `α > 1`,
such as `U x = x ^ α * (log x) ^ β`: if `f` is bounded on the disc away from `1` and
`‖f z‖ ≤ B U(1/|1 - z|)` as `z → 1` in it, then `‖aₙ‖ ≤ C B U(n) / n` for all large `n`, with `C`
independent of `f` and `B` (`TauCeti.exists_pos_eventually_norm_coeff_le_of_ball`). Here the first
theorem is applied to the dilate `z ↦ f (r z)`, `r = 1 - 1 / (2 n)`, for which Potter's bounds
compare `U` with a power of exponent in `(1, α)`.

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

/-- For `z` in the closed unit disc and `0 ≤ r ≤ 1`, the dilated point `r z` is at distance at least
`1 - r` and at least `‖1 - z‖ / 2` from `1`. -/
private theorem one_sub_le_and_half_le_norm_one_sub_mul {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - r ≤ ‖1 - r * z‖ ∧ ‖1 - z‖ / 2 ≤ ‖1 - r * z‖ := by
  have hrz : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hz
  have h1 : 1 - r ≤ ‖1 - r * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (r * z)
    rw [norm_one] at this
    linarith
  have h2 : ‖1 - z‖ ≤ ‖1 - r * z‖ + (1 - r) := by
    have hsub : (r : ℂ) * z - z = -(((1 - r : ℝ) : ℂ) * z) := by
      push_cast
      ring
    have hle : ‖(r : ℂ) * z - z‖ ≤ 1 - r := by
      rw [hsub, norm_neg, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 hr1)]
      exact mul_le_of_le_one_right (sub_nonneg.2 hr1) hz
    calc ‖1 - z‖ = ‖(1 - r * z) + (r * z - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  exact ⟨h1, by linarith⟩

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
    obtain ⟨hδN, hδz⟩ :=
      one_sub_le_and_half_le_norm_one_sub_mul (mem_ball_zero_iff.1 hz).le hr0 hr1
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
theorem exists_pos_eventually_norm_coeff_le_of_ball {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {α : ℝ} {U : ℝ → ℝ} (hα : 1 < α) (hU : IsRegularlyVarying α U)
    (hUm : Measurable U) :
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

end TauCeti
