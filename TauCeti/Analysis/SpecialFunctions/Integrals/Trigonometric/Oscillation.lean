/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Oscillatory trigonometric integrals over arbitrary intervals

High-frequency oscillations average out over every interval: the integral of `cos (k * x + c)`
over `[a, b]` is at most `2 / k` in absolute value (`TauCeti.abs_integral_cos_mul_add_le`).
Consequently the integral of `sin (k * x + c) ^ 2` over `[a, b]` is at least `(b - a) / 2 - 1 / k`
(`TauCeti.integral_sin_mul_add_sq_ge`). Its closed form is `TauCeti.integral_sin_mul_add_sq`, and
it tends to `(b - a) / 2` as `k → ∞` (`TauCeti.tendsto_integral_sin_mul_add_sq_atTop`). Two
oscillations of frequencies `m` and `n` are asymptotically orthogonal on any nondegenerate
interval: for `n` large compared with `m`, the integral of
`(sin (m * x + c) - sin (n * x + c)) ^ 2` over `[a, b]` is at least `(b - a) / 4`
(`TauCeti.eventually_integral_sin_sub_sin_sq_ge`).

Over a quarter period the two squares balance exactly: with `k = π / (2 (b - a))`, both
`sin (k (x - a)) ^ 2` and `cos (k (x - a)) ^ 2` integrate to `(b - a) / 2` over `[a, b]`
(`TauCeti.integral_sin_sq_and_integral_cos_sq_quarter_period`).

For `p` nondecreasing on `[0, π]` and an integer `k ≥ 1`, `|∫ θ in 0..π, p θ * cos (k * θ)|` is at
most `(p π - p 0) / k` (`MonotoneOn.abs_integral_mul_cos_nat_mul_le`).

For power-damped oscillations `t ^ α * cos (c * t ^ p + φ)` on positive intervals `[x, R]`
(`c ≠ 0`, `0 < p`), `TauCeti.integral_rpow_mul_cos_add` records finite-interval integration by
parts.
-/

public section

open Filter MeasureTheory Real
open scoped Interval Topology

namespace TauCeti

/-- The integral of `cos (k * x + c)` over any interval is at most `2 / k` in absolute value. -/
theorem abs_integral_cos_mul_add_le {k : ℝ} (hk : 0 < k) (a b c : ℝ) :
    |∫ x in a..b, cos (k * x + c)| ≤ 2 / k := by
  rw [intervalIntegral.integral_comp_mul_add (fun x => cos x) hk.ne' c, integral_cos,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos hk, inv_mul_eq_div]
  gcongr
  calc |sin (k * b + c) - sin (k * a + c)| ≤ |sin (k * b + c)| + |sin (k * a + c)| :=
        abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_sin_le_one _) (abs_sin_le_one _)
    _ = 2 := by norm_num

/-- If `p` is nondecreasing on `[0, π]`, then the integral of `p θ cos (k θ)` over `[0, π]` is at
most `(p π - p 0) / k` in absolute value for every natural number `k ≠ 0`. -/
theorem _root_.MonotoneOn.abs_integral_mul_cos_nat_mul_le {p : ℝ → ℝ}
    (hp : MonotoneOn p (Set.Icc 0 π)) {k : ℕ} (hk : k ≠ 0) :
    |∫ θ in 0..π, p θ * cos (k * θ)| ≤ (p π - p 0) / k := by
  have hint (x : ℝ) : ∫ θ in x..π, cos (k * θ) = -sin (k * x) / k := by
    simp [intervalIntegral.integral_comp_mul_left (fun t ↦ cos t) (Nat.cast_ne_zero.2 hk),
      div_eq_inv_mul, integral_cos, sin_nat_mul_pi]
  have hcos : Continuous fun θ : ℝ ↦ cos (k * θ) := by fun_prop
  have hpi : IntervalIntegrable p volume 0 π :=
    MonotoneOn.intervalIntegrable (Set.uIcc_of_le pi_pos.le ▸ hp)
  have hp0 : 0 ≤ p π - p 0 :=
    sub_nonneg.2 (hp (Set.left_mem_Icc.2 pi_pos.le) (Set.right_mem_Icc.2 pi_pos.le) pi_pos.le)
  -- By the second mean value theorem the integral of `(p - p 0) cos (k ·)` is
  -- `(p π - p 0) ∫ θ in ξ..π, cos (k θ)` for some `ξ`.
  obtain ⟨ξ, -, h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    (f := fun θ ↦ p θ - p 0) pi_pos.le (sub_self _).ge
    (fun x hx y hy hxy ↦ sub_le_sub_right (hp hx hy hxy) _) (hcos.intervalIntegrable _ _)
  simp only [sub_mul] at h
  rw [intervalIntegral.integral_sub (hpi.mul_continuousOn hcos.continuousOn)
      ((hcos.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, hint, hint, mul_zero, sin_zero, neg_zero, zero_div,
    mul_zero, sub_zero, ← sub_mul] at h
  rw [h, abs_mul, abs_of_nonneg hp0, abs_div, abs_neg, Nat.abs_cast, ← mul_div_assoc]
  gcongr
  exact mul_le_of_le_one_right hp0 (abs_sin_le_one _)

/-- The integral of `sin (k * x + c) ^ 2` over `[a, b]` is at least `(b - a) / 2 - 1 / k`. -/
theorem integral_sin_mul_add_sq_ge {k : ℝ} (hk : 0 < k) {a b : ℝ} (c : ℝ) :
    (b - a) / 2 - 1 / k ≤ ∫ x in a..b, sin (k * x + c) ^ 2 := by
  have hpt : ∀ x, sin (k * x + c) ^ 2 = 1 / 2 - cos ((2 * k) * x + 2 * c) / 2 := by
    intro x
    rw [sin_sq_eq_half_sub, show (2 * k) * x + 2 * c = 2 * (k * x + c) by ring]
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
  have h := abs_integral_cos_mul_add_le (by positivity : 0 < 2 * k) a b (2 * c)
  have h' := (abs_le.1 h).2
  have : 2 / (2 * k) = 1 / k := by field_simp
  have : 0 < 1 / k := by positivity
  linarith

/-- `(sin (m * x + c) - sin (n * x + c)) ^ 2` is at least
`1 / 2 - cos (2 * n * x + 2 * c) / 2 - cos ((n - m) * x) + cos ((n + m) * x + 2 * c)`, the
difference being `sin (m * x + c) ^ 2`. -/
private theorem sub_cos_add_cos_le_sin_sub_sin_sq (m n c x : ℝ) :
    1 / 2 - cos ((2 * n) * x + 2 * c) / 2 - cos ((n - m) * x + 0) +
      cos ((n + m) * x + 2 * c) ≤ (sin (m * x + c) - sin (n * x + c)) ^ 2 := by
  -- Regroup the three angles as twice `n * x + c`, and the difference and the sum of `n * x + c`
  -- and `m * x + c`, the forms in which the double-angle and product-to-sum identities apply.
  rw [show (2 * n) * x + 2 * c = 2 * (n * x + c) by ring, cos_two_mul_eq_one_sub,
    show (n - m) * x + 0 = (n * x + c) - (m * x + c) by ring,
    show (n + m) * x + 2 * c = (n * x + c) + (m * x + c) by ring]
  nlinarith [sq_nonneg (sin (m * x + c)), two_mul_sin_mul_sin (n * x + c) (m * x + c)]

/-- The closed form of the integral of `sin (k * x + c) ^ 2` over `[a, b]`, for `k ≠ 0`. -/
theorem integral_sin_mul_add_sq {k : ℝ} (hk : k ≠ 0) (a b c : ℝ) :
    ∫ x in a..b, sin (k * x + c) ^ 2 = (b - a) / 2 +
      (sin (k * a + c) * cos (k * a + c) - sin (k * b + c) * cos (k * b + c)) / (2 * k) := by
  rw [intervalIntegral.integral_comp_mul_add (fun x ↦ sin x ^ 2) hk, integral_sin_sq, smul_eq_mul]
  field_simp
  ring

/-- The integral of `sin (k * x + c) ^ 2` over `[a, b]` tends to `(b - a) / 2`, half the length of
the interval, as the frequency `k` tends to infinity. -/
theorem tendsto_integral_sin_mul_add_sq_atTop (a b c : ℝ) :
    Tendsto (fun k : ℝ ↦ ∫ x in a..b, sin (k * x + c) ^ 2) atTop (𝓝 ((b - a) / 2)) := by
  -- The boundary terms of the closed form are bounded, as `2 |sin y cos y| ≤ 1`.
  have hle (y : ℝ) : 2 * (sin y * cos y) ≤ 1 := by
    nlinarith [sq_nonneg (sin y - cos y), sin_sq_add_cos_sq y]
  have hge (y : ℝ) : -1 ≤ 2 * (sin y * cos y) := by
    nlinarith [sq_nonneg (sin y + cos y), sin_sq_add_cos_sq y]
  have hrem : Tendsto (fun k : ℝ ↦ (sin (k * a + c) * cos (k * a + c) -
      sin (k * b + c) * cos (k * b + c)) / (2 * k)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -1) (B := 1)
      (.of_forall fun k ↦ by linarith [hge (k * a + c), hle (k * b + c)])
      (.of_forall fun k ↦ by linarith [hle (k * a + c), hge (k * b + c)])
      (tendsto_id.const_mul_atTop two_pos)
  have hlim := hrem.const_add ((b - a) / 2)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  rw [integral_sin_mul_add_sq hk]

/-- Two oscillations `sin (m * x + c)` and `sin (n * x + c)` stay a definite `L²` distance apart
on a nondegenerate interval `[a, b]`: for all sufficiently large `n`, the integral of the square
of their difference is at least `(b - a) / 4`. -/
theorem eventually_integral_sin_sub_sin_sq_ge {a b : ℝ} (hab : a < b) (c : ℝ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (b - a) / 4 ≤ ∫ x in a..b, (sin (m * x + c) - sin (n * x + c)) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (20 / (b - a))
  filter_upwards [eventually_ge_atTop (m + N + 1)] with n hn
  have hnm : (N : ℝ) + 1 ≤ (n : ℝ) - m := by
    have : ((m + N + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hba : 0 < b - a := sub_pos.2 hab
  have hd : 0 < (n : ℝ) - m := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hn0 : 0 < (n : ℝ) := by linarith
  have hint : ∫ x in a..b, (1 / 2 - cos ((2 * n) * x + 2 * c) / 2 - cos ((n - m) * x + 0) +
      cos ((n + m) * x + 2 * c)) = (b - a) / 2 - (∫ x in a..b, cos ((2 * n) * x + 2 * c)) / 2 -
        (∫ x in a..b, cos ((n - m) * x + 0)) + ∫ x in a..b, cos ((n + m) * x + 2 * c) := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
    ring
  have hmono := intervalIntegral.integral_mono_on hab.le
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b)
    fun x _ => sub_cos_add_cos_le_sin_sub_sin_sq m n c x
  rw [hint] at hmono
  have e1 := (abs_le.1 (abs_integral_cos_mul_add_le (by positivity : 0 < 2 * (n : ℝ)) a b
    (2 * c))).2
  have e2 := (abs_le.1 (abs_integral_cos_mul_add_le hd a b 0)).2
  have e3 := (abs_le.1 (abs_integral_cos_mul_add_le (by positivity : 0 < (n : ℝ) + m) a b
    (2 * c))).1
  have b1 : 2 / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) - m) := by
    rw [div_le_div_iff₀ (by positivity) hd]; linarith
  have b3 : 2 / ((n : ℝ) + m) ≤ 2 / ((n : ℝ) - m) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  have b4 : 5 / ((n : ℝ) - m) ≤ (b - a) / 4 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    have : 20 / (b - a) < (n : ℝ) - m := by linarith
    rw [div_lt_iff₀ hba] at this
    nlinarith
  have : 5 / ((n : ℝ) - m) = 1 / ((n : ℝ) - m) / 2 + 2 / ((n : ℝ) - m) + 2 / ((n : ℝ) - m) +
      1 / ((n : ℝ) - m) / 2 := by ring
  have : 0 < 1 / ((n : ℝ) - m) := by positivity
  linarith

/-- Finite-interval integration by parts for power-weighted oscillatory cosines
`t ^ α * cos (c * t ^ p + φ)` on `[x, R]` with `0 < x`, `0 < R`, `c ≠ 0`, and `0 < p`. -/
theorem integral_rpow_mul_cos_add {c p α φ x R : ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hx : 0 < x) (hR : 0 < R) :
    ∫ t in x..R, t ^ α * cos (c * t ^ p + φ) =
      (c * p)⁻¹ * R ^ (α - p + 1) * sin (c * R ^ p + φ) -
        (c * p)⁻¹ * x ^ (α - p + 1) * sin (c * x ^ p + φ) -
        ((α - p + 1) / (c * p)) *
          ∫ t in x..R, t ^ (α - p) * cos (c * t ^ p + (φ - π / 2)) := by
  let u : ℝ → ℝ := fun t ↦ (c * p)⁻¹ * t ^ (α - p + 1)
  let u' : ℝ → ℝ := fun t ↦ ((α - p + 1) / (c * p)) * t ^ (α - p)
  let v : ℝ → ℝ := fun t ↦ sin (c * t ^ p + φ)
  let v' : ℝ → ℝ := fun t ↦ cos (c * t ^ p + φ) * (c * (p * t ^ (p - 1)))
  have hpos : ∀ t ∈ [[x, R]], 0 < t := fun _ ht ↦ (lt_min hx hR).trans_le ht.1
  have hrp (q : ℝ) : ContinuousOn (fun t : ℝ ↦ t ^ q) [[x, R]] :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hpos t ht).ne'
  have hu : ∀ t ∈ [[x, R]], HasDerivAt u (u' t) t := fun t ht ↦ by
    have hexp : α - p + 1 - 1 = α - p := by ring
    refine ((hasDerivAt_rpow_const (p := α - p + 1)
      (Or.inl (hpos t ht).ne')).const_mul (c * p)⁻¹).congr_deriv ?_
    dsimp [u']; rw [hexp]; ring
  have hv : ∀ t ∈ [[x, R]], HasDerivAt v (v' t) t := fun t ht ↦
    ((((hasDerivAt_rpow_const (p := p)
      (Or.inl (hpos t ht).ne')).const_mul c).add_const φ).sin).congr_deriv rfl
  have hu'_cont : ContinuousOn u' [[x, R]] := continuousOn_const.mul (hrp _)
  have hv'_cont : ContinuousOn v' [[x, R]] :=
    (continuous_cos.comp_continuousOn ((continuousOn_const.mul (hrp p)).add
      continuousOn_const)).mul (continuousOn_const.mul (continuousOn_const.mul (hrp _)))
  have hcongr : ∫ t in x..R, t ^ α * cos (c * t ^ p + φ) = ∫ t in x..R, u t * v' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    dsimp [u, v']
    have hexp : (α - p + 1) + (p - 1) = α := by ring
    calc
      t ^ α * cos (c * t ^ p + φ)
          = ((c * p)⁻¹ * (c * p)) * (t ^ (α - p + 1) * t ^ (p - 1)) * cos (c * t ^ p + φ) := by
            rw [inv_mul_cancel₀ (mul_ne_zero hc hp.ne'), one_mul, ← rpow_add (hpos t ht), hexp]
      _ = (c * p)⁻¹ * t ^ (α - p + 1) * (cos (c * t ^ p + φ) * (c * (p * t ^ (p - 1)))) := by
          ring
  have huv : (fun t ↦ u' t * v t) = fun t ↦ ((α - p + 1) / (c * p)) *
      (t ^ (α - p) * cos (c * t ^ p + (φ - π / 2))) := by
    ext t; dsimp [u', v]; rw [← add_sub_assoc, cos_sub_pi_div_two]; ring
  rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable, huv,
    intervalIntegral.integral_const_mul]

/-- **`sin²` and `cos²` over a quarter period.** With `k = π / (2 (b - a))`, the squares of
`sin (k (x - a))` and `cos (k (x - a))` both integrate to `(b - a) / 2` over `[a, b]`. -/
theorem integral_sin_sq_and_integral_cos_sq_quarter_period {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, sin (π / (2 * (b - a)) * (x - a)) ^ 2 = (b - a) / 2 ∧
      ∫ x in a..b, cos (π / (2 * (b - a)) * (x - a)) ^ 2 = (b - a) / 2 := by
  set k := π / (2 * (b - a)) with hk
  have hk0 : k ≠ 0 := (div_pos pi_pos (by linarith)).ne'
  have hkb : k * b - k * a = π / 2 := by
    rw [hk]
    field_simp
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_comp_mul_sub (fun y ↦ sin y ^ 2) hk0,
    intervalIntegral.integral_comp_mul_sub (fun y ↦ cos y ^ 2) hk0, sub_self, hkb,
    integral_sin_sq, integral_cos_sq]
  constructor <;>
  · simp only [sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, smul_eq_mul]
    field_simp
    linarith

end TauCeti
