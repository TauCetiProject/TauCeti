/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.GautschiKershaw

/-!
# Moments of chi laws

Real powers of a positive-degree chi variable have finite expectation exactly above minus its
degrees of freedom. In particular, all natural moments exist. This file computes these moments,
the mean and variance, establishes the two-sided mean bounds
`s * k / √(k + 1) ≤ ∫ x, x ∂chiMeasure k s ≤ s * √k`, the strict bounds
`s * √(k - 1) < ∫ x, x ∂chiMeasure k s < s * √k` at positive degrees and positive scale,
the lower bound `s * √k - s ≤ ∫ x, x ∂chiMeasure k s` in every degree at nonnegative
scale, and proves finiteness of every exponential moment, without asserting a closed form for the
moment-generating function.
Degree zero is handled by its Dirac law.

From degree `k ≥ 1` on, the chi mean minus `s * √k` does not decrease when the degree grows by one
(`integral_id_chiMeasure_sub_mul_sqrt_le_integral_id_chiMeasure_add_one_sub_mul_sqrt`, in the
namespace `TauCeti.Probability`), so it is monotone along the natural degrees `k ≥ 1`. Writing
`a(k) = √2 Γ((k + 1)/2)/Γ(k/2)` for the unit-scale mean, `a(k) a(k + 1) = k`, and the bound
`(Γ(x + 1)/Γ(x + 1/2))² ≥ x + 1/4 + 1/(64 (x + 1))` at `x = k/2`
(`Real.add_one_div_four_add_le_sq_Gamma_add_one_div_Gamma_add_half`) bounds `a(k + 1) - a(k)`
below by `√(k + 1) - √k`. The monotonicity fails from degree `0`, since `a(0) = 0 > a(1) - 1`.

The real-power formulas follow from Gamma moments through the defining square-root pushforward.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  second edition, Wiley, 1994, chapter 18.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {k s q t : ℝ}

private theorem mul_sqrt_rpow_ae_eq_gammaMeasure (hs : 0 < s) (q : ℝ) :
    (fun x : ℝ ↦ (s * √x) ^ q) =ᵐ[gammaMeasure (k / 2) (1 / 2)]
      fun x ↦ s ^ q * x ^ (q / 2) := by
  filter_upwards [ae_pos_gammaMeasure (k / 2) (1 / 2)] with x hx
  rw [mul_rpow hs.le (sqrt_nonneg x), ← rpow_div_two_eq_sqrt q hx.le]

/-- A real power is integrable under a positive-degree chi law exactly above minus its degree. -/
@[simp]
theorem integrable_rpow_chiMeasure_iff (hk : 0 < k) (hs : 0 < s) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (chiMeasure k s) ↔ -k < q := by
  rw [chiMeasure_eq_map_gammaMeasure hk hs,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]
  rw [integrable_congr (mul_sqrt_rpow_ae_eq_gammaMeasure hs q),
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 (rpow_pos_of_pos hs q).ne'),
    integrable_rpow_gammaMeasure_iff (half_pos hk) one_half_pos]
  constructor <;> intro h <;> linarith

/-- Real-power moments of a chi law on their exact domain of integrability. -/
theorem integral_rpow_chiMeasure (hk : 0 < k) (hs : 0 < s) (hq : -k < q) :
    ∫ x, x ^ q ∂chiMeasure k s =
      s ^ q * (2 : ℝ) ^ (q / 2) * Real.Gamma ((k + q) / 2) / Real.Gamma (k / 2) := by
  rw [chiMeasure_eq_map_gammaMeasure hk hs,
    integral_map (by fun_prop) (by fun_prop)]
  rw [integral_congr_ae (mul_sqrt_rpow_ae_eq_gammaMeasure hs q), integral_const_mul,
    integral_rpow_gammaMeasure (half_pos hk) one_half_pos (by linarith : -(k / 2) < q / 2)]
  simp only [rpow_neg_eq_inv_rpow, inv_div, div_one]
  rw [show k / 2 + q / 2 = (k + q) / 2 by ring]
  ring

/-- Every natural power is integrable under a chi law, including its Dirac and zero regimes. -/
theorem integrable_pow_chiMeasure (k s : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (chiMeasure k s) := by
  by_cases hs : 0 < s
  · rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [chiMeasure_of_neg hk]
    · rw [chiMeasure_zero hs]
      exact integrable_dirac (by simp)
    · simpa only [rpow_natCast] using
        (integrable_rpow_chiMeasure_iff hk hs (n : ℝ)).2 (by
          linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  · simp [chiMeasure_of_scale_nonpos (le_of_not_gt hs)]

/-- The identity is square-integrable under every chi law. -/
theorem memLp_two_id_chiMeasure (k s : ℝ) : MemLp id 2 (chiMeasure k s) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_chiMeasure k s 2)

/-- At degree zero and positive scale, the zeroth chi moment is one and all others vanish. -/
theorem integral_pow_chiMeasure_zero (hs : 0 < s) (n : ℕ) :
    ∫ x, x ^ n ∂chiMeasure 0 s = if n = 0 then 1 else 0 := by
  rw [chiMeasure_zero hs, integral_dirac, zero_pow_eq]

/-- Natural moments of positive-degree chi laws. -/
@[simp]
theorem integral_pow_chiMeasure (hk : 0 < k) (hs : 0 < s) (n : ℕ) :
    ∫ x, x ^ n ∂chiMeasure k s =
      s ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((k + n) / 2) /
        Real.Gamma (k / 2) := by
  simpa only [rpow_natCast] using
    integral_rpow_chiMeasure hk hs (q := (n : ℝ)) (by
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])

/-- The chi mean at nonnegative degrees and positive scale, including degree zero. -/
@[simp]
theorem integral_id_chiMeasure (hk : 0 ≤ k) (hs : 0 < s) :
    ∫ x, x ∂chiMeasure k s =
      s * √2 * Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2) := by
  rcases hk.eq_or_lt' with rfl | hk
  · simp [chiMeasure_zero hs]
  · simpa only [pow_one, Nat.cast_one, ← sqrt_eq_rpow] using integral_pow_chiMeasure hk hs 1

/-- The second chi moment is scale squared times degrees, including degree zero. -/
@[simp high]
theorem integral_sq_chiMeasure (hk : 0 ≤ k) (hs : 0 < s) :
    ∫ x, x ^ 2 ∂chiMeasure k s = s ^ 2 * k := by
  let _ := isProbabilityMeasure_chiMeasure hk hs
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) (chiMeasure_map_sq (k := k) hs)
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_chiSquaredMeasure hk] at h
  exact h

/-- The chi variance at nonnegative degrees and positive scale, including degree zero. -/
@[simp]
theorem variance_id_chiMeasure (hk : 0 ≤ k) (hs : 0 < s) :
    variance id (chiMeasure k s) =
      s ^ 2 * (k - 2 * (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) ^ 2) := by
  let _ := isProbabilityMeasure_chiMeasure hk hs
  rw [variance_eq_sub (memLp_two_id_chiMeasure k s)]
  simp only [Pi.pow_apply, id_eq, integral_sq_chiMeasure hk hs, integral_id_chiMeasure hk hs]
  rw [div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- At positive degrees and positive scale, the chi variance is strictly positive. -/
theorem variance_id_chiMeasure_pos (hk : 0 < k) (hs : 0 < s) :
    0 < variance id (chiMeasure k s) := by
  let _ := isProbabilityMeasure_chiMeasure hk.le hs
  refine (variance_nonneg _ _).lt_of_ne' fun hvar ↦ ?_
  have hone := (ae_iff_prob_eq_one (measurable_id.eq_const _)).1
    (ae_eq_integral_of_variance_eq_zero (memLp_two_id_chiMeasure k s) hvar)
  simp only [id_eq, Set.ofPred_eq_eq_singleton] at hone
  have hnull : chiMeasure k s {∫ x, x ∂chiMeasure k s} = 0 := by
    rw [chiMeasure_eq_withDensity hk]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  exact zero_ne_one (hnull.symm.trans hone)

/-- At positive degrees and positive scale, the chi mean is strictly positive. -/
theorem integral_id_chiMeasure_pos (hk : 0 < k) (hs : 0 < s) :
    0 < ∫ x, x ∂chiMeasure k s := by
  rw [integral_id_chiMeasure hk.le hs]
  positivity

/-- The chi mean is nonnegative in every parameter regime. -/
theorem integral_id_chiMeasure_nonneg (k s : ℝ) :
    0 ≤ ∫ x, x ∂chiMeasure k s := by
  by_cases hs : 0 < s
  · rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [chiMeasure_of_neg hk]
    · simp [chiMeasure_zero hs]
    · exact (integral_id_chiMeasure_pos hk hs).le
  · simp [chiMeasure_of_scale_nonpos (le_of_not_gt hs)]

/-- At positive degrees and positive scale, the chi mean is strictly below `s * √k`. -/
theorem integral_id_chiMeasure_lt (hk : 0 < k) (hs : 0 < s) :
    ∫ x, x ∂chiMeasure k s < s * √k := by
  let _ := isProbabilityMeasure_chiMeasure hk.le hs
  have hvar := variance_id_chiMeasure_pos hk hs
  rw [variance_eq_sub (memLp_two_id_chiMeasure k s)] at hvar
  simp only [Pi.pow_apply, id_eq, integral_sq_chiMeasure hk.le hs] at hvar
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, sq_sqrt hk.le]
  linarith

/-- The chi mean is bounded above by `s * √k` for every nonnegative scale `s` and degree `k`. At
positive degrees and scale the inequality is strict (`integral_id_chiMeasure_lt`). -/
theorem integral_id_chiMeasure_le {k s : ℝ} (hs : 0 ≤ s) :
    ∫ x, x ∂chiMeasure k s ≤ s * √k := by
  rcases hs.eq_or_lt' with rfl | hs
  · simp
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [chiMeasure_of_neg hk, integral_zero_measure]
    positivity
  · simp [chiMeasure_zero hs]
  · exact (integral_id_chiMeasure_lt hk hs).le

/-- The chi mean is bounded below by `s * k / √(k + 1)` for nonnegative degrees and scale. -/
theorem mul_div_sqrt_add_one_le_integral_id_chiMeasure (hk : 0 ≤ k) (hs : 0 ≤ s) :
    s * k / √(k + 1) ≤ ∫ x, x ∂chiMeasure k s := by
  rcases hs.eq_or_lt' with rfl | hs
  · simp
  rcases hk.eq_or_lt' with rfl | hk
  · simp [chiMeasure_zero hs]
  set m := ∫ x, x ∂chiMeasure k s
  have hm : 0 < m := integral_id_chiMeasure_pos hk hs
  have h3 : ∫ x, x ^ 3 ∂chiMeasure k s = s ^ 2 * (k + 1) * m := by
    rw [integral_pow_chiMeasure hk hs 3]
    have hshift : (k + (3 : ℕ)) / 2 = (k + 1) / 2 + 1 := by push_cast; ring
    have hexp : ((3 : ℕ) / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    have h2 : (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) = 2 * √2 := by
      rw [hexp, rpow_add two_pos, rpow_one, sqrt_eq_rpow]
    rw [hshift, Real.Gamma_add_one (by positivity), h2]
    simp only [m, integral_id_chiMeasure hk.le hs]
    ring
  -- Integrate the a.e. nonnegative cubic polynomial `x * (x - c) ^ 2` at `c = s ^ 2 * k / m`.
  set c := s ^ 2 * k / m
  have hnonneg : 0 ≤ ∫ x, x * (x - c) ^ 2 ∂chiMeasure k s :=
    integral_nonneg_of_ae ((ae_pos_chiMeasure hk).mono fun x hx ↦ mul_nonneg hx.le (sq_nonneg _))
  have hpoly : (fun x : ℝ ↦ x * (x - c) ^ 2) =
      fun x ↦ (x ^ 3 - 2 * c * x ^ 2) + c ^ 2 * x := by
    funext x
    ring
  have hint1 : Integrable (fun x : ℝ ↦ x ^ 3 - 2 * c * x ^ 2) (chiMeasure k s) :=
    (integrable_pow_chiMeasure k s 3).sub ((integrable_pow_chiMeasure k s 2).const_mul (2 * c))
  have hint2 : Integrable (fun x : ℝ ↦ c ^ 2 * x) (chiMeasure k s) := by
    simpa only [pow_one] using (integrable_pow_chiMeasure k s 1).const_mul (c ^ 2)
  rw [hpoly, integral_add hint1 hint2,
    integral_sub (integrable_pow_chiMeasure k s 3)
      ((integrable_pow_chiMeasure k s 2).const_mul (2 * c)),
    integral_const_mul, integral_const_mul, h3, integral_sq_chiMeasure hk.le hs] at hnonneg
  have hcm : c * m = s ^ 2 * k := div_mul_cancel₀ _ hm.ne'
  have hquad : 0 ≤ s ^ 2 * ((k + 1) * m ^ 2 - (s * k) ^ 2) := by
    have hmul : 0 ≤ m * (s ^ 2 * (k + 1) * m - 2 * c * (s ^ 2 * k) + c ^ 2 * m) :=
      mul_nonneg hm.le hnonneg
    nlinarith [hmul, hcm]
  have hsq : (s * k) ^ 2 ≤ (√(k + 1) * m) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    have hs2 : 0 < s ^ 2 := by positivity
    nlinarith
  have hle : s * k ≤ √(k + 1) * m := by
    calc s * k = √((s * k) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ √((√(k + 1) * m) ^ 2) := sqrt_le_sqrt hsq
      _ = √(k + 1) * m := sqrt_sq (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- At positive degrees and positive scale, the chi mean is strictly above `s * √(k - 1)`. -/
theorem mul_sqrt_sub_one_lt_integral_id_chiMeasure (hk : 0 < k) (hs : 0 < s) :
    s * √(k - 1) < ∫ x, x ∂chiMeasure k s := by
  rcases lt_or_ge k 1 with hk1 | hk1
  · rw [sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
    exact integral_id_chiMeasure_pos hk hs
  refine lt_of_lt_of_le ?_ (mul_div_sqrt_add_one_le_integral_id_chiMeasure hk.le hs.le)
  rw [mul_div_assoc]
  gcongr
  rw [lt_div_iff₀ (by positivity), ← sqrt_mul (by linarith)]
  calc √((k - 1) * (k + 1)) < √(k ^ 2) := sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    _ = k := sqrt_sq hk.le

/-- For every degree `k` and nonnegative scale `s`, the chi mean is at least `s * √k - s`.
Compare `mul_sqrt_sub_one_lt_integral_id_chiMeasure`, the strict bound by `s * √(k - 1)` at
positive degrees and positive scale. -/
theorem mul_sqrt_sub_le_integral_id_chiMeasure (hs : 0 ≤ s) :
    s * √k - s ≤ ∫ x, x ∂chiMeasure k s := by
  rw [← mul_sub_one]
  rcases le_or_gt k 1 with hk1 | hk1
  · refine (mul_nonpos_of_nonneg_of_nonpos hs ?_).trans (integral_id_chiMeasure_nonneg k s)
    rw [sub_nonpos, sqrt_le_one]
    exact hk1
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_mul]
    exact integral_id_chiMeasure_nonneg k 0
  refine (lt_of_le_of_lt ?_ (mul_sqrt_sub_one_lt_integral_id_chiMeasure (by linarith) hs)).le
  gcongr
  simpa [sub_le_iff_le_add] using sqrt_add_le_add_sqrt (k - 1) 1

/-- For degrees `k ≥ 1` and nonnegative scale `s`, the chi mean is at least `s * √(k / 2)`. -/
theorem mul_sqrt_div_two_le_integral_id_chiMeasure (hk : 1 ≤ k) (hs : 0 ≤ s) :
    s * √(k / 2) ≤ ∫ x, x ∂chiMeasure k s := by
  refine le_trans ?_ (mul_div_sqrt_add_one_le_integral_id_chiMeasure (by positivity) hs)
  rw [mul_div_assoc]
  gcongr
  rw [le_div_iff₀ (by positivity), ← sqrt_mul (by positivity)]
  exact (sqrt_le_sqrt (y := k ^ 2) (by nlinarith)).trans_eq (sqrt_sq (by positivity))

/-- If `A > 0`, `k ≥ 1` and `A ^ 2 ≥ k + 1/2 + 1/(16 (k + 2))`, then
`k / A - √k ≤ A - √(k + 1)`. -/
private theorem div_sub_sqrt_le_sub_sqrt_add_one {A : ℝ} (hk : 1 ≤ k) (hA : 0 < A)
    (hA2 : k + 1 / 2 + 1 / (16 * (k + 2)) ≤ A ^ 2) :
    k / A - √k ≤ A - √(k + 1) := by
  set u := √k
  set v := √(k + 1)
  have hu : u ^ 2 = k := sq_sqrt (by linarith)
  have hv : v ^ 2 = k + 1 := sq_sqrt (by linarith)
  have huv0 : 0 ≤ u * v := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  set φ := A ^ 2 - k with hφdef
  -- `φ ≥ (8 k + 17)/(16 (k + 2))`, cleared of denominators.
  have hφ : 8 * k + 17 ≤ 16 * (k + 2) * φ := by
    have h := hA2
    rw [show k + 1 / 2 + 1 / (16 * (k + 2)) = k + (8 * k + 17) / (16 * (k + 2)) by
      field_simp; ring, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)] at h
    linarith
  -- `4 k (u + v) ^ 2 ≥ 16 k ^ 2 + 8 k - 1`, from `2 u v ≥ 2 k + 1 - 1/(4 k)`.
  have huv : 16 * k ^ 2 + 8 * k - 1 ≤ 4 * k * (u + v) ^ 2 := by
    have hw : 8 * k ^ 2 + 4 * k - 1 ≤ 8 * k * (u * v) := by
      have hsq : (8 * k ^ 2 + 4 * k - 1) ^ 2 ≤ (8 * k * (u * v)) ^ 2 := by
        rw [mul_pow (8 * k), mul_pow u v, hu, hv]
        nlinarith
      exact abs_le_of_sq_le_sq' hsq (mul_nonneg (by linarith) huv0) |>.2
    nlinarith
  -- Hence `A ≤ φ (u + v)`.
  have hkey : A ≤ φ * (u + v) := by
    have hφ0 : 0 < φ := by nlinarith
    refine (pow_le_pow_iff_left₀ hA.le
      (mul_nonneg hφ0.le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) two_ne_zero).1 ?_
    have hA2' : A ^ 2 = k + φ := by rw [hφdef]; ring
    rw [hA2', mul_pow]
    -- `4 k (k + φ) ≤ φ ^ 2 (16 k ^ 2 + 8 k - 1) ≤ 4 k φ ^ 2 (u + v) ^ 2`
    have h2 : 4 * k * (k + φ) ≤ φ ^ 2 * (16 * k ^ 2 + 8 * k - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hφ hφ0.le, sq_nonneg φ]
    nlinarith [mul_le_mul_of_nonneg_left huv (sq_nonneg φ)]
  -- Finally `(v - u) A ≤ (v - u) φ (u + v) = φ`, which is the claim times `A`.
  have hvu : 0 ≤ v - u := sub_nonneg.2 (sqrt_le_sqrt (by linarith))
  have hprod : (v - u) * (u + v) = 1 := by nlinarith
  rw [div_sub' hA.ne', div_le_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_left hkey hvu, hprod]

/-- The unit-scale chi mean `a(k) = √2 Γ((k + 1)/2)/Γ(k/2)` satisfies
`a(k) - √k ≤ a(k + 1) - √(k + 1)` for `k ≥ 1`. -/
private theorem sqrt_two_mul_Gamma_div_Gamma_sub_sqrt_le (hk : 1 ≤ k) :
    √2 * Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2) - √k ≤
      √2 * Real.Gamma ((k + 1 + 1) / 2) / Real.Gamma ((k + 1) / 2) - √(k + 1) := by
  have hx : 0 < k / 2 := by positivity
  have hR := Real.add_one_div_four_add_le_sq_Gamma_add_one_div_Gamma_add_half hx.le
  rw [show (k + 1 + 1) / 2 = k / 2 + 1 by ring, show (k + 1) / 2 = k / 2 + 1 / 2 by ring,
    show Real.Gamma (k / 2) = Real.Gamma (k / 2 + 1) / (k / 2) by
      rw [Real.Gamma_add_one hx.ne']; field_simp]
  set R := Real.Gamma (k / 2 + 1) / Real.Gamma (k / 2 + 1 / 2) with hRdef
  rw [show √2 * Real.Gamma (k / 2 + 1 / 2) / (Real.Gamma (k / 2 + 1) / (k / 2)) =
      k / (√2 * R) by
    rw [hRdef]
    field_simp
    rw [sq_sqrt zero_le_two],
    show √2 * Real.Gamma (k / 2 + 1) / Real.Gamma (k / 2 + 1 / 2) = √2 * R by
      rw [hRdef, mul_div_assoc]]
  have hR0 : 0 < R := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by positivity))
  refine div_sub_sqrt_le_sub_sqrt_add_one hk (mul_pos (by positivity) hR0) ?_
  rw [mul_pow, sq_sqrt zero_le_two]
  have : 1 / (16 * (k + 2)) = 2 * (1 / (64 * (k / 2 + 1))) := by field_simp; ring
  rw [this]
  linarith

/-- The chi mean minus `s * √k` does not decrease when the degree `k ≥ 1` grows by one:
`∫ x ∂χ(k, s) - s √k ≤ ∫ x ∂χ(k + 1, s) - s √(k + 1)`. For `s > 0` this says that the gap
`s √k - E X` below the bound `integral_id_chiMeasure_le` shrinks along unit steps; it fails at
`k = 0`, where the left side is `0` and the right side is `s (√(2/π) - 1) < 0`. -/
theorem integral_id_chiMeasure_sub_mul_sqrt_le_integral_id_chiMeasure_add_one_sub_mul_sqrt
    (hk : 1 ≤ k) :
    ∫ x, x ∂chiMeasure k s - s * √k ≤ ∫ x, x ∂chiMeasure (k + 1) s - s * √(k + 1) := by
  rcases le_or_gt s 0 with hs | hs
  · simp only [chiMeasure_of_scale_nonpos hs, integral_zero_measure, zero_sub, neg_le_neg_iff]
    exact mul_le_mul_of_nonpos_left (sqrt_le_sqrt (by linarith)) hs
  rw [integral_id_chiMeasure (by linarith) hs, integral_id_chiMeasure (by linarith) hs]
  have h := mul_le_mul_of_nonneg_left (sqrt_two_mul_Gamma_div_Gamma_sub_sqrt_le hk) hs.le
  convert h using 1 <;> ring

/-- Along the natural degrees `k ≥ 1`, the chi mean minus `s * √k` is monotone. -/
theorem monotoneOn_integral_id_chiMeasure_sub_mul_sqrt (s : ℝ) :
    MonotoneOn (fun k : ℕ ↦ ∫ x, x ∂chiMeasure k s - s * √k) {k | 1 ≤ k} :=
  monotoneOn_nat_Ici_of_le_succ fun n hn ↦ by
    simpa only [Nat.cast_add_one] using
      integral_id_chiMeasure_sub_mul_sqrt_le_integral_id_chiMeasure_add_one_sub_mul_sqrt
        (k := n) (s := s) (by exact_mod_cast hn)

/-- Every exponential moment of a chi law is integrable in every parameter regime. -/
theorem integrable_exp_mul_id_chiMeasure (k s t : ℝ) :
    Integrable (fun x : ℝ ↦ exp (t * x)) (chiMeasure k s) := by
  by_cases hs : 0 < s
  swap
  · simp [chiMeasure_of_scale_nonpos (le_of_not_gt hs)]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [chiMeasure_of_neg hk]
  · rw [chiMeasure_zero hs]
    exact integrable_dirac (by simp)
  · rw [chiMeasure_eq_map_gammaMeasure hk hs,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def]
    have hdom := (integrable_exp_mul_id_gammaMeasure (half_pos hk) one_half_pos
      (t := 1 / 4) (by norm_num)).const_mul (exp ((t * s) ^ 2))
    apply hdom.mono' (by fun_prop)
    filter_upwards [ae_pos_gammaMeasure (k / 2) (1 / 2)] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    apply exp_le_exp.2
    have _ := sq_nonneg (t * s - √x / 2)
    have hsqrt := sq_sqrt hx.le
    nlinarith

/-- The exact exponential-integrability domain of every chi law is the whole real line. -/
@[simp]
theorem integrableExpSet_id_chiMeasure (k s : ℝ) :
    integrableExpSet id (chiMeasure k s) = univ := by
  ext t
  simp only [integrableExpSet, id_eq, mem_ofPred_eq, mem_univ, iff_true]
  exact integrable_exp_mul_id_chiMeasure k s t

end TauCeti.Probability
