/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quadratic upper bounds for the real exponential

Mathlib records the lower bound `1 + x + x ^ 2 / 2 ≤ exp x` for `0 ≤ x`
(`Real.quadratic_le_exp_of_nonneg`). This file supplies the matching upper bounds:

* `Real.exp_le_one_add_add_sq_div_two_of_nonpos`: for `x ≤ 0`,
  `exp x ≤ 1 + x + x ^ 2 / 2`;
* `Real.exp_le_one_add_add_sq_div_of_le`: if `x ≤ c` with `0 ≤ c < 3`, then
  `exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3))`;
* `Real.exp_le_one_add_add_sq_div_two_mul_exp_abs`: for every real `x`,
  `exp x ≤ 1 + x + x ^ 2 / 2 * exp |x|`;
* `Real.sq_mul_exp_sub_one_sub_le_of_le`: if `x ≤ c` with `0 ≤ c`, then
  `c ^ 2 * (exp x - 1 - x) ≤ x ^ 2 * (exp c - 1 - c)`, so that for `c > 0` the remainder
  `exp x - 1 - x` is at most `x ^ 2 * (exp c - 1 - c) / c ^ 2`;
* `Real.exp_mul_sub_le_one_add_add_mul_exp`: for `0 ≤ m ≤ B`, `0 ≤ u` and `B * |θ| ≤ 1 / 2`,
  `exp (θ * (B * u - m)) ≤ 1 + θ * (B * u - m) + 12 * B ^ 2 * θ ^ 2 * exp u`;
* `Real.one_sub_rpow_neg_half_le_exp`: for `0 ≤ u ≤ 1 / 2`,
  `(1 - u) ^ (-1 / 2 : ℝ) ≤ exp u`.

For positive arguments the bounds are read off the series
`exp x - 1 - x = ∑ₙ x ^ (n + 2) / (n + 2)!` (`Real.hasSum_pow_add_two_div_factorial`).

The Bernstein bound applied to `t X` for a centred random variable `X ≤ b` controls the
moment-generating function by the second moment, while the two-sided remainder bound and the
`(1 - u) ^ (-1 / 2)` bound play the corresponding roles for centred sub-exponential variables and
Gaussian quadratic forms. For a nonnegative variable centred at its mean, the remainder bound takes
the form `Real.exp_mul_sub_le_one_add_add_mul_exp`. The comparison of remainders
`Real.sq_mul_exp_sub_one_sub_le_of_le` is the corresponding step of Bennett's inequality.

In the other direction, the lower bound gives
`Real.neg_mul_abs_sub_sq_div_le_mul_add_mul_exp_div`: for `V > 0`,
`-S |t| - S ^ 2 / V ≤ t S + V exp (2 t) / 2`. This controls the part of a Liouville-type energy
`∫ (K u + e^(2u) / 2) dV` carried by the mean `t` of `u`, with `S = ∫ K dV` and `V` the volume
(`TauCeti.Manifold.exists_le_liouvilleEnergy_add`).

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press (2018), §§2.7, 6.2.
-/

public section

open scoped Nat

namespace Real

/-- For `x ≤ 0`, the exponential lies below its second-order Taylor polynomial at `0`. -/
theorem exp_le_one_add_add_sq_div_two_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    exp x ≤ 1 + x + x ^ 2 / 2 := by
  -- `p = 1 - x + x ^ 2 / 2 ≤ exp (-x)` and `p * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 ≥ 1`.
  have hp : 0 < 1 + -x + (-x) ^ 2 / 2 := by nlinarith
  have hle := quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
  have hmul : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine le_of_mul_le_mul_right ?_ hp
  calc exp x * (1 + -x + (-x) ^ 2 / 2) ≤ exp x * exp (-x) :=
        mul_le_mul_of_nonneg_left hle (exp_pos x).le
    _ = 1 := hmul
    _ ≤ (1 + x + x ^ 2 / 2) * (1 + -x + (-x) ^ 2 / 2) := by nlinarith [pow_two_nonneg (x ^ 2)]

/-- The second-order Taylor remainder of the exponential is the tail of its series:
`exp x - 1 - x = ∑ₙ x ^ (n + 2) / (n + 2)!`. -/
theorem hasSum_pow_add_two_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 2) / (n + 2)!) (exp x - 1 - x) := by
  have hs : HasSum (fun n : ℕ ↦ x ^ n / n !) (exp x) :=
    exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x
  simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hs

/-- For `0 ≤ x ≤ c < 3`, the remainder `exp x - 1 - x` is at most `x ^ 2 / (2 * (1 - c / 3))`. -/
private theorem exp_le_one_add_add_sq_div_of_nonneg_of_le {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c)
    (hc : c < 3) : exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
  have hc0 : 0 ≤ c := hx.trans hxc
  have hs2 := hasSum_pow_add_two_div_factorial x
  have hg : HasSum (fun n : ℕ ↦ x ^ 2 / 2 * (c / 3) ^ n) (x ^ 2 / 2 * (1 - c / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hterm (n : ℕ) : x ^ (n + 2) / (n + 2)! ≤ x ^ 2 / 2 * (c / 3) ^ n := by
    have hfac : (2 * 3 ^ n : ℝ) ≤ (n + 2)! := by
      rw [add_comm n 2]
      exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := 2) (n := n)
    have hxn : x ^ n ≤ c ^ n := pow_le_pow_left₀ hx hxc n
    rw [div_le_iff₀ (by positivity), div_pow, pow_add]
    calc x ^ n * x ^ 2 ≤ c ^ n * x ^ 2 := mul_le_mul_of_nonneg_right hxn (by positivity)
      _ = x ^ 2 / 2 * (c ^ n / 3 ^ n) * (2 * 3 ^ n) := by field_simp
      _ ≤ x ^ 2 / 2 * (c ^ n / 3 ^ n) * (n + 2)! := by gcongr
  have := hasSum_le hterm hs2 hg
  rw [mul_comm 2, ← div_div, div_eq_mul_inv _ (1 - c / 3)]
  linarith

/-- **Bernstein's exponential bound.** If `x ≤ c` with `0 ≤ c < 3`, then
`exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3))`. Only an upper bound on `x` is needed: negative `x`
are covered by `Real.exp_le_one_add_add_sq_div_two_of_nonpos`. -/
theorem exp_le_one_add_add_sq_div_of_le {x c : ℝ} (hxc : x ≤ c) (hc0 : 0 ≤ c) (hc3 : c < 3) :
    exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
  rcases le_total x 0 with hx | hx
  · refine (exp_le_one_add_add_sq_div_two_of_nonpos hx).trans ?_
    gcongr
    · nlinarith
    · linarith
  · exact exp_le_one_add_add_sq_div_of_nonneg_of_le hx hxc hc3

/-- Real numbers `S`, `t` and `V > 0` satisfy `t S + V exp (2 t) / 2 ≥ -S |t| - S ^ 2 / V`. For
`t ≥ 0` this follows from `exp (2 t) ≥ 1 + 2 t + 2 t ^ 2` and `(V t + S) ^ 2 ≥ 0`. -/
theorem neg_mul_abs_sub_sq_div_le_mul_add_mul_exp_div {S V t : ℝ} (hV : 0 < V) :
    -S * |t| - S ^ 2 / V ≤ t * S + V * exp (2 * t) / 2 := by
  have hq : 0 ≤ S ^ 2 / V := by positivity
  have hVq : V * (S ^ 2 / V) = S ^ 2 := mul_div_cancel₀ _ hV.ne'
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht]
    nlinarith [exp_pos (2 * t)]
  · rw [abs_of_nonneg ht]
    have hexp := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * t)
    -- `V t² + 2 t S + S² / V = (V t + S)² / V ≥ 0`.
    have hsq : 0 ≤ V * (V * t ^ 2 + 2 * t * S + S ^ 2 / V) := by
      nlinarith [sq_nonneg (V * t + S)]
    have := (mul_nonneg_iff_of_pos_left hV).1 hsq
    nlinarith [mul_le_mul_of_nonneg_left hexp hV.le]

/-- For every real `x`, the second-order Taylor remainder `exp x - 1 - x` is bounded above by
`x ^ 2 / 2 * exp |x|`. -/
theorem exp_le_one_add_add_sq_div_two_mul_exp_abs (x : ℝ) :
    exp x ≤ 1 + x + x ^ 2 / 2 * exp |x| := by
  rcases le_total x 0 with hx | hx
  · refine (exp_le_one_add_add_sq_div_two_of_nonpos hx).trans ?_
    nlinarith [sq_nonneg x, one_le_exp (abs_nonneg x)]
  · rw [abs_of_nonneg hx]
    have hs : HasSum (fun n : ℕ ↦ x ^ n / n !) (exp x) :=
      exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x
    have hs2 := hasSum_pow_add_two_div_factorial x
    have hterm (n : ℕ) : x ^ (n + 2) / (n + 2)! ≤ x ^ 2 / 2 * (x ^ n / n !) := by
      have hnat : 2 * n ! ≤ (n + 2) * ((n + 1) * n !) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by lia)
      have hfac : (2 * n ! : ℝ) ≤ (n + 2)! := by exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity), pow_add]
      calc x ^ n * x ^ 2 = x ^ 2 / 2 * (x ^ n / n !) * (2 * n !) := by field_simp
        _ ≤ x ^ 2 / 2 * (x ^ n / n !) * (n + 2)! := by gcongr
    linarith [hasSum_le hterm hs2 (hs.mul_left (x ^ 2 / 2))]

/-- **The exponential remainder grows at least quadratically.** If `x ≤ c` with `0 ≤ c`, then
`c ^ 2 * (exp x - 1 - x) ≤ x ^ 2 * (exp c - 1 - c)`. For `c > 0` this says that
`exp x ≤ 1 + x + x ^ 2 * (exp c - 1 - c) / c ^ 2`, i.e. that
`(exp x - 1 - x) / x ^ 2 ≤ (exp c - 1 - c) / c ^ 2` for `x ≠ 0`; it is the pointwise bound behind
Bennett's inequality. -/
theorem sq_mul_exp_sub_one_sub_le_of_le {x c : ℝ} (hxc : x ≤ c) (hc : 0 ≤ c) :
    c ^ 2 * (exp x - 1 - x) ≤ x ^ 2 * (exp c - 1 - c) := by
  rcases le_total x 0 with hx | hx
  · -- `exp x - 1 - x ≤ x ^ 2 / 2 ≤ ...` for `x ≤ 0`, and `c ^ 2 / 2 ≤ exp c - 1 - c` for `c ≥ 0`.
    have hxle := exp_le_one_add_add_sq_div_two_of_nonpos hx
    have hcle := quadratic_le_exp_of_nonneg hc
    calc c ^ 2 * (exp x - 1 - x) ≤ c ^ 2 * (x ^ 2 / 2) := by gcongr; linarith
      _ = x ^ 2 * (c ^ 2 / 2) := by ring
      _ ≤ x ^ 2 * (exp c - 1 - c) := by gcongr; linarith
  · -- Compare the series of both sides termwise, using `x ^ n ≤ c ^ n`.
    refine hasSum_le (fun n ↦ ?_) ((hasSum_pow_add_two_div_factorial x).mul_left (c ^ 2))
      ((hasSum_pow_add_two_div_factorial c).mul_left (x ^ 2))
    have hxn : x ^ n ≤ c ^ n := pow_le_pow_left₀ hx hxc n
    calc c ^ 2 * (x ^ (n + 2) / (n + 2)!) = x ^ 2 * c ^ 2 / (n + 2)! * x ^ n := by ring
      _ ≤ x ^ 2 * c ^ 2 / (n + 2)! * c ^ n := by gcongr
      _ = x ^ 2 * (c ^ (n + 2) / (n + 2)!) := by ring

/-- For `0 ≤ m ≤ B`, `0 ≤ u` and `B * |θ| ≤ 1 / 2`, the exponential of `θ * (B * u - m)` is at
most its linear part plus `12 * B ^ 2 * θ ^ 2 * exp u`. With `u = Y / B` for a nonnegative variable
`Y` of mean `m`, this bounds the exponential moment of `Y - m` by the exponential moment of `Y / B`.
-/
theorem exp_mul_sub_le_one_add_add_mul_exp {B m θ u : ℝ} (hm0 : 0 ≤ m) (hmB : m ≤ B)
    (hθ : B * |θ| ≤ 1 / 2) (hu0 : 0 ≤ u) :
    exp (θ * (B * u - m)) ≤ 1 + θ * (B * u - m) + 12 * B ^ 2 * θ ^ 2 * exp u := by
  have hB : 0 ≤ B := hm0.trans hmB
  have hexp_half_le : exp (1 / 2 : ℝ) ≤ 3 := by
    have h := mul_le_mul_of_nonneg_right
      (exp_neg (1 / 2 : ℝ) ▸ add_one_le_exp (-(1 / 2 : ℝ))) (exp_pos (1 / 2 : ℝ)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at h; linarith
  set z := B * u - m
  have hBu : 0 ≤ B * u := mul_nonneg hB hu0
  have hZ_abs : |z| ≤ B * (u + 1) := abs_le.2 ⟨by linarith, by linarith⟩
  have hθZ : |θ * z| ≤ u / 2 + 1 / 2 := (abs_mul θ z) ▸
    (mul_le_mul_of_nonneg_left hZ_abs (abs_nonneg θ)).trans
      (by linarith [mul_le_mul_of_nonneg_right hθ (by positivity : 0 ≤ u + 1)])
  have hu_quad : (u + 1) ^ 2 ≤ 8 * exp (u / 2) := by
    have hpoly : (u + 1) ^ 2 ≤ 8 * (1 + u / 2 + (u / 2) ^ 2 / 2) := by nlinarith
    linarith [hpoly, Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 2)]
  have hu_exp : (u + 1) ^ 2 * exp (u / 2 + 1 / 2) ≤ 24 * exp u := by
    have hmul := mul_le_mul hu_quad (mul_le_mul_of_nonneg_left hexp_half_le (exp_pos (u / 2)).le)
      (by positivity) (by positivity)
    have hexp_sq : exp (u / 2) * exp (u / 2) = exp u := by rw [← exp_add]; ring_nf
    rw [exp_add]; linarith [hexp_sq]
  have h1 : (θ * z) ^ 2 / 2 * exp |θ * z| ≤
      (B ^ 2 * θ ^ 2 / 2) * ((u + 1) ^ 2 * exp (u / 2 + 1 / 2)) := by
    have hZ_sq : (θ * z) ^ 2 ≤ B ^ 2 * θ ^ 2 * (u + 1) ^ 2 := by
      have habs_sq : (θ * z) ^ 2 = θ ^ 2 * |z| ^ 2 := by rw [sq_abs]; ring
      rw [habs_sq]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) hZ_abs 2, sq_nonneg θ]
    have hreassoc : (B ^ 2 * θ ^ 2 / 2) * ((u + 1) ^ 2 * exp (u / 2 + 1 / 2)) =
        (B ^ 2 * θ ^ 2 * (u + 1) ^ 2 / 2) * exp (u / 2 + 1 / 2) := by ring
    rw [hreassoc]
    exact mul_le_mul (by linarith) (exp_le_exp.2 hθZ) (exp_pos _).le (by positivity)
  exact (Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (θ * z)).trans
    (by linarith [mul_le_mul_of_nonneg_left hu_exp (by positivity : 0 ≤ B ^ 2 * θ ^ 2 / 2)])

/-- For `0 ≤ u ≤ 1 / 2`, the Gaussian quadratic-form factor `(1 - u) ^ (-1 / 2)` is bounded above
by `exp u`. -/
theorem one_sub_rpow_neg_half_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 - u) ^ (-1 / 2 : ℝ) ≤ exp u := by
  have hu1 : 0 < 1 - u := by linarith
  have hexp : exp (-(2 * u)) ≤ 1 - u :=
    (exp_le_one_add_add_sq_div_two_of_nonpos (by linarith)).trans (by nlinarith)
  rw [← rpow_le_rpow_iff (rpow_nonneg hu1.le _) (exp_pos u).le (by norm_num : (0 : ℝ) < 2),
    ← rpow_mul hu1.le, (by norm_num : (-1 / 2 : ℝ) * 2 = -1), rpow_neg_one, ← exp_mul,
    mul_comm u 2, ← neg_neg (2 * u), exp_neg]
  exact inv_anti₀ (exp_pos _) hexp

end Real
