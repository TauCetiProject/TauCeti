/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quadratic upper bounds for the real exponential

Mathlib records the lower bound `1 + x + x ^ 2 / 2 ≤ exp x` for `0 ≤ x`
(`Real.quadratic_le_exp_of_nonneg`). This file supplies the matching upper bounds:

* `Real.exp_le_one_add_add_sq_div_two_of_nonpos`: for `x ≤ 0`,
  `exp x ≤ 1 + x + x ^ 2 / 2`;
* `Real.sum_mul_exp_mul_le_exp_of_le`: its consequence for nonnegative weights `p` summing to `1`
  and values `f i ≤ c`, bounding `∑ i, p i * exp (t * f i)` for `0 ≤ t` by the exponential of
  `t * ∑ i, p i * f i + t ^ 2 / 2 * ∑ i, p i * (c - f i) ^ 2`;
* `Real.exp_neg_le_of_one_le_mul_quadratic`: if `1 ≤ q * (1 + x₀ + x₀ ^ 2 / 2)` with `0 ≤ x₀ ≤ x`,
  then `exp (-x) ≤ q`;
* `Real.exp_le_one_add_add_sq_div_of_le`: if `x ≤ c` with `c < 3`, then
  `exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3))`;
* `Real.exp_le_one_add_add_sq_div_two_mul_exp_abs`: for every real `x`,
  `exp x ≤ 1 + x + x ^ 2 / 2 * exp |x|`;
* `Real.exp_mul_sub_le_one_add_add_mul_exp`: for `0 ≤ m ≤ B`, `0 ≤ u` and `B * |θ| ≤ 1 / 2`,
  `exp (θ * (B * u - m)) ≤ 1 + θ * (B * u - m) + 12 * B ^ 2 * θ ^ 2 * exp u`;
* `Real.one_sub_rpow_neg_half_le_exp`: for `0 ≤ u ≤ 1 / 2`,
  `(1 - u) ^ (-1 / 2 : ℝ) ≤ exp u`.
* `Real.abs_add_sq_add_one_le_mul_exp`: for `0 < δ` and `s ≤ t`,
  `|t| + t ^ 2 + 1 ≤ (1 + δ⁻¹ + 2 * δ⁻¹ ^ 2) * exp (2 * δ * |s|) * exp (δ * t)`.
* `Real.monotoneOn_exp_sub_sub_one_div_sq`: monotonicity of `(exp x - x - 1) / x ^ 2` on `{0}ᶜ`.
* `Real.tendsto_exp_sub_sub_one_div_sq`: this ratio tends to `1 / 2` at `0`.
* `Real.exp_sub_sub_one_le_div_sq_mul`: for `x ≤ b` with `b ≠ 0`,
  `exp x - x - 1 ≤ (x / b) ^ 2 * (exp b - b - 1)`.
* `Real.hasSum_pow_add_div_factorial`, `Real.hasSum_pow_add_two_div_factorial`, and
  `Real.hasSum_pow_add_three_div_factorial`: shifted exponential Taylor series starting at degree
  `m` (and specializations to degrees `2` and `3`).
* `Real.exp_sub_sub_one_le_sq_div_two_add_tsum`: for every real `u`,
  `exp u - u - 1 ≤ u ^ 2 / 2 + ∑' k : ℕ, (max u 0) ^ (k + 3) / (k + 3)!`.
* `TauCeti.ofReal_exp_mul_sub_sub_one_le_add_tsum`: pointwise `ENNReal.ofReal` series bound for
  `exp (t * x) - t * x - 1` when `0 ≤ t`.

The Bernstein bound applied to `t X` for a centred random variable `X ≤ b` controls the
moment-generating function by the second moment, while the two-sided remainder bound and the
`(1 - u) ^ (-1 / 2)` bound play the corresponding roles for centred sub-exponential variables and
Gaussian quadratic forms. For a nonnegative variable centred at its mean, the remainder bound takes
the form `Real.exp_mul_sub_le_one_add_add_mul_exp`.
The weighted form `Real.sum_mul_exp_mul_le_exp_of_le` is the one-round potential step of
exponential weights for payoffs bounded above but not below (`TauCeti.regret_hedge_le_of_le`).

In the other direction, the lower bound gives
`Real.neg_mul_abs_sub_sq_div_le_mul_add_mul_exp_div`: for `V > 0`,
`-S |t| - S ^ 2 / V ≤ t S + V exp (2 t) / 2`. This controls the part of a Liouville-type energy
`∫ (K u + e^(2u) / 2) dV` carried by the mean `t` of `u`, with `S = ∫ K dV` and `V` the volume
(`TauCeti.Manifold.exists_le_liouvilleEnergy_add`).

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §§2.7–2.8.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press (2018), §§2.7, 6.2.
-/

public section

open scoped Nat ENNReal

namespace Real

/-- The exponential series shifted by `m` sums to
`exp x - ∑ i ∈ Finset.range m, x ^ i / (i ! : ℝ)`. -/
theorem hasSum_pow_add_div_factorial (m : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + m) / ((n + m)! : ℝ))
      (exp x - ∑ i ∈ Finset.range m, x ^ i / (i ! : ℝ)) := by
  have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (exp x) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact (hasSum_nat_add_iff' m).2 hexp

/-- The exponential series shifted by `2` sums to `exp x - 1 - x`. -/
theorem hasSum_pow_add_two_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2)! : ℝ)) (exp x - 1 - x) := by
  simpa [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one, sub_sub] using
    hasSum_pow_add_div_factorial 2 x

/-- The Padé-type bound `6 + 2 t ≤ exp t * (6 - 4 t + t ^ 2)` for every real `t`: the difference of
the two sides is convex, with second derivative `exp t * t ^ 2`, and is critical at `0`, where it
vanishes. -/
private theorem six_add_two_mul_le_exp_mul (t : ℝ) :
    6 + 2 * t ≤ exp t * (6 - 4 * t + t ^ 2) := by
  have hd1 (t : ℝ) : HasDerivAt (fun t ↦ exp t * (2 - 2 * t + t ^ 2) - 2) (exp t * t ^ 2) t := by
    have h := ((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).add
      (hasDerivAt_pow 2 t)
    exact (((Real.hasDerivAt_exp t).mul h).sub_const 2).congr_deriv (by simp; ring)
  have hd2 (t : ℝ) : HasDerivAt (fun t ↦ exp t * (6 - 4 * t + t ^ 2) - 6 - 2 * t)
      (exp t * (2 - 2 * t + t ^ 2) - 2) t := by
    have h := ((hasDerivAt_const t (6 : ℝ)).sub ((hasDerivAt_id t).const_mul 4)).add
      (hasDerivAt_pow 2 t)
    exact ((((Real.hasDerivAt_exp t).mul h).sub_const 6).sub
      ((hasDerivAt_id t).const_mul 2)).congr_deriv (by simp; ring)
  have hconv : ConvexOn ℝ Set.univ fun t ↦ exp t * (6 - 4 * t + t ^ 2) - 6 - 2 * t := by
    refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hd2 t).differentiableAt) ?_
    rw [funext fun t ↦ (hd2 t).deriv]
    exact monotone_of_hasDerivAt_nonneg hd1 fun t ↦ mul_nonneg (exp_pos t).le (sq_nonneg t)
  have hmin := hconv.isMinOn_of_rightDeriv_eq_zero (x := 0) (by simp) (by
    rw [(hd2 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    simp) (Set.mem_univ t)
  simp only [Set.mem_ofPred_eq, exp_zero] at hmin
  linarith

/-- **Bernstein's exponential bound.** If `x ≤ c` with `c < 3`, then
`exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3))`. Only an upper bound on `x` is needed, and it may be
negative; for `x ≤ 0 ≤ c` the bound `Real.exp_le_one_add_add_sq_div_two_of_nonpos` is sharper. -/
theorem exp_le_one_add_add_sq_div_of_le {x c : ℝ} (hxc : x ≤ c) (hc3 : c < 3) :
    exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
  have h6 : 0 < 6 - 2 * x := by linarith
  -- The case `c = x` is `six_add_two_mul_le_exp_mul` at `-x`; the bound increases with `c`.
  have hk : exp x * (6 - 2 * x) ≤ 6 + 4 * x + x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (six_add_two_mul_le_exp_mul (-x)) (exp_pos x).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h
    linarith
  calc exp x ≤ (6 + 4 * x + x ^ 2) / (6 - 2 * x) := (le_div_iff₀ h6).2 hk
    _ = 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
      have : 6 - x * 2 ≠ 0 := by linarith
      have : 3 - x ≠ 0 := by linarith
      field_simp
      ring
    _ ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
      have : 0 < 1 - c / 3 := by linarith
      gcongr

/-- For `x ≤ 0`, the exponential lies below its second-order Taylor polynomial at `0`. -/
theorem exp_le_one_add_add_sq_div_two_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    exp x ≤ 1 + x + x ^ 2 / 2 := by
  simpa using exp_le_one_add_add_sq_div_of_le hx (by norm_num)

/-- **A second-order bound for weighted exponentials of values bounded above.** For nonnegative
weights `p` summing to `1`, values `f i ≤ c` wherever `p i ≠ 0` and `0 ≤ t`, the weighted sum of
`exp (t * f i)` is at most `exp` of `t` times the weighted mean of `f` plus `t ^ 2 / 2` times the
weighted mean of the squared shortfall `(c - f i) ^ 2`. No lower bound on `f` is needed. -/
theorem sum_mul_exp_mul_le_exp_of_le {ι : Type*} [Fintype ι] {p f : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {c t : ℝ} (hf : ∀ i, p i ≠ 0 → f i ≤ c) (ht : 0 ≤ t) :
    ∑ i, p i * exp (t * f i) ≤
      exp (t * ∑ i, p i * f i + t ^ 2 / 2 * ∑ i, p i * (c - f i) ^ 2) := by
  -- Write `exp (t * f i) = exp (t * c) * exp (-(t * (c - f i)))`, where the second exponent is
  -- nonpositive, and bound that factor by its second-order Taylor polynomial.
  have hterm (i : ι) : p i * exp (t * f i) ≤ exp (t * c) *
      (p i + t * (p i * f i) - t * c * p i + t ^ 2 / 2 * (p i * (c - f i) ^ 2)) := by
    rcases eq_or_ne (p i) 0 with h | h
    · simp [h]
    have hx : -(t * (c - f i)) ≤ 0 := neg_nonpos.2 (mul_nonneg ht (sub_nonneg.2 (hf i h)))
    have hexp : exp (t * f i) = exp (t * c) * exp (-(t * (c - f i))) := by
      rw [← exp_add]
      congr 1
      ring
    calc p i * exp (t * f i) ≤
          p i * (exp (t * c) * (1 + -(t * (c - f i)) + (-(t * (c - f i))) ^ 2 / 2)) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq_div_two_of_nonpos hx)
              (exp_pos _).le) (hp0 i)
      _ = _ := by ring
  calc ∑ i, p i * exp (t * f i) ≤ exp (t * c) *
        (1 + (t * ∑ i, p i * f i - t * c + t ^ 2 / 2 * ∑ i, p i * (c - f i) ^ 2)) := by
        refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1]
        ring
    _ ≤ exp (t * c) *
        exp (t * ∑ i, p i * f i - t * c + t ^ 2 / 2 * ∑ i, p i * (c - f i) ^ 2) := by
        gcongr
        linarith only [add_one_le_exp
          (t * ∑ i, p i * f i - t * c + t ^ 2 / 2 * ∑ i, p i * (c - f i) ^ 2)]
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

/-- **Scaled Bernstein bound.** For `x ≤ b`, `0 ≤ t` and `t * b < 3`, the
exponential `exp (t * x)` is bounded by a quadratic in `x`. -/
theorem exp_mul_le_one_add_mul_add_mul_sq_of_le {x b t : ℝ} (hxb : x ≤ b)
    (ht : 0 ≤ t) (htb : t * b < 3) :
    exp (t * x) ≤ 1 + t * x + t ^ 2 / (2 * (1 - t * b / 3)) * x ^ 2 := by
  have := exp_le_one_add_add_sq_div_of_le (mul_le_mul_of_nonneg_left hxb ht) htb
  convert this using 2
  ring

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

private theorem sub_two_mul_exp_add_add_two_nonpos {x : ℝ} (hx : x ≤ 0) :
    (x - 2) * exp x + x + 2 ≤ 0 := by
  let h : ℝ → ℝ := fun y ↦ (y - 2) * exp y + y + 2
  let h' : ℝ → ℝ := fun y ↦ (y - 1) * exp y + 1
  have hh' (y : ℝ) : HasDerivAt h' (y * exp y) y := by
    have ha : HasDerivAt (fun z : ℝ ↦ (z - 1) * exp z) (1 * exp y + (y - 1) * exp y) y :=
      ((hasDerivAt_id y).sub_const 1).mul (hasDerivAt_exp y)
    convert ha.add_const 1 using 1
    ring
  have hh'_anti : AntitoneOn h' (Set.Iic 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun y _ ↦ (hh' y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hh' y).hasDerivWithinAt)
      (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (interior_subset hy) (exp_pos y).le)
  have hh (y : ℝ) : HasDerivAt h (h' y) y := by
    have ha : HasDerivAt (fun z : ℝ ↦ (z - 2) * exp z) (1 * exp y + (y - 2) * exp y) y :=
      ((hasDerivAt_id y).sub_const 2).mul (hasDerivAt_exp y)
    convert (ha.add (hasDerivAt_id y)).add_const 2 using 1
    · ext z; dsimp [h]
    · dsimp [h']; ring
  have hh_mono : MonotoneOn h (Set.Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun y _ ↦ (hh y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hh y).hasDerivWithinAt) (fun y hy ↦ ?_)
    have hy0 : y ≤ 0 := interior_subset hy
    have h0 : h' 0 = 0 := by simp [h']
    have hle : h' 0 ≤ h' y := hh'_anti hy0 (by simp : (0 : ℝ) ∈ Set.Iic 0) hy0
    linarith [h0, hle]
  simpa [h] using hh_mono hx (by simp : (0 : ℝ) ∈ Set.Iic 0) hx

/-- On `{0}ᶜ`, the ratio `(exp x - x - 1) / x ^ 2` is monotone. -/
theorem monotoneOn_exp_sub_sub_one_div_sq :
    MonotoneOn (fun x : ℝ ↦ (exp x - x - 1) / x ^ 2) {0}ᶜ := by
  have hIio : MonotoneOn (fun x : ℝ ↦ (exp x - x - 1) / x ^ 2) (Set.Iio 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 0)
      (f' := fun x ↦ ((x - 2) * exp x + x + 2) / x ^ 3) ?_ ?_ ?_
    · intro x hx
      exact (((continuous_exp.continuousAt.sub continuousAt_id).sub continuousAt_const).div
        (continuous_pow 2).continuousAt (pow_ne_zero 2 (Set.mem_Iio.1 hx).ne)).continuousWithinAt
    · intro x hx
      have hx0 : x < 0 := interior_subset hx
      have hnum : HasDerivAt (fun y : ℝ ↦ exp y - y - 1) (exp x - 1) x :=
        ((hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1
      have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert (hnum.div hden (pow_ne_zero 2 hx0.ne)).hasDerivWithinAt using 1
      field_simp
      ring
    · intro x hx
      have hx0 : x < 0 := interior_subset hx
      exact div_nonneg_of_nonpos (sub_two_mul_exp_add_add_two_nonpos hx0.le)
        ((by decide : Odd 3).pow_neg hx0).le
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hx with hxneg | hxpos <;> rcases lt_or_gt_of_ne hy with hyneg | hypos
  · exact hIio hxneg hyneg hxy
  · have h1 : (exp x - x - 1) / x ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero hx) two_pos]
      linarith [exp_le_one_add_add_sq_div_two_of_nonpos hxneg.le]
    have h2 : 1 / 2 ≤ (exp y - y - 1) / y ^ 2 := by
      rw [div_le_div_iff₀ two_pos (sq_pos_of_ne_zero hy)]
      linarith [quadratic_le_exp_of_nonneg hypos.le]
    exact h1.trans h2
  · linarith
  · have hdiv (z : ℝ) (hz : z ≠ 0) :
        HasSum (fun n : ℕ ↦ z ^ n / (n + 2)!) ((exp z - z - 1) / z ^ 2) := by
      convert (hasSum_pow_add_two_div_factorial z).mul_left (z ^ 2)⁻¹ using 1
      · ext n; rw [pow_add]; field_simp
      · ring
    exact hasSum_le (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hxpos.le hxy n)
      (by positivity)) (hdiv x hx) (hdiv y hy)

/-- The ratio `(exp x - x - 1) / x ^ 2` tends to `1 / 2` at `0`. -/
theorem tendsto_exp_sub_sub_one_div_sq :
    Filter.Tendsto (fun x : ℝ ↦ (exp x - x - 1) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  have h := ((exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const (1 / 2)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

/-- Scalar exponential comparison for Bennett's inequality: for all `x ≤ b` with `b ≠ 0`,
`exp x - x - 1 ≤ (x / b) ^ 2 * (exp b - b - 1)`. -/
theorem exp_sub_sub_one_le_div_sq_mul {x b : ℝ} (hxb : x ≤ b) (hb : b ≠ 0) :
    exp x - x - 1 ≤ (x / b) ^ 2 * (exp b - b - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := mul_le_mul_of_nonneg_right (monotoneOn_exp_sub_sub_one_div_sq hx hb hxb) (sq_nonneg x)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hx)] at this
  exact this.trans_eq (by ring)

/-- The exponential series shifted by `3` sums to `exp x - 1 - x - x ^ 2 / 2`. -/
theorem hasSum_pow_add_three_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ (k + 3) / ((k + 3)! : ℝ)) (exp x - 1 - x - x ^ 2 / 2) := by
  simpa [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    sub_sub] using hasSum_pow_add_div_factorial 3 x

/-- For every real `u`, `exp u - u - 1` is bounded above by `u ^ 2 / 2` plus the positive-part
exponential tail series starting at degree `3`. -/
theorem exp_sub_sub_one_le_sq_div_two_add_tsum (u : ℝ) :
    exp u - u - 1 ≤ u ^ 2 / 2 + ∑' k : ℕ, (max u 0) ^ (k + 3) / ((k + 3)! : ℝ) := by
  rw [(hasSum_pow_add_three_div_factorial (max u 0)).tsum_eq]
  rcases le_or_gt u 0 with hu | hu
  · rw [max_eq_right hu]
    have h0 : exp 0 - 1 - 0 - (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [h0]
    linarith [exp_le_one_add_add_sq_div_two_of_nonpos hu]
  · simp only [max_eq_left hu.le]
    linarith

/-- For nonnegative `d`, the rational function `12 d² / (5 + d² / 2)` is a lower bound
for `exp d`. -/
theorem twelve_mul_sq_le_mul_exp_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    12 * d ^ 2 ≤ (5 + d ^ 2 / 2) * exp d := by
  -- Combine tangents to exp d and exp d / d² at 8/5 so their slopes cancel.
  have he : 123 / 25 ≤ exp (8 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) 7
    norm_num [Finset.sum_range_succ] at h
    linarith
  have ht (x : ℝ) : exp (8 / 5) * (x + 1) ≤ exp (8 / 5 + x) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  have hsq : (5 * d / 8) ^ 2 ≤ exp (2 * (5 * d / 8 - 1)) := by
    rw [two_mul, exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (5 * d / 8 - 1)]) 2
  have h₁ := mul_le_mul_of_nonneg_left (ht (-(d - 8 / 5) / 4)) (sq_nonneg (5 * d / 8))
  have h₂ := mul_le_mul_of_nonneg_right hsq (exp_pos (8 / 5 + -(d - 8 / 5) / 4)).le
  rw [← exp_add, show 2 * (5 * d / 8 - 1) + (8 / 5 + -(d - 8 / 5) / 4) = d by ring] at h₂
  have h₃ := ht (d - 8 / 5)
  rw [add_sub_cancel] at h₃
  linarith only [h₁.trans h₂, mul_le_mul_of_nonneg_left h₃ (sq_nonneg d),
    mul_le_mul_of_nonneg_right he (sq_nonneg d), mul_nonneg (sq_nonneg d) (exp_pos d).le,
    sq_nonneg d]

/-- If `1 ≤ q * (1 + x₀ + x₀ ^ 2 / 2)`, the quadratic lower bound for `exp x₀` bounds `exp (-x)`
by `q` for every `x ≥ x₀ ≥ 0`. -/
theorem exp_neg_le_of_one_le_mul_quadratic {x x₀ q : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x)
    (h : 1 ≤ q * (1 + x₀ + x₀ ^ 2 / 2)) : exp (-x) ≤ q := by
  have hq : 0 < q := pos_of_mul_pos_left (zero_lt_one.trans_le h) (by positivity)
  have h₁ := quadratic_le_exp_of_nonneg hx₀
  have h₂ : exp (-x) * exp x₀ ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]
    linarith
  nlinarith [exp_pos (-x), exp_pos x₀]

/-- **A quadratic is dominated on half-lines by an exponential of any rate `0 < δ`**: for `s ≤ t`,
`|t| + t ^ 2 + 1` is at most `C * exp (δ * t)` with `C = (1 + δ⁻¹ + 2 δ⁻²) * exp (2 δ |s|)`. -/
theorem abs_add_sq_add_one_le_mul_exp {δ s t : ℝ} (hδ : 0 < δ) (hst : s ≤ t) :
    |t| + t ^ 2 + 1 ≤ (1 + δ⁻¹ + 2 * δ⁻¹ ^ 2) * exp (2 * δ * |s|) * exp (δ * t) := by
  have hu : 0 ≤ δ * |t| := by positivity
  have hq := quadratic_le_exp_of_nonneg hu
  have h₀ : 1 ≤ exp (δ * |t|) := one_le_exp hu
  have h₁ : |t| ≤ δ⁻¹ * exp (δ * |t|) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hδ]
    nlinarith
  have h₂ : t ^ 2 ≤ 2 * δ⁻¹ ^ 2 * exp (δ * |t|) := by
    rw [← sq_abs, inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  have h₃ : |t| ≤ t + 2 * |s| := by
    rcases abs_cases t with h | h <;> linarith [neg_abs_le s, abs_nonneg s]
  calc |t| + t ^ 2 + 1 ≤ (1 + δ⁻¹ + 2 * δ⁻¹ ^ 2) * exp (δ * |t|) := by linarith
    _ ≤ (1 + δ⁻¹ + 2 * δ⁻¹ ^ 2) * exp (2 * δ * |s| + δ * t) := by
        gcongr
        nlinarith
    _ = _ := by rw [exp_add, ← mul_assoc]

end Real

namespace TauCeti

open Real

/-- Pointwise `ENNReal.ofReal` series bound for `exp (t * x) - t * x - 1` when `0 ≤ t`. -/
theorem ofReal_exp_mul_sub_sub_one_le_add_tsum {x t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (exp (t * x) - t * x - 1) ≤
      ENNReal.ofReal (t ^ 2 / 2) * ENNReal.ofReal (x ^ 2) +
        ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
          ENNReal.ofReal (max x 0 ^ (k + 3)) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hmax : max (t * x) 0 = t * max x 0 := by
    simpa [zero_mul] using (mul_max_of_nonneg x 0 htpos.le).symm
  have hs' : Summable (fun k : ℕ ↦ (t ^ (k + 3) / ((k + 3)! : ℝ)) * max x 0 ^ (k + 3)) := by
    refine (hasSum_pow_add_three_div_factorial (max (t * x) 0)).summable.congr fun k ↦ ?_
    rw [hmax, mul_pow]
    ring
  have h1 : exp (t * x) - t * x - 1 ≤
      (t ^ 2 / 2) * x ^ 2 + ∑' k : ℕ, (t ^ (k + 3) / ((k + 3)! : ℝ)) * max x 0 ^ (k + 3) := by
    refine (exp_sub_sub_one_le_sq_div_two_add_tsum (t * x)).trans_eq ?_
    congr 1
    · ring
    · refine tsum_congr fun k ↦ ?_
      rw [hmax, mul_pow]
      ring
  have htsum :
      ENNReal.ofReal (∑' k : ℕ, (t ^ (k + 3) / ((k + 3)! : ℝ)) * max x 0 ^ (k + 3)) =
        ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
          ENNReal.ofReal (max x 0 ^ (k + 3)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs']
    exact tsum_congr fun k ↦ ENNReal.ofReal_mul (by positivity)
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (tsum_nonneg fun k ↦ by positivity),
    ENNReal.ofReal_mul (by positivity), htsum]

end TauCeti
