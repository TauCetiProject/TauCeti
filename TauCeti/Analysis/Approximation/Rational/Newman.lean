/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Approximation.Rational.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Newman's rational approximation of `|x|`

The error of best approximation of `|x|` on `[-1, 1]` by polynomials of degree at most `n` is of
exact order `1 / n`. Newman showed that rational functions do much better: with
`ξ = exp (-1 / √n)` and `p(x) = ∏_{k < n} (x + ξ ^ k)`, the function

`N_n(x) = x * (p(x) - p(-x)) / (p(x) + p(-x))`

is a rational function of type `(n + 1, n)` that satisfies `| |x| - N_n(x) | ≤ 3 * exp (-√n)` for
`|x| ≤ 1`. Its denominator is positive on the whole real line.

## Main definitions

* `TauCeti.newmanPoly`: Newman's polynomial `p`.
* `TauCeti.newmanFun`: Newman's rational function `N_n`.

## Main statements

* `TauCeti.exists_mem_rationalSet_eq_mul_sub_div_add`: for every polynomial `p` of degree at most
  `n`, the quotient `x * (p(x) - p(-x)) / (p(x) + p(-x))` is a rational function of type
  `(n + 1, n)` on each interval on which its denominator has no zero.
* `TauCeti.exists_mem_rationalSet_eq_newmanFun`: `N_n` is a rational function of type `(n + 1, n)`
  without poles on any interval.
* `TauCeti.abs_abs_sub_newmanFun_le`: `| |x| - N_n(x) | ≤ 3 * exp (-√n)` on `[-1, 1]`.
* `TauCeti.infDist_abs_rationalSet_succ_le`, `TauCeti.infDist_abs_rationalSet_self_le`: the errors
  of best approximation of `|x|` on `[-1, 1]` by rational functions of types `(n + 1, n)` and
  `(n, n)` are at most `3 * exp (-√n)` and `3 * exp (-√(n - 1))`.

## Implementation notes

For `x ≥ 0` the error is `2 * x * p(-x) / (p(x) + p(-x))`. If `x ≤ ξ ^ n = exp (-√n)`, then every
factor of `p(-x)` is nonnegative and the error is at most `x`. If `ξ ^ (j + 1) < x ≤ ξ ^ j` with
`j < n`, then `(1 - t) / (1 + t) ≤ exp (-2 * t)` bounds each factor of `p(-x) / p(x)`, and the
exponents add up to at least `2 * (ξ + ⋯ + ξ ^ n) ≥ √n`.

## References

* D. J. Newman, *Rational approximation to `|x|`*, Michigan Math. J. 11 (1964), 11–14.
* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §5E, p. 153.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 25,
  (25.3).
-/

public section

noncomputable section

open Finset Polynomial Real

namespace TauCeti

/-! ### The quotient `x * (p(x) - p(-x)) / (p(x) + p(-x))` -/

/-- For a real polynomial `p` of degree at most `n`, the quotient
`x * (p(x) - p(-x)) / (p(x) + p(-x))` is a rational function of type `(n + 1, n)` on `[a, b]` if its
denominator has no zero there. -/
theorem exists_mem_rationalSet_eq_mul_sub_div_add {a b : ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) (h₀ : ∀ x ∈ Set.Icc a b, p.eval x + p.eval (-x) ≠ 0) :
    ∃ g ∈ rationalSet a b (n + 1) n, ∀ x : Set.Icc a b,
      g x = x * (p.eval (x : ℝ) - p.eval (-x : ℝ)) / (p.eval (x : ℝ) + p.eval (-x : ℝ)) := by
  have hcomp : (p.comp (-X)).natDegree ≤ n :=
    natDegree_comp_le.trans (by simpa using hp)
  let g : C(Set.Icc a b, ℝ) :=
    { toFun x := x * (p.eval (x : ℝ) - p.eval (-x : ℝ)) / (p.eval (x : ℝ) + p.eval (-x : ℝ))
      continuous_toFun := Continuous.div (by fun_prop) (by fun_prop) fun x ↦ h₀ x x.property }
  refine ⟨g, mem_rationalSet_iff_exists_polynomial.2
    ⟨X * (p - p.comp (-X)), p + p.comp (-X), ?_, natDegree_add_le_of_degree_le hp hcomp,
      fun x hx ↦ by simpa using h₀ x hx, fun x ↦ by simp [g]⟩, fun x ↦ rfl⟩
  calc (X * (p - p.comp (-X))).natDegree
      ≤ (X : ℝ[X]).natDegree + (p - p.comp (-X)).natDegree := natDegree_mul_le
    _ ≤ 1 + n :=
        add_le_add natDegree_X_le (((natDegree_sub_le_of_le hp hcomp).trans_eq (max_self n)))
    _ = n + 1 := add_comm _ _

/-! ### Newman's polynomial -/

/-- Newman's polynomial `∏_{k < n} (X + ξ ^ k)` with `ξ = exp (-1 / √n)`. -/
def newmanPoly (n : ℕ) : ℝ[X] :=
  ∏ k ∈ range n, (X + C (exp (-(k / √n))))

theorem newmanPoly_def (n : ℕ) : newmanPoly n = ∏ k ∈ range n, (X + C (exp (-(k / √n)))) :=
  (rfl)

@[simp]
theorem newmanPoly_zero : newmanPoly 0 = 1 := by
  simp [newmanPoly_def]

theorem eval_newmanPoly (n : ℕ) (x : ℝ) :
    (newmanPoly n).eval x = ∏ k ∈ range n, (x + exp (-(k / √n))) := by
  simp [newmanPoly_def, eval_prod]

theorem monic_newmanPoly (n : ℕ) : (newmanPoly n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

@[simp]
theorem natDegree_newmanPoly (n : ℕ) : (newmanPoly n).natDegree = n := by
  rw [newmanPoly_def, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp

/-- `|∏ (c k - x)| < ∏ (c k + x)` for a nonempty product with `c k > 0` and `x > 0`. -/
private theorem abs_prod_sub_lt_prod_add {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {x : ℝ} (hx : 0 < x)
    (n : ℕ) : |∏ k ∈ range (n + 1), (-x + c k)| < ∏ k ∈ range (n + 1), (x + c k) := by
  have hle (k : ℕ) : |-x + c k| ≤ x + c k := abs_le.2 ⟨by linarith [hc k], by linarith⟩
  have hlt : |-x + c n| < x + c n := abs_lt.2 ⟨by linarith [hc n], by linarith⟩
  rw [prod_range_succ, prod_range_succ, abs_mul, abs_prod]
  exact mul_lt_mul' (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hle k) hlt (abs_nonneg _)
    (prod_pos fun k _ ↦ by linarith [hc k])

/-- Newman's polynomial is positive on `[0, ∞)`. -/
theorem eval_newmanPoly_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < (newmanPoly n).eval x := by
  rw [eval_newmanPoly]
  exact prod_pos fun k _ ↦ by positivity

/-- The denominator `p(x) + p(-x)` of Newman's function is positive for every real `x`. -/
theorem eval_newmanPoly_add_eval_neg_pos (n : ℕ) (x : ℝ) :
    0 < (newmanPoly n).eval x + (newmanPoly n).eval (-x) := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [add_comm] using this (-x) (by linarith)
  rcases hx.eq_or_lt with rfl | hx
  · simpa using eval_newmanPoly_pos n le_rfl
  rcases n with - | n
  · simp
  have h := (abs_lt.1 (abs_prod_sub_lt_prod_add
    (c := fun k ↦ exp (-(k / √(n + 1 : ℕ)))) (fun _ ↦ exp_pos _) hx n)).1
  rw [eval_newmanPoly, eval_newmanPoly]
  linarith

/-! ### Newman's function -/

/-- Newman's rational function `x * (p(x) - p(-x)) / (p(x) + p(-x))` with `p = newmanPoly n`. -/
def newmanFun (n : ℕ) (x : ℝ) : ℝ :=
  x * ((newmanPoly n).eval x - (newmanPoly n).eval (-x)) /
    ((newmanPoly n).eval x + (newmanPoly n).eval (-x))

theorem newmanFun_def (n : ℕ) (x : ℝ) :
    newmanFun n x = x * ((newmanPoly n).eval x - (newmanPoly n).eval (-x)) /
      ((newmanPoly n).eval x + (newmanPoly n).eval (-x)) :=
  (rfl)

@[simp]
theorem newmanFun_apply_zero (n : ℕ) : newmanFun n 0 = 0 := by
  simp [newmanFun_def]

/-- Newman's function is even. -/
@[simp]
theorem newmanFun_neg (n : ℕ) (x : ℝ) : newmanFun n (-x) = newmanFun n x := by
  rw [newmanFun_def, newmanFun_def, neg_neg, add_comm (eval (-x) _)]
  ring

/-- **Newman's function is a rational function of type `(n + 1, n)`** without poles on any
interval. -/
theorem exists_mem_rationalSet_eq_newmanFun (a b : ℝ) (n : ℕ) :
    ∃ g ∈ rationalSet a b (n + 1) n, ∀ x : Set.Icc a b, g x = newmanFun n x :=
  exists_mem_rationalSet_eq_mul_sub_div_add (natDegree_newmanPoly n).le
    fun x _ ↦ (eval_newmanPoly_add_eval_neg_pos n x).ne'

/-- The difference `x - N_n(x)`, which for `x ≥ 0` is the error of Newman's function as an
approximation of `|x|`. -/
theorem sub_newmanFun (n : ℕ) (x : ℝ) :
    x - newmanFun n x = 2 * x * (newmanPoly n).eval (-x) /
      ((newmanPoly n).eval x + (newmanPoly n).eval (-x)) := by
  have h := (eval_newmanPoly_add_eval_neg_pos n x).ne'
  rw [newmanFun_def]
  field_simp
  ring

/-! ### The upper bound -/

/-- For `0 ≤ t ≤ u / v ≤ 1`, the quotient `(v - u) / (v + u)` is at most `exp (-2 * t)`. -/
private theorem sub_le_exp_neg_mul_add {t u v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (htu : t * v ≤ u)
    (huv : u ≤ v) : v - u ≤ exp (-(2 * t)) * (v + u) := by
  have hu : 0 ≤ u := (by positivity : 0 ≤ t * v).trans htu
  rcases huv.eq_or_lt with rfl | huv
  · rw [sub_self]; positivity
  have hvu : 0 < v - u := sub_pos.2 huv
  have hlog := le_log_one_add_of_nonneg (x := 2 * u / (v - u)) (by positivity)
  have h1 : 2 * (2 * u / (v - u)) / (2 * u / (v - u) + 2) = 2 * (u / v) := by
    field_simp
    ring
  have h2 : 1 + 2 * u / (v - u) = (v + u) / (v - u) := by
    field_simp
    ring
  rw [h1, h2, le_log_iff_exp_le (by positivity), le_div_iff₀ hvu] at hlog
  have h3 : exp (2 * t) * (v - u) ≤ v + u :=
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [(le_div_iff₀ hv).2 htu]))
      hvu.le).trans hlog
  rwa [exp_neg, ← div_eq_inv_mul, le_div_iff₀' (exp_pos _)]

/-- Factorwise bounds `|f k| ≤ exp (-2 * t k) * g k` multiply. -/
private theorem prod_abs_le_exp_neg_mul_prod {s : Finset ℕ} {t f g : ℕ → ℝ}
    (h : ∀ k ∈ s, |f k| ≤ exp (-(2 * t k)) * g k) :
    ∏ k ∈ s, |f k| ≤ exp (-(2 * ∑ k ∈ s, t k)) * ∏ k ∈ s, g k := by
  rw [mul_sum, ← sum_neg_distrib, exp_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) h

/-- The sums `S_k = ξ + ⋯ + ξ ^ k` satisfy `S_(j + m) ≤ S_j + S_m`. -/
private theorem sum_pow_succ_add_le {ξ : ℝ} (h₀ : 0 ≤ ξ) (h₁ : ξ ≤ 1) (j m : ℕ) :
    ∑ k ∈ range (j + m), ξ ^ (k + 1) ≤
      ∑ k ∈ range j, ξ ^ (j - k) + ∑ i ∈ range m, ξ ^ (i + 1) := by
  rw [sum_range_add, ← sum_range_reflect]
  refine add_le_add (sum_congr rfl fun k hk ↦ ?_).le
    (sum_le_sum fun i _ ↦ pow_le_pow_of_le_one h₀ h₁ (by omega))
  rw [mem_range] at hk
  congr 1
  omega

/-- For `p(x) = ∏_{k < n} (x + ξ ^ k)` and `ξ ^ n < x ≤ 1`, the quotient `|p(-x) / p(x)|` is at most
`exp (-2 * (ξ + ⋯ + ξ ^ n))`. -/
private theorem abs_prod_neg_add_pow_le {ξ x : ℝ} {n : ℕ} (h₀ : 0 < ξ) (h₁ : ξ < 1)
    (hx : ξ ^ n < x) (hx₁ : x ≤ 1) :
    |∏ k ∈ range n, (-x + ξ ^ k)| ≤
      exp (-(2 * ∑ k ∈ range n, ξ ^ (k + 1))) * ∏ k ∈ range n, (x + ξ ^ k) := by
  have hx₀ : 0 < x := (pow_pos h₀ n).trans hx
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one hx₀ hx₁ h₀ h₁
  have hjn : j < n := by
    by_contra! h
    exact (hx.trans_le hj').not_ge (pow_le_pow_of_le_one h₀.le h₁.le h)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n from hjn)
  -- The knots `ξ ^ k` with `k ≤ j` lie above `x`, those with `k > j` below `x`.
  have hhigh : ∀ k ∈ range (j + 1),
      |-x + ξ ^ k| ≤ exp (-(2 * ξ ^ (j + 1 - k))) * (x + ξ ^ k) := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hxk : x ≤ ξ ^ k := hj'.trans (pow_le_pow_of_le_one h₀.le h₁.le hkj)
    rw [abs_of_nonneg (by linarith), add_comm x, neg_add_eq_sub]
    refine sub_le_exp_neg_mul_add (by positivity) (by positivity) ?_ hxk
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact hj.le
  have hlow : ∀ i ∈ range m,
      |-x + ξ ^ (j + 1 + i)| ≤ exp (-(2 * ξ ^ (i + 1))) * (x + ξ ^ (j + 1 + i)) := by
    intro i _
    have hix : ξ ^ (j + 1 + i) ≤ x :=
      (pow_le_pow_of_le_one h₀.le h₁.le (Nat.le_add_right _ _)).trans hj.le
    rw [abs_of_nonpos (by linarith), neg_add, neg_neg, ← sub_eq_add_neg]
    refine sub_le_exp_neg_mul_add (by positivity) hx₀ ?_ hix
    calc ξ ^ (i + 1) * x ≤ ξ ^ (i + 1) * ξ ^ j := by gcongr
      _ = ξ ^ (j + 1 + i) := by ring
  rw [abs_prod, prod_range_add, prod_range_add (fun k ↦ x + ξ ^ k)]
  calc _ ≤ (exp (-(2 * ∑ k ∈ range (j + 1), ξ ^ (j + 1 - k))) * ∏ k ∈ range (j + 1), (x + ξ ^ k)) *
          (exp (-(2 * ∑ i ∈ range m, ξ ^ (i + 1))) * ∏ i ∈ range m, (x + ξ ^ (j + 1 + i))) :=
        mul_le_mul (prod_abs_le_exp_neg_mul_prod hhigh) (prod_abs_le_exp_neg_mul_prod hlow)
          (prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = exp (-(2 * (∑ k ∈ range (j + 1), ξ ^ (j + 1 - k) + ∑ i ∈ range m, ξ ^ (i + 1)))) *
          ((∏ k ∈ range (j + 1), (x + ξ ^ k)) * ∏ i ∈ range m, (x + ξ ^ (j + 1 + i))) := by
        rw [mul_add, neg_add, exp_add]
        ring
    _ ≤ _ := by
        gcongr
        exact sum_pow_succ_add_le h₀.le h₁.le _ _

/-- `exp (-s) ≤ 27 / 100` for `s ≥ 7 / 5`. -/
private theorem exp_neg_le_of_seven_fifths_le {s : ℝ} (hs : 7 / 5 ≤ s) : exp (-s) ≤ 27 / 100 := by
  have h1 : 100 / 27 ≤ exp (7 / 5) := by
    have h2 : exp (7 / 5) = exp 1 * exp (2 / 5) := by rw [← exp_add]; norm_num
    rw [h2]
    nlinarith [exp_one_gt_d9, add_one_le_exp (2 / 5 : ℝ)]
  calc exp (-s) ≤ exp (-(7 / 5)) := by gcongr
    _ = (exp (7 / 5))⁻¹ := exp_neg _
    _ ≤ (100 / 27)⁻¹ := by gcongr
    _ = 27 / 100 := by norm_num

/-- For `n ≥ 2` and `ξ = exp (-1 / √n)`, twice the sum `ξ + ⋯ + ξ ^ n` is at least `√n`. -/
private theorem sqrt_le_two_mul_sum_exp_pow {n : ℕ} (hn : 2 ≤ n) :
    √n ≤ 2 * ∑ k ∈ range n, exp (-(1 / √n)) ^ (k + 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 7 / 5 ≤ √n := le_sqrt_of_sq_le (by linarith)
  have hs₀ : 0 < √n := by linarith
  set u : ℝ := 1 / √n with hu
  have hu₀ : 0 < u := by positivity
  have hsu : √n * u = 1 := by rw [hu]; field_simp
  have hu₂ : u ^ 2 ≤ 1 / 2 := by
    rw [hu, div_pow, sq_sqrt (by positivity), one_pow]
    gcongr
  have hu₁ : u ≤ 71 / 100 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  set G := ∑ k ∈ range n, exp (-u) ^ (k + 1) with hG
  have hG₀ : 0 ≤ G := by positivity
  -- The geometric sum, multiplied by `exp u - 1`.
  have hgeom : G * (exp u - 1) = 1 - exp (-√n) := by
    have h1 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
    have h2 : exp (-u) ^ n = exp (-√n) := by
      rw [← exp_natCast_mul]
      congr 1
      calc (n : ℝ) * -u = -(√n * √n * u) := by rw [mul_self_sqrt (by positivity)]; ring
        _ = -√n := by rw [mul_assoc, hsu, mul_one]
    rw [← h2, ← mul_neg_geom_sum, hG]
    simp_rw [pow_succ]
    rw [← sum_mul]
    linear_combination (∑ k ∈ range n, exp (-u) ^ k) * h1
  have hexp : exp u - 1 ≤ 73 / 50 * u := by
    have h := exp_bound' hu₀.le (by linarith) (n := 4) (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
    norm_num at h
    nlinarith [mul_nonneg hu₀.le (sub_nonneg.2 hu₂), mul_nonneg hu₀.le (sub_nonneg.2 hu₁),
      mul_nonneg (pow_nonneg hu₀.le 2) (sub_nonneg.2 hu₂)]
  have hGu : 1 / 2 ≤ G * u := by
    have := mul_le_mul_of_nonneg_left hexp hG₀
    linarith [exp_neg_le_of_seven_fifths_le hs]
  calc √n ≤ √n * (2 * (G * u)) := le_mul_of_one_le_right hs₀.le (by linarith)
    _ = 2 * G * (√n * u) := by ring
    _ = 2 * G := by rw [hsu, mul_one]

/-- Newman's polynomial in terms of the powers of `ξ = exp (-1 / √n)`. -/
private theorem eval_newmanPoly_eq_prod_pow (n : ℕ) (x : ℝ) :
    (newmanPoly n).eval x = ∏ k ∈ range n, (x + exp (-(1 / √n)) ^ k) := by
  rw [eval_newmanPoly]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [← exp_natCast_mul]
  congr 2
  ring

/-- Below all the knots, the error of Newman's function at `x` lies in `[0, x]`. -/
private theorem abs_sub_newmanFun_le_self {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hk : ∀ k ∈ range n, x ≤ exp (-(1 / √n)) ^ k) : |x - newmanFun n x| ≤ x := by
  have hD := eval_newmanPoly_add_eval_neg_pos n x
  have hQ : 0 ≤ (newmanPoly n).eval (-x) := by
    rw [eval_newmanPoly_eq_prod_pow]
    exact prod_nonneg fun k h ↦ by linarith [hk k h]
  have hQP : (newmanPoly n).eval (-x) ≤ (newmanPoly n).eval x := by
    rw [eval_newmanPoly_eq_prod_pow, eval_newmanPoly_eq_prod_pow]
    exact prod_le_prod₀ (fun k h ↦ by linarith [hk k h]) fun k _ ↦ by linarith
  rw [sub_newmanFun, abs_of_nonneg (by positivity), div_le_iff₀ hD]
  nlinarith

/-- **Newman's theorem**: `N_n` approximates `|x|` on `[-1, 1]` within `3 * exp (-√n)`. -/
theorem abs_abs_sub_newmanFun_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(|x|) - newmanFun n x| ≤ 3 * exp (-√n) := by
  wlog hx₀ : 0 ≤ x generalizing x
  · simpa using this (x := -x) (by simpa using hx) (by linarith)
  rw [abs_of_nonneg hx₀] at hx ⊢
  set ξ := exp (-(1 / √n)) with hξ
  rcases lt_or_ge n 2 with hn | hn
  · -- For `n ≤ 1` the only knot is `1`, and the error is at most `x ≤ 1 ≤ 3 * exp (-1)`.
    have hk : ∀ k ∈ range n, x ≤ ξ ^ k := by
      intro k hk
      obtain rfl : k = 0 := by have := mem_range.1 hk; omega
      simpa using hx
    have hsqrt : √n ≤ 1 := sqrt_le_one.2 (by exact_mod_cast Nat.lt_succ_iff.1 hn)
    have h3 : 1 ≤ 3 * exp (-√n) := by
      rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)]
      exact (exp_le_exp.2 hsqrt).trans exp_one_lt_three.le
    exact ((abs_sub_newmanFun_le_self hx₀ hk).trans hx).trans h3
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < √n := sqrt_pos.2 (by linarith)
  have hξ₀ : 0 < ξ := exp_pos _
  have hξ₁ : ξ < 1 := exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  have hξn : ξ ^ n = exp (-√n) := by
    rw [hξ, ← exp_natCast_mul, mul_neg, mul_one_div, div_sqrt]
  rcases le_or_gt x (ξ ^ n) with hxn | hxn
  · refine (abs_sub_newmanFun_le_self hx₀ fun k hk ↦
      hxn.trans (pow_le_pow_of_le_one hξ₀.le hξ₁.le (mem_range.1 hk).le)).trans ?_
    linarith [exp_pos (-√n)]
  have hD := eval_newmanPoly_add_eval_neg_pos n x
  have hP := eval_newmanPoly_pos n hx₀
  have hE : exp (-√n) ≤ 27 / 100 :=
    exp_neg_le_of_seven_fifths_le (le_sqrt_of_sq_le (by linarith))
  have hQ : |(newmanPoly n).eval (-x)| ≤ exp (-√n) * (newmanPoly n).eval x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (exp_le_exp.2 (neg_le_neg (sqrt_le_two_mul_sum_exp_pow hn))) hP.le)
    simpa only [eval_newmanPoly_eq_prod_pow] using abs_prod_neg_add_pow_le hξ₀ hξ₁ hxn hx
  rw [sub_newmanFun, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * x)]
  have hEP : 0 < exp (-√n) * (newmanPoly n).eval x := by positivity
  have hEQ : exp (-√n) * |(newmanPoly n).eval (-x)| ≤
      27 / 100 * (exp (-√n) * (newmanPoly n).eval x) :=
    mul_le_mul hE hQ (abs_nonneg _) (by norm_num)
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le ((newmanPoly n).eval (-x))) (exp_pos (-√n)).le
  nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg ((newmanPoly n).eval (-x)))]

/-! ### The rate of best rational approximation -/

/-- **Newman's upper rate**, type `(n + 1, n)`: the error of best uniform approximation of `|x|` on
`[-1, 1]` by rational functions of type `(n + 1, n)` is at most `3 * exp (-√n)`. -/
theorem infDist_abs_rationalSet_succ_le (n : ℕ) :
    Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Set.Icc (-1) 1))
      (rationalSet (-1) 1 (n + 1) n) ≤ 3 * exp (-√n) := by
  obtain ⟨g, hg, hgn⟩ := exists_mem_rationalSet_eq_newmanFun (-1) 1 n
  refine (Metric.infDist_le_dist_of_mem hg).trans
    ((ContinuousMap.dist_le (by positivity)).2 fun x ↦ ?_)
  rw [dist_eq, hgn]
  exact abs_abs_sub_newmanFun_le n (abs_le.2 x.property)

/-- **Newman's upper rate**, type `(n, n)`: the error of best uniform approximation of `|x|` on
`[-1, 1]` by rational functions of type `(n, n)` is at most `3 * exp (-√(n - 1))`. For `n = 0` the
square root is `0` by convention. -/
theorem infDist_abs_rationalSet_self_le (n : ℕ) :
    Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Set.Icc (-1) 1))
      (rationalSet (-1) 1 n n) ≤ 3 * exp (-√(n - 1)) := by
  rcases n with - | n
  · refine (Metric.infDist_le_dist_of_mem zero_mem_rationalSet).trans
      ((ContinuousMap.dist_le (by positivity)).2 fun x ↦ ?_)
    have hx : |(x : ℝ)| ≤ 1 := abs_le.2 x.property
    have h0 : √((0 : ℕ) - 1 : ℝ) = 0 := sqrt_eq_zero_of_nonpos (by norm_num)
    rw [h0]
    simpa using hx.trans (by norm_num)
  · rw [Nat.cast_succ, add_sub_cancel_right]
    exact (Metric.infDist_le_infDist_of_subset (rationalSet_mono le_rfl n.le_succ)
      rationalSet_nonempty).trans (infDist_abs_rationalSet_succ_le n)

end TauCeti
