/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.Analysis.Calculus.DividedDifference.Basic
public import TauCeti.Analysis.SpecialFunctions.TruncatedPower
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.Finite

/-!
# B-splines as divided differences of truncated powers

For `x : ℝ` and `k : ℕ`, the truncated power `TauCeti.truncatedPower x k y` is `(y - x) ^ k` for
`y > x` and `0` for `y ≤ x`; in degree `0` it is the indicator function of `y > x`. At a point `x`
that is not one of the knots `t i, …, t (i + k + 1)` of a nondecreasing knot sequence, the
B-spline of degree `k` is the scaled divided difference of the truncated power in the knot
variable,
`N_{i,k}(x) = (t_{i+k+1} − tᵢ) [tᵢ, …, t_{i+k+1}] (· − x)₊ ^ k`
(`TauCeti.bSpline_eq_dividedDifference`), and away from the knots the B-splines satisfy the
derivative formula
`N'_{i,k+1} = (k + 1) (N_{i,k} / (t_{i+k+1} − tᵢ) − N_{i+1,k} / (t_{i+k+2} − t_{i+1}))`
(`TauCeti.hasDerivAt_bSpline`).

The first formula follows from the Cox–de Boor recurrence by induction on `k`, through the
Leibniz rule for the product of the truncated power with the linear factor `y − x`
(`TauCeti.dividedDifference_truncatedPower_succ`): it holds for nondecreasing nodes, repeated or
not, avoiding `x`, because near such nodes the truncated power is a polynomial. The second follows
from the first, since differentiating the truncated power in `x` lowers its degree
(`TauCeti.hasDerivAt_dividedDifference_truncatedPower`).

## Main results

* `TauCeti.bSpline_eq_dividedDifference`: the B-spline as a divided difference.
* `TauCeti.hasDerivAt_bSpline`: the derivative formula.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Definition 4.12, Theorems 4.15 and 4.16.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  (2.1), (2.7) and (2.9).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

/-! ### Divided differences of truncated powers -/

/-- The Leibniz rule for `(y − x)₊ ^ (k + 1) = (y − x) (y − x)₊ ^ k` on equal nodes avoiding
`x`. -/
private theorem dividedDifference_truncatedPower_succ_of_forall_eq {n : ℕ} {τ : Fin (n + 2) → ℝ}
    (hc : ∀ j, τ j = τ 0) {x : ℝ} (hx : τ 0 ≠ x) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ 0 - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.tail τ) := by
  have hct : Fin.tail τ (Fin.last n) = Fin.tail τ 0 := (hc _).trans (hc _).symm
  have ht0 : Fin.tail τ 0 = τ 0 := hc _
  rw [dividedDifference_of_last_eq _ (hc _), dividedDifference_of_last_eq _ (hc _),
    dividedDifference_of_last_eq _ hct, ht0, iteratedDeriv_truncatedPower_succ hx,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- **The Leibniz rule for truncated powers.** On nondecreasing nodes `τ₀ ≤ ⋯ ≤ τ_{n+1}`
avoiding `x`, repeated or not,
`[τ₀, …, τ_{n+1}] (· − x)₊ ^ (k + 1) = (τ₀ − x) [τ₀, …, τ_{n+1}] (· − x)₊ ^ k
  + [τ₁, …, τ_{n+1}] (· − x)₊ ^ k`. -/
theorem dividedDifference_truncatedPower_succ {n : ℕ} {τ : Fin (n + 2) → ℝ} (hτ : Monotone τ)
    {x : ℝ} (hx : ∀ j, τ j ≠ x) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ 0 - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.tail τ) := by
  induction n with
  | zero =>
    by_cases h : τ 0 = τ (Fin.last 1)
    · exact dividedDifference_truncatedPower_succ_of_forall_eq (τ := τ)
        (fun j ↦ hτ.eq_of_ge_of_le h (Fin.zero_le j) (Fin.le_last j)) (hx 0) k
    rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h]
    have hne : τ (Fin.last 1) - τ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [dividedDifference_zero, truncatedPower_succ]
    field_simp
    simp [Fin.tail, Fin.init]
    ring
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 2))
    · exact dividedDifference_truncatedPower_succ_of_forall_eq (τ := τ)
        (fun j ↦ hτ.eq_of_ge_of_le h (Fin.zero_le j) (Fin.le_last j)) (hx 0) k
    have hτt : Monotone (Fin.tail τ) := fun a b hab ↦ hτ (Fin.succ_le_succ_iff.mpr hab)
    have hτi : Monotone (Fin.init τ) := fun a b hab ↦ hτ (Fin.castSucc_le_castSucc_iff.mpr hab)
    have key := dividedDifference_tail_sub_init (truncatedPower x k) hτt
    rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h,
      ih hτt fun j ↦ hx _, ih hτi fun j ↦ hx _, Fin.tail_init_eq_init_tail]
    have hne : τ (Fin.last (n + 2)) - τ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [Fin.tail, Fin.init] at key ⊢
    field_simp
    simp only [Fin.castSucc_zero, Fin.succ_last] at key ⊢
    linear_combination key

/-- The Leibniz rule for truncated powers, with the last node: on nondecreasing nodes avoiding
`x`, `[τ₀, …, τ_{n+1}] (· − x)₊ ^ (k + 1) = (τ_{n+1} − x) [τ₀, …, τ_{n+1}] (· − x)₊ ^ k
  + [τ₀, …, τₙ] (· − x)₊ ^ k`. -/
theorem dividedDifference_truncatedPower_succ' {n : ℕ} {τ : Fin (n + 2) → ℝ} (hτ : Monotone τ)
    {x : ℝ} (hx : ∀ j, τ j ≠ x) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ (Fin.last (n + 1)) - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.init τ) := by
  rw [dividedDifference_truncatedPower_succ hτ hx k]
  linear_combination dividedDifference_tail_sub_init (truncatedPower x k) hτ

/-- When the endpoints coincide away from `x`, the order-`k + 1` divided difference vanishes
because the truncated power is locally a polynomial of degree at most `k` there. -/
theorem dividedDifference_truncatedPower_eq_zero_of_last_eq {k : ℕ} {τ : Fin (k + 2) → ℝ}
    (hc : τ (Fin.last (k + 1)) = τ 0) {x : ℝ} (hx : τ 0 ≠ x) :
    dividedDifference (truncatedPower x k) (k + 1) τ = 0 := by
  rw [dividedDifference_of_last_eq _ hc, iteratedDeriv_truncatedPower hx,
    Nat.descFactorial_of_lt (Nat.lt_succ_self k)]
  simp

/-- Differentiating in `x` lowers the degree of the truncated power inside a divided difference:
on nodes avoiding `x`, the derivative in `x` of `[τ₀, …, τₙ] (· − x)₊ ^ (k + 1)` is
`−(k + 1) [τ₀, …, τₙ] (· − x)₊ ^ k`. -/
theorem hasDerivAt_dividedDifference_truncatedPower {n : ℕ} {τ : Fin (n + 1) → ℝ}
    {x : ℝ} (hx : ∀ j, τ j ≠ x) (k : ℕ) :
    HasDerivAt (fun x' => dividedDifference (truncatedPower x' (k + 1)) n τ)
      (-(k + 1) * dividedDifference (truncatedPower x k) n τ) x := by
  induction n with
  | zero => simpa using hasDerivAt_iteratedDeriv_truncatedPower (hx 0) k 0
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 1))
    · simp_rw [dividedDifference_succ_of_eq _ h]
      convert (hasDerivAt_iteratedDeriv_truncatedPower (hx 0) k (n + 1)).div_const
        ((n + 1).factorial : ℝ) using 1
      ring
    · simp_rw [dividedDifference_succ_of_ne _ h]
      convert ((ih (τ := Fin.tail τ) fun j ↦ hx _).sub
        (ih (τ := Fin.init τ) fun j ↦ hx _)).div_const
        (τ (Fin.last (n + 1)) - τ 0) using 1
      ring

/-! ### B-splines -/

-- Write the multiplied-out recurrence directly on consecutive blocks of knots.
private theorem dividedDifference_tail_sub_init_knots (f : ℝ → ℝ) {t : ℕ → ℝ}
    (ht : Monotone t) (i k : ℕ) :
    dividedDifference f (k + 1) (fun j : Fin (k + 2) => t (i + 1 + j)) -
      dividedDifference f (k + 1) (fun j : Fin (k + 2) => t (i + j)) =
        (t (i + k + 2) - t i) *
          dividedDifference f (k + 2) (fun j : Fin (k + 3) => t (i + j)) := by
  have hm : Monotone (fun j : Fin (k + 3) => t (i + j)) :=
    ht.comp (Fin.val_strictMono.monotone.const_add i)
  have htail : Fin.tail (fun j : Fin (k + 3) => t (i + j)) =
      fun j : Fin (k + 2) => t (i + 1 + j) :=
    funext fun j ↦ by simp [Fin.tail, add_assoc, add_comm 1]
  have hinit : Fin.init (fun j : Fin (k + 3) => t (i + j)) =
      fun j : Fin (k + 2) => t (i + j) :=
    funext fun j ↦ by simp [Fin.init]
  simpa [htail, hinit, add_assoc] using dividedDifference_tail_sub_init f hm

private theorem shifted_knots_ne {t : ℕ → ℝ} {i n : ℕ} {x : ℝ}
    (hx : ∀ j ≤ n + 1, t (i + j) ≠ x) : ∀ j ≤ n, t (i + 1 + j) ≠ x := by
  intro j hj
  rw [add_assoc]
  exact hx _ (by omega)

-- Cancel the span using the formula at degree k, including when both endpoints agree.
private theorem bSpline_div_eq_dividedDifference {t : ℕ → ℝ} {k i : ℕ} {x : ℝ}
    (hx : t i ≠ x)
    (heq : bSpline t k i x = (t (i + k + 1) - t i) *
      dividedDifference (truncatedPower x k) (k + 1) (fun j : Fin (k + 2) => t (i + j))) :
    bSpline t k i x / (t (i + k + 1) - t i) =
      dividedDifference (truncatedPower x k) (k + 1) (fun j : Fin (k + 2) => t (i + j)) := by
  rw [heq]
  by_cases ha : t (i + k + 1) - t i = 0
  · rw [ha, zero_mul, zero_div]
    exact (dividedDifference_truncatedPower_eq_zero_of_last_eq
      (by simpa [← add_assoc] using sub_eq_zero.mp ha) (by simpa using hx)).symm
  · exact mul_div_cancel_left₀ _ ha

/-- The recurrence behind `TauCeti.bSpline_eq_dividedDifference`: on the knots
`t i, …, t (i + k + 2)` avoiding `x`,
`(t_{i+k+2} − tᵢ) [tᵢ, …, t_{i+k+2}] (· − x)₊ ^ (k + 1)` is
`(t_{i+k+2} − x) [t_{i+1}, …, t_{i+k+2}] (· − x)₊ ^ k`
`− (tᵢ − x) [tᵢ, …, t_{i+k+1}] (· − x)₊ ^ k`. -/
private theorem sub_mul_dividedDifference_truncatedPower_succ
    {t : ℕ → ℝ} (ht : Monotone t) {k i : ℕ}
    {x : ℝ} (hx : ∀ j ≤ k + 2, t (i + j) ≠ x) :
    (t (i + k + 2) - t i) * dividedDifference (truncatedPower x (k + 1)) (k + 2)
        (fun j : Fin (k + 3) => t (i + j)) =
      (t (i + k + 2) - x) * dividedDifference (truncatedPower x k) (k + 1)
          (fun j : Fin (k + 2) => t (i + 1 + j)) -
        (t i - x) * dividedDifference (truncatedPower x k) (k + 1)
          (fun j : Fin (k + 2) => t (i + j)) := by
  have hm (l : ℕ) : Monotone (fun j : Fin (k + 2) => t (l + j)) :=
    ht.comp (Fin.val_strictMono.monotone.const_add l)
  have hmid : Fin.init (fun j : Fin (k + 2) => t (i + 1 + j)) =
      Fin.tail (fun j : Fin (k + 2) => t (i + j)) := by
    funext j
    simp [Fin.init, Fin.tail, add_assoc, add_comm 1]
  rw [← dividedDifference_tail_sub_init_knots _ ht,
    dividedDifference_truncatedPower_succ' (hm (i + 1))
      (fun j ↦ shifted_knots_ne hx j (by omega)) k,
    dividedDifference_truncatedPower_succ (hm i) (fun j ↦ hx j (by omega)) k, hmid]
  simp only [Fin.val_last, Fin.val_zero, add_zero, ← add_assoc, add_right_comm i 1 k]
  ring

private theorem truncatedPower_fun (x : ℝ) (k : ℕ) :
    (fun y => if x < y then (y - x) ^ k else 0) = truncatedPower x k :=
  funext fun y ↦ (truncatedPower_def x k y).symm

/-- **The B-spline as a divided difference.** At a point `x` that is not one of the knots
`t i, …, t (i + k + 1)` of a nondecreasing knot sequence,
`N_{i,k}(x) = (t_{i+k+1} − tᵢ) [tᵢ, …, t_{i+k+1}] (· − x)₊ ^ k`. -/
theorem bSpline_eq_dividedDifference {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : ∀ j ≤ k + 1, t (i + j) ≠ x) :
    bSpline t k i x = (t (i + k + 1) - t i) *
      dividedDifference (fun y => if x < y then (y - x) ^ k else 0) (k + 1)
        (fun j : Fin (k + 2) => t (i + j)) := by
  rw [truncatedPower_fun]
  induction k generalizing i with
  | zero =>
    simp only [add_zero]
    rw [bSpline_zero]
    by_cases h : t i = t (i + 1)
    · simp [h]
    have hlt : t i < t (i + 1) := lt_of_le_of_ne (ht (Nat.le_succ i)) h
    rw [dividedDifference_succ_of_ne _ (by simpa using h)]
    simp only [dividedDifference_zero, Fin.tail, Fin.init, truncatedPower_zero]
    simp only [Fin.isValue, Fin.val_zero, add_zero, Fin.val_last]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
    rcases lt_or_ge x (t i) with hxi | hxi
    · simp [hxi, hxi.trans hlt, not_le.mpr hxi]
    rcases lt_or_ge x (t (i + 1)) with hxj | hxj
    · simp [hxi, hxj, not_lt.mpr hxi]
    · simp [not_lt.mpr hxj, not_lt.mpr hxi]
  | succ k ih =>
    have hxi : ∀ j ≤ k + 1, t (i + j) ≠ x := fun j hj ↦ hx j (by omega)
    have hxi1 := shifted_knots_ne hx
    have hshift : i + k + 2 = i + 1 + k + 1 := by omega
    rw [bSpline_succ, hshift]
    simp only [div_mul_eq_mul_div, mul_div_assoc]
    rw [bSpline_div_eq_dividedDifference (by simpa using hxi 0 (by omega)) (ih i hxi),
      bSpline_div_eq_dividedDifference (by simpa using hxi1 0 (by omega)) (ih (i + 1) hxi1),
      ← hshift,
      show i + (k + 1) + 1 = i + k + 2 by omega,
      sub_mul_dividedDifference_truncatedPower_succ ht hx]
    ring

/-- **The derivative of a B-spline.** At a point `x` that is not one of the knots
`t i, …, t (i + k + 2)` of a nondecreasing knot sequence,
`N'_{i,k+1}(x) = (k + 1) (N_{i,k}(x) / (t_{i+k+1} − tᵢ) − N_{i+1,k}(x) / (t_{i+k+2} − t_{i+1}))`,
with the convention `x / 0 = 0` at repeated knots. -/
theorem hasDerivAt_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : ∀ j ≤ k + 2, t (i + j) ≠ x) :
    HasDerivAt (bSpline t (k + 1) i)
      ((k + 1) * (bSpline t k i x / (t (i + k + 1) - t i) -
        bSpline t k (i + 1) x / (t (i + k + 2) - t (i + 1)))) x := by
  set τ : Fin (k + 3) → ℝ := fun j => t (i + j)
  -- near `x`, the B-spline is the divided difference of the truncated power
  have hev : bSpline t (k + 1) i =ᶠ[𝓝 x] fun x' =>
      (t (i + k + 2) - t i) * dividedDifference (truncatedPower x' (k + 1)) (k + 2) τ := by
    have hfin : ∀ᶠ x' in 𝓝 x, ∀ j ∈ Finset.range (k + 3), t (i + j) ≠ x' :=
      (Finset.eventually_all _).2 fun j hj ↦ (eventually_ne_nhds (hx j (by
        simp only [Finset.mem_range] at hj; omega)).symm).mono fun _ h ↦ Ne.symm h
    filter_upwards [hfin] with x' hx'
    rw [bSpline_eq_dividedDifference ht (k + 1) i fun j hj ↦ hx' j (by simp; omega),
      truncatedPower_fun, show i + (k + 1) + 1 = i + k + 2 by omega]
  refine (((hasDerivAt_dividedDifference_truncatedPower (τ := τ)
    (fun j ↦ hx j (by omega)) k).const_mul
    (t (i + k + 2) - t i)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hxi : ∀ j ≤ k + 1, t (i + j) ≠ x := fun j hj ↦ hx j (by omega)
  have hxi1 := shifted_knots_ne hx
  have hkey := dividedDifference_tail_sub_init_knots (truncatedPower x k) ht i k
  have hshift : i + k + 2 = i + 1 + k + 1 := by omega
  rw [hshift] at hkey ⊢
  rw [bSpline_div_eq_dividedDifference (by simpa using hxi 0 (by omega))
      (by rw [bSpline_eq_dividedDifference ht k i hxi, truncatedPower_fun]),
    bSpline_div_eq_dividedDifference (by simpa using hxi1 0 (by omega))
      (by rw [bSpline_eq_dividedDifference ht k (i + 1) hxi1, truncatedPower_fun])]
  linear_combination (k + 1 : ℝ) * hkey

end TauCeti
