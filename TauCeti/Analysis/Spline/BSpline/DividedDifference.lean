/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.Analysis.Calculus.DividedDifference.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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

## Main definitions

* `TauCeti.truncatedPower x k`: the truncated power `y ↦ (y − x)₊ ^ k`.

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

/-! ### Truncated powers -/

/-- The truncated power `(y − x)₊ ^ k`: `(y − x) ^ k` for `y > x` and `0` for `y ≤ x`. In degree
`0` it is the indicator function of `y > x`. -/
def truncatedPower (x : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if x < y then (y - x) ^ k else 0

/-- The defining formula of `TauCeti.truncatedPower`. -/
theorem truncatedPower_def (x : ℝ) (k : ℕ) (y : ℝ) :
    truncatedPower x k y = if x < y then (y - x) ^ k else 0 :=
  (rfl)

/-- The truncated power of degree `k + 1` is the truncated power of degree `k` times `y − x`. -/
theorem truncatedPower_succ (x : ℝ) (k : ℕ) (y : ℝ) :
    truncatedPower x (k + 1) y = (y - x) * truncatedPower x k y := by
  simp only [truncatedPower_def]
  split_ifs <;> ring

/-- Away from `x`, the truncated power agrees near `τ` with `(· − x) ^ k` or with `0`. -/
theorem truncatedPower_eventuallyEq {x τ : ℝ} (hτ : τ ≠ x) (k : ℕ) :
    truncatedPower x k =ᶠ[𝓝 τ] if x < τ then fun y => (y - x) ^ k else 0 := by
  rcases hτ.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    simp [truncatedPower_def, not_lt.mpr (le_of_lt hy), not_lt.mpr h.le]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    simp [truncatedPower_def, Set.mem_Ioi.mp hy, h]

/-- The iterated derivatives of the truncated power away from `x`. -/
theorem iteratedDeriv_truncatedPower {x τ : ℝ} (hτ : τ ≠ x) (k n : ℕ) :
    iteratedDeriv n (truncatedPower x k) τ =
      if x < τ then (k.descFactorial n : ℝ) * (τ - x) ^ (k - n) else 0 := by
  rw [(truncatedPower_eventuallyEq hτ k).iteratedDeriv_eq]
  split_ifs with h
  · rw [iteratedDeriv_comp_sub_const n (fun y : ℝ => y ^ k) x]
    simp
  · simp

/-- The Leibniz rule for the truncated power: the iterated derivatives of
`(y − x)₊ ^ (k + 1) = (y − x) (y − x)₊ ^ k` away from `x`. -/
theorem iteratedDeriv_truncatedPower_succ {x τ : ℝ} (hτ : τ ≠ x) (k n : ℕ) :
    iteratedDeriv (n + 1) (truncatedPower x (k + 1)) τ =
      (τ - x) * iteratedDeriv (n + 1) (truncatedPower x k) τ +
        (n + 1) * iteratedDeriv n (truncatedPower x k) τ := by
  simp only [iteratedDeriv_truncatedPower hτ]
  split_ifs with h
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    rcases lt_or_ge n k with hn | hn
    · obtain ⟨m, rfl⟩ : ∃ m, k = n + m + 1 := ⟨k - n - 1, by omega⟩
      simp only [show n + m + 1 + 1 - (n + 1) = m + 1 by omega,
        show n + m + 1 - (n + 1) = m by omega, show n + m + 1 - n = m + 1 by omega]
      push_cast
      ring
    · rcases hn.lt_or_eq with hn | rfl
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hn]
      · simp
  · ring

/-- Differentiating the truncated power `(y − x)₊ ^ (k + 1)` in `x` lowers its degree:
away from `x`, `∂ₓ ∂ʸⁿ (y − x)₊ ^ (k + 1) = −(k + 1) ∂ʸⁿ (y − x)₊ ^ k`. -/
theorem hasDerivAt_iteratedDeriv_truncatedPower {x τ : ℝ} (hτ : τ ≠ x) (k n : ℕ) :
    HasDerivAt (fun x' => iteratedDeriv n (truncatedPower x' (k + 1)) τ)
      (-(k + 1) * iteratedDeriv n (truncatedPower x k) τ) x := by
  have hev : (fun x' => iteratedDeriv n (truncatedPower x' (k + 1)) τ) =ᶠ[𝓝 x]
      fun x' => if x < τ then ((k + 1).descFactorial n : ℝ) * (τ - x') ^ (k + 1 - n) else 0 := by
    rcases hτ.lt_or_gt with h | h
    · filter_upwards [Ioi_mem_nhds h] with x' hx'
      rw [iteratedDeriv_truncatedPower (Set.mem_Ioi.mp hx').ne]
      simp [not_lt.mpr (Set.mem_Ioi.mp hx').le, not_lt.mpr h.le]
    · filter_upwards [Iio_mem_nhds h] with x' hx'
      rw [iteratedDeriv_truncatedPower (Set.mem_Iio.mp hx').ne']
      simp [Set.mem_Iio.mp hx', h]
  rw [iteratedDeriv_truncatedPower hτ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  split_ifs with h
  · have hc : ((k + 1 - n : ℕ) : ℝ) * ((k + 1).descFactorial n : ℝ) =
        (k + 1) * k.descFactorial n := by
      exact_mod_cast (Nat.descFactorial_succ (k + 1) n).symm.trans (Nat.succ_descFactorial_succ k n)
    have hd := (((hasDerivAt_id x).const_sub τ).pow (k + 1 - n)).const_mul
      ((k + 1).descFactorial n : ℝ)
    convert hd using 1
    · ext y
      simp
    · rw [show k + 1 - n - 1 = k - n by omega]
      simp only [id]
      linear_combination ((τ - x) ^ (k - n)) * hc
  · simpa using hasDerivAt_const x (0 : ℝ)

/-! ### Divided differences of truncated powers -/

/-- The Leibniz rule for `(y − x)₊ ^ (k + 1) = (y − x) (y − x)₊ ^ k` on equal nodes avoiding
`x`. -/
theorem dividedDifference_truncatedPower_succ_of_forall_eq {n : ℕ} {τ : Fin (n + 2) → ℝ}
    (hc : ∀ j, τ j = τ 0) {x : ℝ} (hx : τ 0 ≠ x) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ 0 - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.tail τ) := by
  have hct : ∀ j, Fin.tail τ j = Fin.tail τ 0 := fun j ↦ (hc _).trans (hc _).symm
  have ht0 : Fin.tail τ 0 = τ 0 := hc _
  rw [dividedDifference_of_forall_eq _ hc, dividedDifference_of_forall_eq _ hc,
    dividedDifference_of_forall_eq _ hct, ht0, iteratedDeriv_truncatedPower_succ hx,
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
    · exact dividedDifference_truncatedPower_succ_of_forall_eq
        (fun j ↦ le_antisymm (h ▸ hτ (Fin.le_last j)) (hτ (Fin.zero_le j))) (hx 0) k
    rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h]
    have hne : τ (Fin.last 1) - τ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [dividedDifference_zero, truncatedPower_succ]
    field_simp
    simp [Fin.tail, Fin.init]
    ring
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 2))
    · exact dividedDifference_truncatedPower_succ_of_forall_eq
        (fun j ↦ le_antisymm (h ▸ hτ (Fin.le_last j)) (hτ (Fin.zero_le j))) (hx 0) k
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

/-- On `k + 2` equal nodes avoiding `x`, the divided difference of `(· − x)₊ ^ k` vanishes: near
the node the truncated power is a polynomial of degree `k`. -/
theorem dividedDifference_truncatedPower_of_forall_eq {k : ℕ} {τ : Fin (k + 2) → ℝ}
    (hc : ∀ j, τ j = τ 0) {x : ℝ} (hx : τ 0 ≠ x) :
    dividedDifference (truncatedPower x k) (k + 1) τ = 0 := by
  rw [dividedDifference_of_forall_eq _ hc, iteratedDeriv_truncatedPower hx,
    Nat.descFactorial_of_lt (Nat.lt_succ_self k)]
  simp

/-- Differentiating in `x` lowers the degree of the truncated power inside a divided difference:
on nondecreasing nodes avoiding `x`, the derivative in `x` of `[τ₀, …, τₙ] (· − x)₊ ^ (k + 1)` is
`−(k + 1) [τ₀, …, τₙ] (· − x)₊ ^ k`. -/
theorem hasDerivAt_dividedDifference_truncatedPower {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Monotone τ) {x : ℝ} (hx : ∀ j, τ j ≠ x) (k : ℕ) :
    HasDerivAt (fun x' => dividedDifference (truncatedPower x' (k + 1)) n τ)
      (-(k + 1) * dividedDifference (truncatedPower x k) n τ) x := by
  induction n with
  | zero => simpa using hasDerivAt_iteratedDeriv_truncatedPower (hx 0) k 0
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 1))
    · have hc (j : Fin (n + 2)) : τ j = τ 0 :=
        le_antisymm (h ▸ hτ (Fin.le_last j)) (hτ (Fin.zero_le j))
      simp_rw [dividedDifference_of_forall_eq _ hc]
      convert (hasDerivAt_iteratedDeriv_truncatedPower (hx 0) k (n + 1)).div_const
        ((n + 1).factorial : ℝ) using 1
      ring
    · have hτt : Monotone (Fin.tail τ) := fun a b hab ↦ hτ (Fin.succ_le_succ_iff.mpr hab)
      have hτi : Monotone (Fin.init τ) := fun a b hab ↦
        hτ (Fin.castSucc_le_castSucc_iff.mpr hab)
      simp_rw [dividedDifference_succ_of_ne _ h]
      convert ((ih hτt fun j ↦ hx _).sub (ih hτi fun j ↦ hx _)).div_const
        (τ (Fin.last (n + 1)) - τ 0) using 1
      ring

/-! ### B-splines -/

/-- The nodes `t i, …, t (i + n)` of a nondecreasing knot sequence are nondecreasing. -/
theorem monotone_knots {t : ℕ → ℝ} (ht : Monotone t) (i n : ℕ) :
    Monotone fun j : Fin (n + 1) => t (i + j) :=
  fun _ _ hab ↦ ht (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp hab) i)

/-- On knots `t l = ⋯ = t (l + k + 1)` avoiding `x`, the divided difference of `(· − x)₊ ^ k`
vanishes. -/
theorem dividedDifference_truncatedPower_knots_eq_zero {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ}
    {x : ℝ} (hl : ∀ j ≤ k + 1, t (l + j) ≠ x) (h : t (l + k + 1) = t l) :
    dividedDifference (truncatedPower x k) (k + 1) (fun j : Fin (k + 2) => t (l + j)) = 0 :=
  dividedDifference_truncatedPower_of_forall_eq (fun j ↦ le_antisymm
    ((ht (by omega : l + j ≤ l + k + 1)).trans_eq (h.trans (by simp))) (ht (by simp)))
    (by simpa using hl 0 (by omega))

/-- The recurrence behind `TauCeti.bSpline_eq_dividedDifference`: on the knots
`t i, …, t (i + k + 2)` avoiding `x`, with `t i ≠ t (i + k + 2)`,
`(t_{i+k+2} − tᵢ) [tᵢ, …, t_{i+k+2}] (· − x)₊ ^ (k + 1)` is
`(t_{i+k+2} − x) [t_{i+1}, …, t_{i+k+2}] (· − x)₊ ^ k`
`− (tᵢ − x) [tᵢ, …, t_{i+k+1}] (· − x)₊ ^ k`. -/
theorem sub_mul_dividedDifference_truncatedPower_succ {t : ℕ → ℝ} (ht : Monotone t) {k i : ℕ}
    {x : ℝ} (hx : ∀ j ≤ k + 2, t (i + j) ≠ x) (hT : t i ≠ t (i + k + 2)) :
    (t (i + k + 2) - t i) * dividedDifference (truncatedPower x (k + 1)) (k + 2)
        (fun j : Fin (k + 3) => t (i + j)) =
      (t (i + k + 2) - x) * dividedDifference (truncatedPower x k) (k + 1)
          (fun j : Fin (k + 2) => t (i + 1 + j)) -
        (t i - x) * dividedDifference (truncatedPower x k) (k + 1)
          (fun j : Fin (k + 2) => t (i + j)) := by
  set τ : Fin (k + 3) → ℝ := fun j => t (i + j)
  have hτ0 : τ 0 ≠ τ (Fin.last (k + 2)) := by
    simpa [τ, show i + (k + 2) = i + k + 2 by omega] using hT
  have htail : Fin.tail τ = fun j : Fin (k + 2) => t (i + 1 + j) :=
    funext fun j ↦ by simp [τ, Fin.tail, add_assoc, add_comm 1]
  have hinit : Fin.init τ = fun j : Fin (k + 2) => t (i + j) :=
    funext fun j ↦ by simp [τ, Fin.init]
  have hmid : Fin.init (fun j : Fin (k + 2) => t (i + 1 + j)) =
      Fin.tail (fun j : Fin (k + 2) => t (i + j)) :=
    funext fun j ↦ by simp [Fin.init, Fin.tail, add_assoc, add_comm 1]
  rw [dividedDifference_succ_of_ne _ hτ0, htail, hinit,
    dividedDifference_truncatedPower_succ' (monotone_knots ht (i + 1) (k + 1))
      (fun j ↦ by rw [add_assoc]; exact hx _ (by omega)) k,
    dividedDifference_truncatedPower_succ (monotone_knots ht i (k + 1))
      (fun j ↦ hx j (by omega)) k, hmid]
  have hne : τ (Fin.last (k + 2)) - τ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ0)
  simp only [τ, Fin.val_last, Fin.val_zero, add_zero] at hne ⊢
  rw [show i + 1 + (k + 1) = i + k + 2 by omega, show i + (k + 2) = i + k + 2 by omega] at *
  field_simp
  ring

/-- **The B-spline as a divided difference.** At a point `x` that is not one of the knots
`t i, …, t (i + k + 1)` of a nondecreasing knot sequence,
`N_{i,k}(x) = (t_{i+k+1} − tᵢ) [tᵢ, …, t_{i+k+1}] (· − x)₊ ^ k`. -/
theorem bSpline_eq_dividedDifference {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : ∀ j ≤ k + 1, t (i + j) ≠ x) :
    bSpline t k i x = (t (i + k + 1) - t i) *
      dividedDifference (fun y => if x < y then (y - x) ^ k else 0) (k + 1)
        (fun j : Fin (k + 2) => t (i + j)) := by
  change _ = _ * dividedDifference (truncatedPower x k) _ _
  induction k generalizing i with
  | zero =>
    have h0 := hx 0 (by omega)
    simp only [add_zero] at h0 ⊢
    rw [bSpline_zero]
    by_cases h : t i = t (i + 1)
    · simp [h]
    have hlt : t i < t (i + 1) := lt_of_le_of_ne (ht (Nat.le_succ i)) h
    rw [dividedDifference_succ_of_ne _ (by simpa using h)]
    simp only [dividedDifference_zero, Fin.tail, Fin.init, truncatedPower_def]
    simp only [Fin.isValue, Fin.val_zero, add_zero, Fin.val_last]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
    rcases lt_or_ge x (t i) with hxi | hxi
    · simp [hxi, hxi.trans hlt, not_le.mpr hxi]
    rcases lt_or_ge x (t (i + 1)) with hxj | hxj
    · simp [hxi, hxj, not_lt.mpr hxi]
    · simp [not_lt.mpr hxj, not_lt.mpr hxi]
  | succ k ih =>
    have hxi : ∀ j ≤ k + 1, t (i + j) ≠ x := fun j hj ↦ hx j (by omega)
    have hxi1 : ∀ j ≤ k + 1, t (i + 1 + j) ≠ x := fun j hj ↦ by
      rw [add_assoc]
      exact hx (1 + j) (by omega)
    have hcancel (c a M : ℝ) (h : a = 0 → M = 0) : c / a * (a * M) = c * M := by
      by_cases ha : a = 0
      · simp [ha, h ha]
      · field_simp
    have h1 (h : t (i + k + 2) - t (i + 1) = 0) : t (i + 1 + k + 1) = t (i + 1) := by
      rw [show i + 1 + k + 1 = i + k + 2 by omega]
      exact sub_eq_zero.mp h
    rw [bSpline_succ, ih i hxi, ih (i + 1) hxi1,
      show i + 1 + k + 1 = i + k + 2 by omega, show i + (k + 1) + 1 = i + k + 2 by omega,
      hcancel _ _ _ fun h ↦ dividedDifference_truncatedPower_knots_eq_zero ht hxi
        (sub_eq_zero.mp h),
      hcancel _ _ _ fun h ↦ dividedDifference_truncatedPower_knots_eq_zero ht hxi1 (h1 h)]
    by_cases hT : t i = t (i + k + 2)
    · have h2 : t (i + k + 1) = t i :=
        le_antisymm ((ht (by omega)).trans hT.ge) (ht (by omega))
      have h3 : t (i + 1 + k + 1) = t (i + 1) :=
        le_antisymm ((ht (by omega)).trans (hT.ge.trans (ht (by omega)))) (ht (by omega))
      rw [dividedDifference_truncatedPower_knots_eq_zero ht hxi h2,
        dividedDifference_truncatedPower_knots_eq_zero ht hxi1 h3, hT]
      simp
    rw [sub_mul_dividedDifference_truncatedPower_succ ht hx hT]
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
  have hτ : Monotone τ := monotone_knots ht i (k + 2)
  -- near `x`, the B-spline is the divided difference of the truncated power
  have hev : bSpline t (k + 1) i =ᶠ[𝓝 x] fun x' =>
      (t (i + k + 2) - t i) * dividedDifference (truncatedPower x' (k + 1)) (k + 2) τ := by
    have hfin : ∀ᶠ x' in 𝓝 x, ∀ j ∈ Finset.range (k + 3), t (i + j) ≠ x' :=
      (Finset.eventually_all _).2 fun j hj ↦ (eventually_ne_nhds (hx j (by
        simp only [Finset.mem_range] at hj; omega)).symm).mono fun _ h ↦ Ne.symm h
    filter_upwards [hfin] with x' hx'
    rw [bSpline_eq_dividedDifference ht (k + 1) i fun j hj ↦ hx' j (by simp; omega),
      show i + (k + 1) + 1 = i + k + 2 by omega]
    rfl
  refine (((hasDerivAt_dividedDifference_truncatedPower hτ (fun j ↦ hx j (by omega)) k).const_mul
    (t (i + k + 2) - t i)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hxi : ∀ j ≤ k + 1, t (i + j) ≠ x := fun j hj ↦ hx j (by omega)
  have hxi1 : ∀ j ≤ k + 1, t (i + 1 + j) ≠ x := fun j hj ↦ by
    rw [add_assoc]
    exact hx (1 + j) (by omega)
  by_cases hT : t i = t (i + k + 2)
  · have h1 : x ∉ Set.Ico (t i) (t (i + k + 1)) := fun h ↦
      (h.1.trans_lt h.2).not_ge ((ht (by omega)).trans hT.ge)
    have h2 : x ∉ Set.Ico (t (i + 1)) (t (i + 1 + k + 1)) := fun h ↦ (h.1.trans_lt h.2).not_ge
      ((ht (by omega)).trans (hT.ge.trans (ht (by omega))))
    rw [bSpline_eq_zero_of_notMem ht k i h1, bSpline_eq_zero_of_notMem ht k (i + 1) h2, hT]
    simp
  -- `N_{i,k} / (t_{i+k+1} − tᵢ)` is the divided difference, also on a block of equal knots
  have hdiv (l : ℕ) (hl : ∀ j ≤ k + 1, t (l + j) ≠ x) : bSpline t k l x / (t (l + k + 1) - t l) =
      dividedDifference (truncatedPower x k) (k + 1) (fun j : Fin (k + 2) => t (l + j)) := by
    rw [bSpline_eq_dividedDifference ht k l hl]
    by_cases ha : t (l + k + 1) - t l = 0
    · rw [ha, zero_mul, zero_div,
        dividedDifference_truncatedPower_knots_eq_zero ht hl (sub_eq_zero.mp ha)]
    · exact mul_div_cancel_left₀ _ ha
  have htail : Fin.tail τ = fun j : Fin (k + 2) => t (i + 1 + j) :=
    funext fun j ↦ by simp [τ, Fin.tail, add_assoc, add_comm 1]
  have hinit : Fin.init τ = fun j : Fin (k + 2) => t (i + j) :=
    funext fun j ↦ by simp [τ, Fin.init]
  have hlast : τ (Fin.last (k + 2)) = t (i + 1 + k + 1) := by
    simp only [τ, Fin.val_last]
    congr 1
    omega
  have hkey := dividedDifference_tail_sub_init (truncatedPower x k) hτ
  rw [htail, hinit, hlast] at hkey
  rw [hdiv i hxi, show i + k + 2 = i + 1 + k + 1 by omega, hdiv (i + 1) hxi1]
  simp only [τ, Fin.val_zero, add_zero] at hkey
  linear_combination (k + 1 : ℝ) * hkey

end TauCeti
