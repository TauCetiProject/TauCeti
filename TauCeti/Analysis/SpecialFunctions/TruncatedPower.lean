/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Truncated powers

The truncated power agrees locally with a polynomial away from its breakpoint.
This gives the iterated derivatives in the argument, which all vanish at the breakpoint, and the
derivative in the breakpoint
(`TauCeti.iteratedDeriv_truncatedPower` and `TauCeti.hasDerivAt_iteratedDeriv_truncatedPower`).
The degree-zero convention makes the function vanish at the breakpoint.

In positive degree the truncated power is `max (y − x) 0 ^ k`, jointly continuous in the
breakpoint and the argument (`TauCeti.continuousAt_truncatedPower`). Hence its iterated derivative
of order `n < k` at `τ` is continuous in the breakpoint also at `x = τ`
(`TauCeti.continuousAt_iteratedDeriv_truncatedPower`). For degree `k + 1` and `n < k`, the
derivative in the breakpoint exists at `x = τ` as well
(`TauCeti.hasDerivAt_iteratedDeriv_truncatedPower`).

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Definition 4.12.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, (2.1).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

/-- The truncated power `(y − x)₊ ^ k`: `(y − x) ^ k` for `y > x` and `0` for `y ≤ x`. In degree
`0` it is the indicator function of `y > x`. -/
def truncatedPower (x : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if x < y then (y - x) ^ k else 0

/-- The defining formula of `TauCeti.truncatedPower`. -/
theorem truncatedPower_def (x : ℝ) (k : ℕ) (y : ℝ) :
    truncatedPower x k y = if x < y then (y - x) ^ k else 0 :=
  (rfl)

/-- The function `y ↦ if x < y then (y − x) ^ k else 0` is `TauCeti.truncatedPower x k`. -/
theorem fun_ite_eq_truncatedPower (x : ℝ) (k : ℕ) :
    (fun y => if x < y then (y - x) ^ k else 0) = truncatedPower x k :=
  funext fun y ↦ (truncatedPower_def x k y).symm

@[simp] theorem truncatedPower_of_lt {x y : ℝ} (h : x < y) (k : ℕ) :
    truncatedPower x k y = (y - x) ^ k := by
  rw [truncatedPower_def, ite_eq_left h]

@[simp] theorem truncatedPower_of_le {x y : ℝ} (h : y ≤ x) (k : ℕ) :
    truncatedPower x k y = 0 := by
  rw [truncatedPower_def, ite_eq_right h.not_gt]

/-- The degree-zero truncated power is the indicator of the open ray above `x`. -/
theorem truncatedPower_zero (x y : ℝ) :
    truncatedPower x 0 y = if x < y then 1 else 0 := by
  rcases lt_or_ge x y with h | h
  · simp [h]
  · simp [h, h.not_gt]

/-- The truncated power of degree `k + 1` is the truncated power of degree `k` times `y − x`. -/
theorem truncatedPower_succ (x : ℝ) (k : ℕ) (y : ℝ) :
    truncatedPower x (k + 1) y = (y - x) * truncatedPower x k y := by
  rcases lt_or_ge x y with h | h <;> simp [h, pow_succ']

/-- Away from `x`, the truncated power agrees near `τ` with `(· − x) ^ k` or with `0`. -/
theorem truncatedPower_eventuallyEq {x τ : ℝ} (hτ : τ ≠ x) (k : ℕ) :
    truncatedPower x k =ᶠ[𝓝 τ] if x < τ then fun y => (y - x) ^ k else 0 := by
  rcases hτ.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    simp [(Set.mem_Iio.mp hy).le, h.not_gt]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    simp [Set.mem_Ioi.mp hy, h]

/-- All iterated derivatives of the truncated power vanish on `y ≤ x`, also at the breakpoint `x`,
where the derivative is `0` whether or not the function is differentiable. -/
private theorem iteratedDeriv_truncatedPower_of_le {x : ℝ} (k n : ℕ) :
    ∀ τ ≤ x, iteratedDeriv n (truncatedPower x k) τ = 0 := by
  induction n with
  | zero => exact fun τ hτ ↦ by simp [hτ]
  | succ n ih =>
    intro τ hτ
    rw [iteratedDeriv_succ]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv n (truncatedPower x k)) τ
    · -- The derivative is the left derivative, and the function is `0` on the left.
      exact (uniqueDiffWithinAt_Iic τ).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const τ _ (0 : ℝ)).congr (fun y hy ↦ ih y (hy.trans hτ)) (ih τ hτ))
    · exact deriv_zero_of_not_differentiableAt hd

/-- The iterated derivatives of the truncated power, also at the breakpoint `x`, where they are
`0`. -/
theorem iteratedDeriv_truncatedPower (x τ : ℝ) (k n : ℕ) :
    iteratedDeriv n (truncatedPower x k) τ =
      if x < τ then (k.descFactorial n : ℝ) * (τ - x) ^ (k - n) else 0 := by
  split_ifs with h
  · rw [(truncatedPower_eventuallyEq h.ne' k).iteratedDeriv_eq, ite_eq_left h,
      iteratedDeriv_comp_sub_const n (fun y : ℝ => y ^ k) x]
    simp
  · exact iteratedDeriv_truncatedPower_of_le k n τ (not_lt.mp h)

/-- The Leibniz rule for the truncated power: the iterated derivatives of
`(y − x)₊ ^ (k + 1) = (y − x) (y − x)₊ ^ k`. -/
theorem iteratedDeriv_truncatedPower_succ (x τ : ℝ) (k n : ℕ) :
    iteratedDeriv (n + 1) (truncatedPower x (k + 1)) τ =
      (τ - x) * iteratedDeriv (n + 1) (truncatedPower x k) τ +
        (n + 1) * iteratedDeriv n (truncatedPower x k) τ := by
  simp only [iteratedDeriv_truncatedPower]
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

/-- In positive degree the truncated power is `max (y − x) 0 ^ k`. -/
theorem truncatedPower_eq_max_pow {k : ℕ} (hk : k ≠ 0) (x y : ℝ) :
    truncatedPower x k y = max (y - x) 0 ^ k := by
  rcases lt_or_ge x y with h | h
  · rw [truncatedPower_of_lt h, max_eq_left (sub_nonneg.2 h.le)]
  · rw [truncatedPower_of_le h, max_eq_right (sub_nonpos.2 h), zero_pow hk]

/-- The truncated power `(y − x)₊ ^ k` is jointly continuous in the breakpoint `x` and the
argument `y`, except in degree `0` on the diagonal `x = y`, where it jumps. -/
theorem continuousAt_truncatedPower {x y : ℝ} {k : ℕ} (h : x ≠ y ∨ k ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => truncatedPower p.1 k p.2) (x, y) := by
  rcases h with h | hk
  · rcases h.lt_or_gt with h | h
    · refine ContinuousAt.congr (f := fun p : ℝ × ℝ => (p.2 - p.1) ^ k) (by fun_prop) ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds h] with p hp
      exact (truncatedPower_of_lt hp k).symm
    · refine ContinuousAt.congr (f := fun _ : ℝ × ℝ => (0 : ℝ)) continuousAt_const ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds h] with p hp
      exact (truncatedPower_of_le hp.le k).symm
  · simp_rw [truncatedPower_eq_max_pow hk]
    fun_prop

/-- The iterated derivative of order `n` of the truncated power `(y − x)₊ ^ k` at `τ` is
continuous in the breakpoint `x`, away from `τ`, and also at `x = τ` when `n < k`. -/
theorem continuousAt_iteratedDeriv_truncatedPower {x τ : ℝ} {k n : ℕ} (h : τ ≠ x ∨ n < k) :
    ContinuousAt (fun x' => iteratedDeriv n (truncatedPower x' k) τ) x := by
  have hfun : (fun x' => iteratedDeriv n (truncatedPower x' k) τ) =
      fun x' => (k.descFactorial n : ℝ) * truncatedPower x' (k - n) τ := by
    funext x'
    rw [iteratedDeriv_truncatedPower, truncatedPower_def, mul_ite, mul_zero]
  have hc : ContinuousAt (fun x' => truncatedPower x' (k - n) τ) x :=
    (continuousAt_truncatedPower (h.imp Ne.symm (by omega))).comp (f := fun x' => (x', τ))
      (by fun_prop)
  rw [hfun]
  exact continuousAt_const.mul hc

/-- Differentiating the truncated power `(y − x)₊ ^ (k + 1)` in `x` lowers its degree, away
from `τ`. -/
private theorem hasDerivAt_iteratedDeriv_truncatedPower_of_ne {x τ : ℝ} (hτ : τ ≠ x) (k n : ℕ) :
    HasDerivAt (fun x' => iteratedDeriv n (truncatedPower x' (k + 1)) τ)
      (-(k + 1) * iteratedDeriv n (truncatedPower x k) τ) x := by
  have hev : (fun x' => iteratedDeriv n (truncatedPower x' (k + 1)) τ) =ᶠ[𝓝 x]
      fun x' => if x < τ then ((k + 1).descFactorial n : ℝ) * (τ - x') ^ (k + 1 - n) else 0 := by
    rcases hτ.lt_or_gt with h | h
    · filter_upwards [Ioi_mem_nhds h] with x' hx'
      rw [iteratedDeriv_truncatedPower]
      simp [not_lt.mpr (Set.mem_Ioi.mp hx').le, not_lt.mpr h.le]
    · filter_upwards [Iio_mem_nhds h] with x' hx'
      rw [iteratedDeriv_truncatedPower]
      simp [Set.mem_Iio.mp hx', h]
  rw [iteratedDeriv_truncatedPower]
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

/-- Differentiating the truncated power `(y − x)₊ ^ (k + 1)` in `x` lowers its degree:
`∂ₓ ∂ʸⁿ (y − x)₊ ^ (k + 1) = −(k + 1) ∂ʸⁿ (y − x)₊ ^ k` at `y = τ`, away from `x = τ`, and also
at `x = τ` when `n < k`. -/
theorem hasDerivAt_iteratedDeriv_truncatedPower {x τ : ℝ} {k n : ℕ} (h : τ ≠ x ∨ n < k) :
    HasDerivAt (fun x' => iteratedDeriv n (truncatedPower x' (k + 1)) τ)
      (-(k + 1) * iteratedDeriv n (truncatedPower x k) τ) x := by
  rcases eq_or_ne τ x with rfl | hτ
  · -- At the breakpoint, both sides are continuous and the formula holds at every other point.
    have hn : n < k := h.resolve_left (not_not.2 rfl)
    exact hasDerivAt_of_hasDerivAt_of_ne
      (fun y hy => hasDerivAt_iteratedDeriv_truncatedPower_of_ne hy.symm k n)
      (continuousAt_iteratedDeriv_truncatedPower (Or.inr (by omega)))
      (continuousAt_const.mul (continuousAt_iteratedDeriv_truncatedPower (Or.inr hn)))
  · exact hasDerivAt_iteratedDeriv_truncatedPower_of_ne hτ k n

end TauCeti
