/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Spline.BSpline.Smoothness
import TauCeti.Analysis.Spline.BSpline.DividedDifference

/-!
# Smoothness of B-splines at multiple knots, for the polynomial pieces

Let `t` be a nondecreasing knot sequence. On each nonempty knot interval `[t l, t (l + 1))` the
B-spline `N_{i,k} = bSpline t k i` is the polynomial `bSplinePoly t k i l`. If the knots
`t (l + 1), …, t (l + m)` all equal `ξ` and the knot intervals `[t l, t (l + 1))` and
`[t (l + m), t (l + m + 1))` on either side of `ξ` are nonempty, then the two polynomial pieces of
`N_{i,k}` at `ξ` agree there to order `k - m`: their difference is divisible by
`(X - ξ) ^ (k + 1 - m)` (`TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub_of_eq_on_block`).

The proof bounds the number of knots of the B-spline equal to `ξ` by the length of the block
and applies `TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub`. We also derive the derivative formula
for the polynomial pieces (`TauCeti.derivative_bSplinePoly_succ`), including empty intervals.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorems 4.14 and 4.16.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, (2.9).
-/

public section

noncomputable section

open Polynomial Set Filter Topology

namespace TauCeti

/-- **The derivative of the polynomial pieces of a B-spline.** For a nondecreasing knot sequence,
the polynomial pieces on every knot interval `[t l, t (l + 1))` satisfy
`P'_{i,k+1} = (k + 1) (P_{i,k} / (t_{i+k+1} − tᵢ) − P_{i+1,k} / (t_{i+k+2} − t_{i+1}))`, with the
convention `x / 0 = 0` at repeated knots. On an empty knot interval both sides vanish. -/
theorem derivative_bSplinePoly_succ {t : ℕ → ℝ} (ht : Monotone t) (k i l : ℕ) :
    derivative (bSplinePoly t (k + 1) i l) =
      C ((k + 1) / (t (i + k + 1) - t i)) * bSplinePoly t k i l -
        C ((k + 1) / (t (i + k + 2) - t (i + 1))) * bSplinePoly t k (i + 1) l := by
  rcases (ht (Nat.le_succ l)).lt_or_eq with hl | hl
  · refine eq_of_infinite_eval_eq _ _ ((Ioo_infinite hl).mono fun x hx => ?_)
    have hd := (hasDerivAt_bSpline ht k i fun j _ => ht.ne_of_lt_of_lt_nat l hx.1 hx.2 (i + j))
      |>.congr_of_eventuallyEq (bSpline_eventuallyEq_eval_bSplinePoly ht (k + 1) i l hx).symm
    rw [mem_ofPred_eq, (Polynomial.hasDerivAt _ x).unique hd,
      bSpline_eq_eval_bSplinePoly ht k i l (Ioo_subset_Ico_self hx),
      bSpline_eq_eval_bSplinePoly ht k (i + 1) l (Ioo_subset_Ico_self hx)]
    simp only [eval_sub, eval_mul, eval_C]
    ring
  · -- On an empty knot interval, differentiate the recurrence: the pieces of degree `0` are
    -- constants, and those of positive degree vanish.
    rw [bSplinePoly_succ]
    rcases k with _ | k
    · simp only [bSplinePoly_zero]
      split_ifs <;> first | omega | simp [div_eq_mul_inv]
    · simp only [bSplinePoly_succ_eq_zero_of_eq t k _ hl, mul_zero, add_zero, derivative_zero,
        sub_zero]

/-! ### The jump of a B-spline at a multiple knot -/

section Jump

variable {t : ℕ → ℝ} {l m : ℕ} {ξ : ℝ}

/-- The knots `t (l + 1), …, t (l + m)` of a block of knots equal to `ξ` are equal to `ξ`. -/
private theorem knot_eq_of_mem_block (hξ : ∀ r < m, t (l + 1 + r) = ξ) {r : ℕ} (h₁ : l + 1 ≤ r)
    (h₂ : r ≤ l + m) : t r = ξ := by
  have h := hξ (r - (l + 1)) (by omega)
  rwa [Nat.add_sub_cancel' h₁] at h

/-- **Smoothness of a B-spline at a multiple knot**, for the polynomial pieces. Let `t` be
nondecreasing, let the knots `t (l + 1), …, t (l + m)` all equal `ξ`, and let the knot intervals
`[t l, t (l + 1))` and `[t (l + m), t (l + m + 1))` be nonempty. Then the polynomial pieces of
`bSpline t k i` on these two intervals agree at `ξ` to order `k - m`: their difference is divisible
by `(X - ξ) ^ (k + 1 - m)`. For `m = 0` the two intervals coincide; for `m ≥ k + 1` the statement
is empty. -/
theorem X_sub_C_pow_dvd_bSplinePoly_sub_of_eq_on_block (ht : Monotone t) (hl : t l < t (l + 1))
    (hlm : t (l + m) < t (l + m + 1)) (hξ : ∀ r < m, t (l + 1 + r) = ξ) (k i : ℕ) :
    (X - C ξ) ^ (k + 1 - m) ∣ bSplinePoly t k i (l + m) - bSplinePoly t k i l := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hleft : t (l + 1) = ξ := hξ 0 hm
  have hright : t (l + m) = ξ := knot_eq_of_mem_block hξ (by omega) le_rfl
  have hd := X_sub_C_pow_dvd_bSplinePoly_sub ht k i hl hlm (hleft.trans hright.symm)
  rw [hright] at hd
  refine (pow_dvd_pow _ (Nat.sub_le_sub_left ?_ _)).trans hd
  have h₁ : t l < ξ := hleft ▸ hl
  have h₂ : ξ < t (l + m + 1) := hright ▸ hlm
  calc _ ≤ (Finset.Icc (l + 1) (l + m)).card :=
        Finset.card_le_card_of_injOn (i + ·) (fun j hj => ?_) (add_right_injective i).injOn
    _ = m := by rw [Nat.card_Icc]; omega
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
  have h₃ := ht.reflect_lt (hj.2 ▸ h₁)
  have h₄ := ht.reflect_lt (hj.2 ▸ h₂)
  simp only [Finset.coe_Icc, Set.mem_Icc]
  omega

end Jump

end TauCeti
