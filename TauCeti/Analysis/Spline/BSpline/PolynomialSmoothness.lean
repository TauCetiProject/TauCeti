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
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Analysis.Spline.BSpline.DividedDifference

/-!
# Smoothness of B-splines at multiple knots, for the polynomial pieces

Let `t` be a nondecreasing knot sequence. On each nonempty knot interval `[t l, t (l + 1))` the
B-spline `N_{i,k} = bSpline t k i` is the polynomial `bSplinePoly t k i l`. If the knots
`t (l + 1), …, t (l + m)` all equal `ξ` and the knot intervals `[t l, t (l + 1))` and
`[t (l + m), t (l + m + 1))` on either side of `ξ` are nonempty, then the two polynomial pieces of
`N_{i,k}` at `ξ` agree there to order `k - m`: their difference is divisible by
`(X - ξ) ^ (k + 1 - m)` (`TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub`), and even by
`(X - ξ) ^ (k + 1 - μ)` if only `μ` of the knots of `N_{i,k}` equal `ξ`
(`TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub_of_localMult`). For `m ≤ k` this says that
`N_{i,k}` is of class `C^(k - m)` at a knot of multiplicity `m`; for `m = k + 1` the B-spline may
jump at `ξ`.

The proof is by induction on the degree. The polynomial pieces satisfy the derivative formula of
the B-splines (`TauCeti.derivative_bSplinePoly_succ`), so the derivative of the jump of
`N_{i,k+1}` at `ξ` is a combination of the jumps of `N_{i,k}` and `N_{i+1,k}`. Continuity of
`N_{i,k+1}` at `ξ`, when `ξ` occurs at most `k + 1` times among its knots, follows from the
Cox–de Boor recurrence; the one case where both `N_{i,k}` and `N_{i+1,k}` jump at `ξ` is that of
the knots `t i < ξ = ⋯ = ξ < t (i + k + 2)`, where the two jumps cancel.

## Main results

* `TauCeti.derivative_bSplinePoly_succ`: the derivative formula for the polynomial pieces.
* `TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub_of_localMult`: at a point that occurs `μ` times among
  the knots of a B-spline of degree `k`, its two adjacent polynomial pieces agree to order `k - μ`.
* `TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub`: at a knot of multiplicity `m`, the two adjacent
  polynomial pieces of a B-spline of degree `k` agree to order `k - m`.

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

/-- The pieces of degree `0` on the two sides of a block `t (l + 1) = ⋯ = t (l + m)` agree for a
B-spline whose two knots `t j`, `t (j + 1)` lie outside the block. Here
`min (j + 1) (l + m) + 1 - max j (l + 1)` is the number of knots of `N_{j,0}` in the block. -/
private theorem bSplinePoly_zero_add_eq (j : ℕ)
    (hμ : min (j + 0 + 1) (l + m) + 1 - max j (l + 1) ≤ 0) :
    bSplinePoly t 0 j (l + m) = bSplinePoly t 0 j l := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.add_zero]
  · simp only [bSplinePoly_zero, show j ≠ l + m by omega, show j ≠ l by omega, ↓reduceIte]

/-- **Continuity at a knot of multiplicity at most `k`.** The two pieces of `N_{j,k}` on the
sides of a block `ξ = t (l + 1) = ⋯ = t (l + m)` agree at `ξ` when at most `k` of the knots
`t j, …, t (j + k + 1)` of `N_{j,k}` lie in the block. -/
private theorem eval_bSplinePoly_sub_eq_zero (hl : t l < t (l + 1))
    (hlm : t (l + m) < t (l + m + 1)) (hξ : ∀ r < m, t (l + 1 + r) = ξ) (k j : ℕ)
    (hμ : min (j + k + 1) (l + m) + 1 - max j (l + 1) ≤ k) :
    (bSplinePoly t k j (l + m) - bSplinePoly t k j l).eval ξ = 0 := by
  induction k generalizing j with
  | zero => rw [bSplinePoly_zero_add_eq j hμ, sub_self, eval_zero]
  | succ k ih =>
    simp only [bSplinePoly_succ, eval_sub, eval_add, eval_mul, eval_C, eval_X] at ih ⊢
    set a := (t (j + k + 1) - t j)⁻¹
    set b := (t (j + k + 2) - t (j + 1))⁻¹
    suffices h : a * (ξ - t j) * ((bSplinePoly t k j (l + m)).eval ξ -
        (bSplinePoly t k j l).eval ξ) + b * (t (j + k + 2) - ξ) *
        ((bSplinePoly t k (j + 1) (l + m)).eval ξ - (bSplinePoly t k (j + 1) l).eval ξ) = 0 by
      linear_combination h
    by_cases ha : min (j + k + 1) (l + m) + 1 - max j (l + 1) ≤ k <;>
      by_cases hb : min (j + 1 + k + 1) (l + m) + 1 - max (j + 1) (l + 1) ≤ k
    · rw [ih j ha, ih (j + 1) hb, mul_zero, mul_zero, add_zero]
    · -- `t (j + k + 2)` lies in the block.
      rw [ih j ha, knot_eq_of_mem_block hξ (r := j + k + 2) (by omega) (by omega)]
      ring
    · -- `t j` lies in the block.
      rw [ih (j + 1) hb, knot_eq_of_mem_block hξ (r := j) (by omega) (by omega)]
      ring
    · -- The knots of `N_{j,k+1}` are `t j < ξ = ⋯ = ξ < t (j + k + 2)`, and both jumps are `±1`.
      obtain ⟨hj, rfl⟩ : j = l ∧ m = k + 1 := by omega
      subst j
      have h₁ : t (l + k + 1) = ξ := knot_eq_of_mem_block hξ (by omega) (by omega)
      have h₂ : t (l + 1) = ξ := knot_eq_of_mem_block hξ le_rfl (by omega)
      have hl' : t l ≠ ξ := h₂ ▸ hl.ne
      have hr' : t (l + k + 2) ≠ ξ := by
        rw [← knot_eq_of_mem_block hξ (r := l + (k + 1)) (by omega) le_rfl]
        exact (show l + (k + 1) + 1 = l + k + 2 by omega) ▸ hlm.ne'
      rw [bSplinePoly_eq_zero t (k := k) (i := l) (l := l + (k + 1)) (Or.inr (by omega)),
        bSplinePoly_eq_zero t (k := k) (i := l + 1) (l := l) (Or.inl (by omega)),
        eval_bSplinePoly_self (fun r hr => hξ r (by omega)) hl',
        show l + (k + 1) = l + 1 + k by omega,
        eval_bSplinePoly_self_add (fun r hr => knot_eq_of_mem_block hξ (by omega) (by omega))
          (by rwa [show l + 1 + k + 1 = l + k + 2 by omega])]
      simp only [eval_zero, a, b, h₁, h₂]
      field_simp [sub_ne_zero.2 hl'.symm, sub_ne_zero.2 hr']
      ring

/-- The jump of `N_{j,k}` at a block `ξ = t (l + 1) = ⋯ = t (l + m)` is divisible by
`(X - ξ) ^ (k + 1 - μ)`, where `μ = min (j + k + 1) (l + m) + 1 - max j (l + 1)` is the number of
knots of `N_{j,k}` in the block. -/
private theorem X_sub_C_pow_dvd_bSplinePoly_sub_of_block (ht : Monotone t) (hl : t l < t (l + 1))
    (hlm : t (l + m) < t (l + m + 1)) (hξ : ∀ r < m, t (l + 1 + r) = ξ) (k j : ℕ) :
    (X - C ξ) ^ (k + 1 - (min (j + k + 1) (l + m) + 1 - max j (l + 1))) ∣
      bSplinePoly t k j (l + m) - bSplinePoly t k j l := by
  induction k generalizing j with
  | zero =>
    by_cases hμ : min (j + 0 + 1) (l + m) + 1 - max j (l + 1) ≤ 0
    · rw [bSplinePoly_zero_add_eq j hμ, sub_self]
      exact dvd_zero _
    · rw [show 0 + 1 - (min (j + 0 + 1) (l + m) + 1 - max j (l + 1)) = 0 by omega, pow_zero]
      exact one_dvd _
  | succ k ih =>
    by_cases hμ : min (j + (k + 1) + 1) (l + m) + 1 - max j (l + 1) ≤ k + 1
    · rw [show k + 1 + 1 - (min (j + (k + 1) + 1) (l + m) + 1 - max j (l + 1)) =
          k + 1 - (min (j + (k + 1) + 1) (l + m) + 1 - max j (l + 1)) + 1 by omega,
        X_sub_C_pow_succ_dvd_iff]
      refine ⟨eval_bSplinePoly_sub_eq_zero hl hlm hξ (k + 1) j hμ, ?_⟩
      rw [derivative_sub, derivative_bSplinePoly_succ ht k j (l + m),
        derivative_bSplinePoly_succ ht k j l, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
      exact dvd_sub (((pow_dvd_pow _ (by omega)).trans (ih j)).mul_left _)
        (((pow_dvd_pow _ (by omega)).trans (ih (j + 1))).mul_left _)
    · rw [show k + 1 + 1 - (min (j + (k + 1) + 1) (l + m) + 1 - max j (l + 1)) = 0 by omega,
        pow_zero]
      exact one_dvd _

/-- **Smoothness of a B-spline at a multiple knot, by local multiplicity**, for the polynomial
pieces. Let `t` be nondecreasing, let the knots `t (l + 1), …, t (l + m)` all equal `ξ`, and let
the knot intervals `[t l, t (l + 1))` and `[t (l + m), t (l + m + 1))` be nonempty. If `ξ` occurs
`μ` times among the knots `t i, …, t (i + k + 1)` of `bSpline t k i`, then the polynomial pieces of
`bSpline t k i` on these two intervals agree at `ξ` to order `k - μ`: their difference is divisible
by `(X - ξ) ^ (k + 1 - μ)`. For `μ ≥ k + 1` the statement is empty. -/
theorem X_sub_C_pow_dvd_bSplinePoly_sub_of_localMult (ht : Monotone t) (hl : t l < t (l + 1))
    (hlm : t (l + m) < t (l + m + 1)) (hξ : ∀ r < m, t (l + 1 + r) = ξ) (k i : ℕ) :
    (X - C ξ) ^ (k + 1 - ((Finset.range (k + 2)).filter fun j => t (i + j) = ξ).card) ∣
      bSplinePoly t k i (l + m) - bSplinePoly t k i l := by
  refine (pow_dvd_pow _ (Nat.sub_le_sub_left ?_ _)).trans
    (X_sub_C_pow_dvd_bSplinePoly_sub_of_block ht hl hlm hξ k i)
  -- The knots of `N_{i,k}` in the block are among those equal to `ξ`.
  rw [← Nat.card_Icc]
  refine Finset.card_le_card_of_injOn (· - i) (fun r hr => ?_) fun r hr r' hr' h => ?_
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, by
      rw [Nat.add_sub_cancel' (by omega)]
      exact knot_eq_of_mem_block hξ (by omega) (by omega)⟩
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hr hr'
    simp only at h
    omega

/-- **Smoothness of a B-spline at a multiple knot**, for the polynomial pieces. Let `t` be
nondecreasing, let the knots `t (l + 1), …, t (l + m)` all equal `ξ`, and let the knot intervals
`[t l, t (l + 1))` and `[t (l + m), t (l + m + 1))` be nonempty. Then the polynomial pieces of
`bSpline t k i` on these two intervals agree at `ξ` to order `k - m`: their difference is divisible
by `(X - ξ) ^ (k + 1 - m)`. For `m = 0` the two intervals coincide; for `m ≥ k + 1` the statement
is empty. When only `μ < m` of these knots are knots of `bSpline t k i`, the pieces agree to the
higher order `k - μ`, by `X_sub_C_pow_dvd_bSplinePoly_sub_of_localMult`. -/
theorem X_sub_C_pow_dvd_bSplinePoly_sub (ht : Monotone t) (hl : t l < t (l + 1))
    (hlm : t (l + m) < t (l + m + 1)) (hξ : ∀ r < m, t (l + 1 + r) = ξ) (k i : ℕ) :
    (X - C ξ) ^ (k + 1 - m) ∣ bSplinePoly t k i (l + m) - bSplinePoly t k i l := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  refine (pow_dvd_pow _ (Nat.sub_le_sub_left ?_ _)).trans
    (X_sub_C_pow_dvd_bSplinePoly_sub_of_localMult ht hl hlm hξ k i)
  -- The knots equal to `ξ` are exactly those of the block, of which there are `m`.
  have h₁ : t l < ξ := knot_eq_of_mem_block hξ le_rfl (by omega) ▸ hl
  have h₂ : ξ < t (l + m + 1) := knot_eq_of_mem_block hξ (by omega) le_rfl ▸ hlm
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
