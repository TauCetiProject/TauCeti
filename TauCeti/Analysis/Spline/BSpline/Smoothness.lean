/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Spline.BSpline.DividedDifference

/-!
# Smoothness of B-splines at multiple knots

A B-spline of degree `k` with nondecreasing knots is a piecewise polynomial whose smoothness at
a knot drops with the multiplicity of the knot: at a point that occurs `μ ≤ k` times among the
knots `t i, …, t (i + k + 1)` it is of class `C^{k − μ}` (`TauCeti.contDiffAt_bSpline`). At a
point that is not a knot (`μ = 0`) this is `C^k`. At multiplicity `k + 1` the B-spline may jump:
on the knots `0, 1, 1` the degree-one B-spline jumps from `1` to `0` at `1`.

Smoothness at the breakpoints is what makes the B-splines on an extended partition splines with
the prescribed multiplicities, the first step of the Curry–Schoenberg theorem.

## Main results

* `TauCeti.contDiffAt_bSpline`: the B-spline is of class `C^{k − μ}` at a point of multiplicity
  `μ ≤ k` among its knots.

## Implementation notes

The proof is by induction on `k`. Near a knot `x` of multiplicity `μ`, every other point has
multiplicity `0`, so the B-spline is continuous near `x` when `μ ≤ k`
(`TauCeti.continuousAt_bSpline`); this is the case `k − μ = 0`. When `μ < k`, the derivative
formula `TauCeti.hasDerivAt_bSpline_of_card_le` holds near `x` and writes the derivative as a
combination of two B-splines of degree `k − 1`, in which `x` has multiplicity at most `μ`.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.14 and (4.21).
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §2.4.4.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- Near `x`, no point occurs more often than `x` among the knots `t i, …, t (i + m - 1)`: the
other points equal to a knot are a finite set avoiding `x`. -/
private theorem eventually_card_filter_le (t : ℕ → ℝ) (i m : ℕ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, #{j ∈ range m | t (i + j) = y} ≤ #{j ∈ range m | t (i + j) = x} := by
  set S : Finset ℝ := {j ∈ range m | t (i + j) ≠ x}.image fun j => t (i + j)
  have hx : x ∉ (S : Set ℝ) := by simp [S]
  filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
  rcases eq_or_ne y x with rfl | hne
  · exact le_rfl
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun j hj hjy => hy ?_)]
    · exact Nat.zero_le _
    · exact mem_image.2 ⟨j, mem_filter.2 ⟨hj, hjy ▸ hne⟩, hjy⟩

/-- The B-spline is continuous near a point that occurs at most `k` times among its knots. -/
private theorem contDiffAt_zero_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : #{j ∈ range (k + 2) | t (i + j) = x} ≤ k) : ContDiffAt ℝ 0 (bSpline t k i) x :=
  contDiffAt_zero.2 ⟨_, eventually_card_filter_le t i (k + 2) x,
    fun _ hy => (continuousAt_bSpline ht k i (le_trans hy hx)).continuousWithinAt⟩

/-- **Smoothness of B-splines.** At a point `x` that occurs `μ ≤ k` times among the knots
`t i, …, t (i + k + 1)` of a nondecreasing knot sequence, the B-spline `bSpline t k i` of degree
`k` is of class `C^{k − μ}`. At a point that is not one of these knots, it is of class `C^k`. -/
theorem contDiffAt_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hμ : #{j ∈ range (k + 2) | t (i + j) = x} ≤ k) :
    ContDiffAt ℝ (k - #{j ∈ range (k + 2) | t (i + j) = x} : ℕ) (bSpline t k i) x := by
  induction k generalizing i with
  | zero => simpa using contDiffAt_zero_bSpline ht 0 i hμ
  | succ k ih =>
    set μ := #{j ∈ range (k + 1 + 2) | t (i + j) = x}
    rcases Nat.eq_zero_or_pos (k + 1 - μ) with h | h
    · rw [h]
      exact contDiffAt_zero_bSpline ht (k + 1) i hμ
    -- The degree-`k` B-splines of the derivative formula have multiplicity at most `μ` at `x`.
    have h₀ : #{j ∈ range (k + 2) | t (i + j) = x} ≤ μ :=
      card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega)))
    have h₁ : #{j ∈ range (k + 2) | t (i + 1 + j) = x} ≤ μ :=
      card_le_card_of_injOn (· + 1)
        (fun j hj => by
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj ⊢
          exact ⟨by omega, by rw [← hj.2, add_assoc, add_comm 1 j]⟩)
        (add_left_injective 1).injOn
    -- The derivative is of class `C^{k − μ}`, since the two B-splines are by induction.
    have hg : ContDiffAt ℝ (k - μ : ℕ) (fun y => (k + 1 : ℝ) * (bSpline t k i y /
        (t (i + k + 1) - t i) - bSpline t k (i + 1) y / (t (i + k + 2) - t (i + 1)))) x := by
      refine contDiffAt_const.mul (((ih i (h₀.trans (by omega))).of_le ?_).div_const _ |>.sub
        (((ih (i + 1) (h₁.trans (by omega))).of_le ?_).div_const _))
      · exact_mod_cast Nat.sub_le_sub_left h₀ k
      · exact_mod_cast Nat.sub_le_sub_left h₁ k
    rw [show k + 1 - μ = (k - μ : ℕ) + 1 by omega, Nat.cast_add_one]
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, eventually_card_filter_le t i (k + 1 + 2) x,
      fun y hy => (hasDerivAt_bSpline_of_card_le ht k i (hy.trans (by omega))).hasFDerivAt⟩,
      by simpa only [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
        (contDiffAt_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight hg⟩

end TauCeti
