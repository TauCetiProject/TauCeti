/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Taylor and quadrature residuals of curves with a Lipschitz derivative

Let `w : ℝ → E` be a curve in a real normed space with derivative `w' r` within `[a, b]` at every
`r ∈ [a, b]`. This file bounds, with sharp constants, the residuals of the elementary Taylor
expansions and quadrature rules when the last derivative involved is Lipschitz on `[a, b]`. The
space `E` need not be complete, and the derivatives are taken within `[a, b]`, so they are
one-sided at the endpoints.

* First order, `w'` `M`-Lipschitz: `‖w u - w s - (u - s) • w' s‖ ≤ M (u - s)² / 2` for `s`, `u`
  in `[a, b]` in either order (`TauCeti.norm_sub_sub_smul_le_of_lipschitzOnWith`). With `u > s`
  this is the forward Taylor residual, with `u < s` the backward one, which for `s = t + h`,
  `u = t` reads `‖w (t + h) - w t - h • w' (t + h)‖ ≤ M h² / 2`
  (`TauCeti.norm_sub_sub_smul_apply_add_le_of_lipschitzOnWith`). Asymptotically, it suffices
  that `w` be differentiable near `s` with `w' r - w' s = O(r - s)` as `r → s`: then
  `w (s + h) - w s - h • w' s = O(h²)` as `h → 0` (`TauCeti.isBigO_add_sub_sub_smul_sq`).
* First order, for the `k`-th derivative within `[a, b]` of a function whose `(k + 2)`-th one has
  norm at most `M` there: the same bound `M (u - s)² / 2`
  (`ContDiffOn.norm_iteratedDerivWithin_sub_sub_smul_le`).
* Second order, `w'` with derivative `w''` and `w''` `M`-Lipschitz:
  `‖w u - w s - (u - s) • w' s - ((u - s)² / 2) • w'' s‖ ≤ M |u - s|³ / 6`
  (`TauCeti.norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith`).
* Order `n`, for successive derivatives `w 0, …, w n` with `w n` `M`-Lipschitz: `w 0 u` differs from
  the Taylor polynomial `∑ k ≤ n, ((u - s)ᵏ / k!) • w k s` by at most `M |u - s|ⁿ⁺¹ / (n + 1)!`
  (`TauCeti.norm_sub_sum_smul_le_of_lipschitzOnWith`). The first two items are the cases `n = 1`
  and `n = 2`.
* The trapezoidal rule: `‖w (t + h) - w t - (h/2) • (w' t + w' (t + h))‖ ≤ M h³ / 12` for `w''`
  `M`-Lipschitz (`TauCeti.norm_sub_sub_smul_add_le_of_lipschitzOnWith`), and in two-sided form
  `‖w u - w s - ((u - s)/2) • (w' s + w' u)‖ ≤ M |u - s|³ / 12` for `s`, `u` in `[a, b]` in either
  order (`TauCeti.norm_sub_sub_half_smul_add_le_of_lipschitzOnWith`).
* The midpoint rule: `‖w (t + h) - w t - h • w' (t + h/2)‖ ≤ M h³ / 24` for `w''` `M`-Lipschitz
  (`TauCeti.norm_sub_sub_smul_apply_add_half_le_of_lipschitzOnWith`).

The constants are attained by `w r = r²` (first order) and `w r = r³`
(the second order and the two quadrature rules), and a Lipschitz bound `M` on a derivative holds
whenever the next derivative has norm at most `M`. For a solution `y` of `y' = f(t, y)`, with
`w = y` and `w' r = f r (y r)`, these residuals are the parts of the local errors of the Euler,
trapezoidal and midpoint one-step methods that do not involve the Lipschitz constant of `f`.

All bounds come from the mean value inequality with a polynomial majorant in
`TauCeti.Analysis.Calculus.MeanValue`, chiefly its two-sided form
`TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford (2022), (19) and Section 2.4, for the truncation errors of the Euler, trapezoidal and
  midpoint methods.
-/

public section

open Set Filter
open scoped Nat NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Taylor residuals -/

variable {w w' w'' : ℝ → E} {a b : ℝ} {M : ℝ≥0}

/-- The derivative of `r ↦ w r - (r - s) • v`, the first-order Taylor residual of `w` at `s`
with the slope `v`. -/
private lemma hasDerivWithinAt_sub_sub_smul {S : Set ℝ} {r s : ℝ} {v : E}
    (hw : HasDerivWithinAt w (w' r) S r) :
    HasDerivWithinAt (fun ρ ↦ w ρ - (ρ - s) • v) (w' r - v) S r := by
  simpa using hw.fun_sub (((hasDerivAt_id' r).sub_const s).smul_const v).hasDerivWithinAt

/-- **The Taylor residual of order `n`.** Let `w 0, …, w n` be curves such that `w k` has derivative
`w (k + 1) r` within `[a, b]` at every `r ∈ [a, b]`, for `k < n`. If `w n` is `M`-Lipschitz on
`[a, b]`, then for `s`, `u` in `[a, b]`, in either order, `w 0 u` differs from its Taylor polynomial
of degree `n` at `s` by at most `M |u - s| ^ (n + 1) / (n + 1)!`. -/
theorem norm_sub_sum_smul_le_of_lipschitzOnWith {w : ℕ → ℝ → E} {n : ℕ}
    (hw : ∀ k < n, ∀ r ∈ Icc a b, HasDerivWithinAt (w k) (w (k + 1) r) (Icc a b) r)
    (hM : LipschitzOnWith M (w n) (Icc a b)) {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖w 0 u - ∑ k ∈ Finset.range (n + 1), ((u - s) ^ k / k !) • w k s‖ ≤
      M * |u - s| ^ (n + 1) / (n + 1)! := by
  induction n generalizing w u with
  | zero => simpa [← dist_eq_norm, Real.dist_eq] using hM.dist_le_mul u hu s hs
  | succ n ih =>
    -- The derivative of the residual is the residual of order `n` of `w 1`.
    have hd (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivWithinAt
          (fun ρ ↦ w 0 ρ - ∑ k ∈ Finset.range (n + 2), ((ρ - s) ^ k / k !) • w k s)
          (w 1 r - ∑ k ∈ Finset.range (n + 1), ((r - s) ^ k / k !) • w (k + 1) s)
          (Icc a b) r := by
      refine (hw 0 n.succ_pos r hr).fun_sub (HasDerivAt.hasDerivWithinAt ?_)
      simp_rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      refine (HasDerivAt.fun_sum fun k _ ↦ ?_).add_const _
      convert ((((hasDerivAt_id' r).sub_const s).fun_pow (k + 1)).div_const
        ((k + 1)! : ℝ)).smul_const (w (k + 1) s) using 2
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have key := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := n + 1)
      (C := M / (n + 1)!) hd (fun r hr ↦ (ih (w := fun k ↦ w (k + 1))
        (fun k hk ↦ hw (k + 1) (Nat.succ_lt_succ hk)) hM hr).trans_eq (by ring)) hs hu
    convert key using 1
    · simp [Finset.sum_range_succ' _ (n + 1)]
    · rw [Nat.factorial_succ (n + 1)]
      push_cast
      field_simp

/-- **The first-order Taylor residual.** If `w` has derivative `w' r` within `[a, b]` at every
`r ∈ [a, b]` and `w'` is `M`-Lipschitz on `[a, b]`, then for `s`, `u` in `[a, b]`, in either
order, `‖w u - w s - (u - s) • w' s‖ ≤ M (u - s) ^ 2 / 2`. -/
theorem norm_sub_sub_smul_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hM : LipschitzOnWith M w' (Icc a b)) {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖w u - w s - (u - s) • w' s‖ ≤ M * (u - s) ^ 2 / 2 := by
  have key := norm_sub_sum_smul_le_of_lipschitzOnWith (n := 1)
    (w := fun | 0 => w | _ => w') (by simpa using hw) hM hs hu
  simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using key

/-- **The first-order Taylor residual of an iterated derivative.** If `f` is `C^n` on `[a, b]` with
`k + 2 ≤ n` and its `(k + 2)`-th derivative within `[a, b]` has norm at most `M` there, then the
`k`-th derivative within `[a, b]` differs at `u` from its first-order Taylor polynomial at `s` by at
most `M (u - s) ^ 2 / 2`, for `s`, `u` in `[a, b]` in either order. -/
theorem _root_.ContDiffOn.norm_iteratedDerivWithin_sub_sub_smul_le {f : ℝ → E} {C : ℝ}
    {n : WithTop ℕ∞} {k : ℕ} (hf : ContDiffOn ℝ n f (Icc a b)) (hk : (k + 2 : ℕ) ≤ n)
    (hC : ∀ r ∈ Icc a b, ‖iteratedDerivWithin (k + 2) f (Icc a b) r‖ ≤ C) {s u : ℝ}
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖iteratedDerivWithin k f (Icc a b) u - iteratedDerivWithin k f (Icc a b) s -
      (u - s) • iteratedDerivWithin (k + 1) f (Icc a b) s‖ ≤ C * (u - s) ^ 2 / 2 := by
  rcases le_or_gt b a with hba | hab
  · -- A degenerate interval has at most one point.
    obtain rfl : u = s := by linarith [hu.1, hu.2, hs.1, hs.2]
    simp
  have hI := uniqueDiffOn_Icc hab
  lift C to ℝ≥0 using (norm_nonneg _).trans (hC s hs)
  have hd {j : ℕ} (hj : j < k + 2) (r : ℝ) (hr : r ∈ Icc a b) :=
    hf.hasDerivWithinAt_iteratedDerivWithin ((Nat.cast_lt.2 hj).trans_le hk) hI hr
  exact norm_sub_sub_smul_le_of_lipschitzOnWith (hd (by omega))
    ((convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (hd (by omega))
      fun r hr ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hC r hr) hs hu

/-- **The backward Taylor residual.** If `w` has derivative `w' r` within `[a, b]` at every
`r ∈ [a, b]` and `w'` is `M`-Lipschitz on `[a, b]`, then for `t` and `t + h` in `[a, b]`,
`‖w (t + h) - w t - h • w' (t + h)‖ ≤ M h ^ 2 / 2`. -/
theorem norm_sub_sub_smul_apply_add_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hM : LipschitzOnWith M w' (Icc a b)) {t h : ℝ} (ht : t ∈ Icc a b) (hth : t + h ∈ Icc a b) :
    ‖w (t + h) - w t - h • w' (t + h)‖ ≤ M * h ^ 2 / 2 :=
  calc ‖w (t + h) - w t - h • w' (t + h)‖ = ‖w t - w (t + h) - (t - (t + h)) • w' (t + h)‖ := by
        rw [← norm_neg]
        congr 1
        module
    _ ≤ M * (t - (t + h)) ^ 2 / 2 := norm_sub_sub_smul_le_of_lipschitzOnWith hw hM hth ht
    _ = M * h ^ 2 / 2 := by ring

/-- **The second-order Taylor residual.** If `w` has derivative `w' r` and `w'` has derivative
`w'' r` within `[a, b]` at every `r ∈ [a, b]`, and `w''` is `M`-Lipschitz on `[a, b]`, then for `s`,
`u` in `[a, b]`, in either order,
`‖w u - w s - (u - s) • w' s - ((u - s) ^ 2 / 2) • w'' s‖ ≤ M |u - s| ^ 3 / 6`. -/
theorem norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hM : LipschitzOnWith M w'' (Icc a b)) {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖w u - w s - (u - s) • w' s - ((u - s) ^ 2 / 2) • w'' s‖ ≤ M * |u - s| ^ 3 / 6 := by
  have key := norm_sub_sum_smul_le_of_lipschitzOnWith (n := 2)
    (w := fun | 0 => w | 1 => w' | _ => w'')
    (fun k hk ↦ by interval_cases k <;> assumption) hM hs hu
  simpa [Finset.sum_range_succ, Nat.factorial, sub_sub, add_assoc] using key

/-- **The first-order Taylor residual is quadratic.** If `w` has derivative `w' r` at every `r`
near `s` and `w' r - w' s = O(r - s)` as `r → s`, then `w (s + h) - w s - h • w' s = O(h ^ 2)`
as `h → 0`. -/
theorem isBigO_add_sub_sub_smul_sq {s : ℝ} (hw : ∀ᶠ r in 𝓝 s, HasDerivAt w (w' r) r)
    (hw' : (fun r ↦ w' r - w' s) =O[𝓝 s] fun r ↦ r - s) :
    (fun h ↦ w (s + h) - w s - h • w' s) =O[𝓝 0] fun h ↦ h ^ 2 := by
  obtain ⟨C, hC⟩ := hw'.bound
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (hw.and hC)
  have hI : ∀ r ∈ Icc (s - ε / 2) (s + ε / 2), dist r s < ε := fun r hr ↦ by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  refine Asymptotics.IsBigO.of_bound (C / 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with h hh
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hh
  have key := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := 1) (C := C)
    (fun r hr ↦ hasDerivWithinAt_sub_sub_smul (s := s) (v := w' s)
      ((hP (hI r hr)).1.hasDerivWithinAt))
    (fun r hr ↦ by simpa [Real.norm_eq_abs] using (hP (hI r hr)).2)
    (show s ∈ Icc (s - ε / 2) (s + ε / 2) from ⟨by linarith, by linarith⟩)
    (show s + h ∈ Icc (s - ε / 2) (s + ε / 2) from ⟨by linarith, by linarith⟩)
  convert key using 1
  · simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero]
    abel_nf
  · simp only [norm_pow, Real.norm_eq_abs, add_sub_cancel_left]
    ring

/-! ### Quadrature residuals -/

variable {t h : ℝ}

/-- **The trapezoidal rule residual.** If `w` has derivative `w' r` and `w'` has derivative
`w'' r` within `[a, b]` at every `r ∈ [a, b]`, and `w''` is `M`-Lipschitz on `[a, b]`, then for
`a ≤ t`, `0 ≤ h` and `t + h ≤ b`,
`‖w (t + h) - w t - (h / 2) • (w' t + w' (t + h))‖ ≤ M h ^ 3 / 12`. -/
theorem norm_sub_sub_smul_add_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hM : LipschitzOnWith M w'' (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b) :
    ‖w (t + h) - w t - (h / 2) • (w' t + w' (t + h))‖ ≤ M * h ^ 3 / 12 := by
  have hsub : Icc t (t + h) ⊆ Icc a b := Icc_subset_Icc ht hth
  -- The residual `R r = w r - w t - ((r - t) / 2) • (w' t + w' r)` has derivative
  -- `(1 / 2) • (w' r - w' t - (r - t) • w'' r)`, half a backward Taylor residual of `w'`.
  have hd (r : ℝ) (hr : r ∈ Icc t (t + h)) :
      HasDerivWithinAt (fun ρ ↦ w ρ - w t - ((ρ - t) / 2) • (w' t + w' ρ))
        ((1 / 2 : ℝ) • (w' r - w' t - (r - t) • w'' r)) (Icc t (t + h)) r := by
    convert (((hw r (hsub hr)).mono hsub).sub_const (w t)).fun_sub
      ((((hasDerivAt_id' r).sub_const t).div_const 2).hasDerivWithinAt.fun_smul
        (((hw' r (hsub hr)).mono hsub).const_add (w' t))) using 1
    module
  have key := norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_left (n := 2) (C := M / 4)
    (by linarith) hd fun r hr ↦ by
      have hr' := hsub (Ico_subset_Icc_self hr)
      rw [norm_smul, ← norm_neg (w' r - _ - _), show -(w' r - w' t - (r - t) • w'' r) =
        w' t - w' r - (t - r) • w'' r by module]
      calc ‖(1 / 2 : ℝ)‖ * ‖w' t - w' r - (t - r) • w'' r‖ ≤
            1 / 2 * (M * (t - r) ^ 2 / 2) := by
            rw [Real.norm_of_nonneg (by norm_num)]
            gcongr
            exact norm_sub_sub_smul_le_of_lipschitzOnWith hw' hM hr' ⟨ht, by linarith⟩
        _ = M / 4 * (r - t) ^ 2 := by ring
  convert key using 1
  · simp
  · ring

/-- **The two-sided trapezoidal rule residual.** If `w` has derivative `w' r` and `w'` has
derivative `w'' r` within `[a, b]` at every `r ∈ [a, b]`, and `w''` is `M`-Lipschitz on `[a, b]`,
then for `s`, `u` in `[a, b]`, in either order,
`‖w u - w s - ((u - s) / 2) • (w' s + w' u)‖ ≤ M |u - s| ^ 3 / 12`. -/
theorem norm_sub_sub_half_smul_add_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hM : LipschitzOnWith M w'' (Icc a b)) {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖w u - w s - ((u - s) / 2) • (w' s + w' u)‖ ≤ M * |u - s| ^ 3 / 12 := by
  wlog hsu : s ≤ u generalizing s u
  · rw [abs_sub_comm, ← norm_neg]
    convert this hu hs (le_of_not_ge hsu) using 2
    module
  have h := norm_sub_sub_smul_add_le_of_lipschitzOnWith hw hw' hM hs.1 (sub_nonneg.2 hsu)
    (by linarith [hu.2])
  rwa [add_sub_cancel, ← abs_of_nonneg (pow_nonneg (sub_nonneg.2 hsu) 3), abs_pow] at h

/-- **The midpoint rule residual.** If `w` has derivative `w' r` and `w'` has derivative `w'' r`
within `[a, b]` at every `r ∈ [a, b]`, and `w''` is `M`-Lipschitz on `[a, b]`, then for `a ≤ t`,
`0 ≤ h` and `t + h ≤ b`, `‖w (t + h) - w t - h • w' (t + h / 2)‖ ≤ M h ^ 3 / 24`. -/
theorem norm_sub_sub_smul_apply_add_half_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hM : LipschitzOnWith M w'' (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b) :
    ‖w (t + h) - w t - h • w' (t + h / 2)‖ ≤ M * h ^ 3 / 24 := by
  have hc : t + h / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h₁ := norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith hw hw' hM hc (u := t + h)
    ⟨by linarith, hth⟩
  have h₂ := norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith hw hw' hM hc (u := t)
    ⟨ht, by linarith⟩
  -- The second-order residuals at the midpoint, towards `t + h` and towards `t`, have the same
  -- quadratic term, which cancels in their difference.
  have heq : w (t + h) - w t - h • w' (t + h / 2) =
      (w (t + h) - w (t + h / 2) - (t + h - (t + h / 2)) • w' (t + h / 2) -
          ((t + h - (t + h / 2)) ^ 2 / 2) • w'' (t + h / 2)) -
        (w t - w (t + h / 2) - (t - (t + h / 2)) • w' (t + h / 2) -
          ((t - (t + h / 2)) ^ 2 / 2) • w'' (t + h / 2)) := by
    module
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [show t + h - (t + h / 2) = h / 2 by ring, show t - (t + h / 2) = -(h / 2) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  ring

end TauCeti
