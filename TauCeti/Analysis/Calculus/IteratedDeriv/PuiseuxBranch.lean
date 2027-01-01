/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.RescaledProfile
import TauCeti.Analysis.Calculus.IteratedDeriv.IntegerValues
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Derivatives and integer values of Puiseux branches at infinity

A Puiseux branch at infinity is a function `φ(t) = t ^ D u(t ^ (-1 / N))` of a large real variable
`t`, with `u` analytic at `0`. Its real and imaginary parts have the form
`g(t) = t ^ D a(t ^ (-1 / N))` with `a` real analytic at `0`, and the `(D + 1)`-st derivative of
such a `g` is `t⁻¹ w(t ^ (-1 / N))` with `w` analytic at `0`. So either it vanishes for all large
`t`, or it never vanishes and is `O(1 / t)` there
(`AnalyticAt.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le`). With Hilbert's estimate
`ContDiffOn.eventually_card_le_of_iteratedDeriv_ne_zero`, this bounds the number of integers in a
short window at which a branch takes integer values, unless the branch is a polynomial with
rational coefficients (`AnalyticAt.eventually_card_le_of_branch`).

## Main results

* `AnalyticAt.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le`: the dichotomy for the
  `(D + 1)`-st derivative of `t ^ D a(t ^ (-1 / N))`.
* `AnalyticAt.eventually_card_le_of_branch`: few integer values of a Puiseux branch in short
  windows.

## References

* P. Dèbes, *Arithmétique des revêtements de la droite*, §5.2.3, Théorème 5.2.9.
* J.-P. Serre, *Lectures on the Mordell–Weil theorem*, §9.6.
-/

public section

open Filter Metric Polynomial Set Topology

namespace TauCeti

variable {N : ℕ}

/-- A threshold `(r ^ N)⁻¹` with `r > 0` is positive, so every `t` beyond it is positive. -/
private theorem pos_of_inv_pow_lt {r t : ℝ} (hr : 0 < r) (ht : (r ^ N)⁻¹ < t) : 0 < t :=
  (inv_pos.mpr (pow_pos hr N)).trans ht

/-- The coefficients `w_k` of the derivatives of `t ^ D a(t ^ (-1 / N))`: `w_0 = a` and
`w_{k + 1}(τ) = (D - k) w_k(τ) - τ w_k'(τ) / N`. -/
private noncomputable def branchCoeff (N D : ℕ) (a : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => a
  | k + 1 => fun τ ↦
      ((D : ℝ) - k) * branchCoeff N D a k τ + -(N : ℝ)⁻¹ * (τ * deriv (branchCoeff N D a k) τ)

private theorem analyticOnNhd_branchCoeff {a : ℝ → ℝ} {U : Set ℝ} (ha : AnalyticOnNhd ℝ a U)
    (D k : ℕ) : AnalyticOnNhd ℝ (branchCoeff N D a k) U := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    exact (analyticOnNhd_const.mul ih).add (analyticOnNhd_const.mul (analyticOnNhd_id.mul ih.deriv))

/-- **Derivatives of `t ^ D a(t ^ (-1 / N))`.** The `k`-th derivative is
`t ^ (D - k) w_k(t ^ (-1 / N))` as long as `t ^ (-1 / N)` stays in the disc where `a` is
analytic. -/
private theorem iteratedDeriv_eq_branchCoeff {a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ a (ball 0 r)) (D k : ℕ) {t : ℝ} (ht : (r ^ N)⁻¹ < t) :
    iteratedDeriv k (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t =
      t ^ ((D : ℝ) - k) * branchCoeff N D a k (t ^ (-(N : ℝ)⁻¹)) := by
  induction k generalizing t with
  | zero => simp [branchCoeff]
  | succ k ih =>
    have heq : iteratedDeriv k (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) =ᶠ[𝓝 t]
        fun t ↦ t ^ ((D : ℝ) - k) * branchCoeff N D a k (t ^ (-(N : ℝ)⁻¹)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy ↦ ih hy
    have ht0 := pos_of_inv_pow_lt hr ht
    rcases eq_or_ne N 0 with rfl | hN
    · -- For `N = 0` the argument of `w_k` is constantly `1`.
      rw [iteratedDeriv_succ, heq.deriv_eq]
      simp [branchCoeff, Real.deriv_rpow_const, ← sub_sub]
      ring
    have hw : DifferentiableAt ℝ (branchCoeff N D a k) (t ^ (-(N : ℝ)⁻¹)) :=
      (analyticOnNhd_branchCoeff ha D k _
        (Real.rpow_neg_inv_natCast_mem_ball hr hN ht)).differentiableAt
    have hd := hasDerivAt_rpow_smul_comp_rpow_smul ((D : ℝ) - k) (-(N : ℝ)⁻¹) (1 : ℝ) ht0.ne'
      (by simpa using hw.hasDerivAt.hasFDerivAt)
    simp only [smul_eq_mul, mul_one, ContinuousLinearMap.toSpanSingleton_apply] at hd
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv, branchCoeff]
    congr 2
    push_cast
    ring

/-- `t ^ D a(t ^ (-1 / N))` is smooth for `t > (r ^ N)⁻¹` when `a` is analytic on the ball of
radius `r` about `0`. -/
private theorem contDiffOn_pow_mul_comp_rpow {a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ a (ball 0 r)) (D k : ℕ) :
    ContDiffOn ℝ k (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) (Ioi (r ^ N)⁻¹) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using ((contDiff_id.pow D).mul contDiff_const).contDiffOn
  intro t ht
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_id.pow D).mul ?_)
  refine ContDiffAt.comp t ?_ (Real.contDiffAt_rpow_const_of_ne (pos_of_inv_pow_lt hr ht).ne')
  exact (ha _ (Real.rpow_neg_inv_natCast_mem_ball hr hN ht)).contDiffAt.of_le le_top

/-- **The `(D + 1)`-st derivative of `t ^ D a(t ^ (-1 / N))`.** For `a` real analytic at `0`,
the function `g(t) = t ^ D a(t ^ (-1 / N))` is `D + 1` times continuously differentiable
for large `t`, and its `(D + 1)`-st derivative either vanishes for all large `t` or, for all
large `t`, does not vanish and is at most `C / t` in absolute value. -/
theorem _root_.AnalyticAt.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le {a : ℝ → ℝ}
    (ha : AnalyticAt ℝ a 0) (N D : ℕ) :
    ∃ T : ℝ, ContDiffOn ℝ (D + 1 : ℕ) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) (Ioi T) ∧
      ((∀ t > T, iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t = 0) ∨
        ∃ C : ℝ, ∀ t > T, iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t ≠ 0 ∧
          |iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t| ≤ C / t) := by
  obtain ⟨r, hr, har⟩ := ha.exists_ball_analyticOnNhd
  have hcont := contDiffOn_pow_mul_comp_rpow (N := N) hr har D (D + 1)
  rcases eq_or_ne N 0 with rfl | hN
  · -- For `N = 0` the function is `t ^ D a(1)`, a polynomial of degree `D`.
    exact ⟨_, hcont, Or.inl fun t _ ↦ by simp⟩
  set w := branchCoeff N D a (D + 1)
  have hwa : AnalyticOnNhd ℝ w (ball 0 r) := analyticOnNhd_branchCoeff har D (D + 1)
  -- The `(D + 1)`-st derivative is `t⁻¹ w(t ^ (-1 / N))`.
  have hderiv (t : ℝ) (ht : (r ^ N)⁻¹ < t) :
      iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t =
        t⁻¹ * w (t ^ (-(N : ℝ)⁻¹)) := by
    rw [iteratedDeriv_eq_branchCoeff hr har D (D + 1) ht, Nat.cast_add_one,
      sub_add_cancel_left, Real.rpow_neg_one]
  -- Since `t ^ (-1 / N) → 0`, what holds for `w` near `0` holds at `t ^ (-1 / N)` for large `t`.
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (-(N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)))
  have hw0 := hwa 0 (mem_ball_self hr)
  rcases hw0.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((eventually_gt_atTop (r ^ N)⁻¹).and (hlim.eventually h0))
    refine ⟨T, hcont.mono fun t ht ↦ (hT t (le_of_lt ht)).1, Or.inl fun t ht ↦ ?_⟩
    obtain ⟨htr, hwt⟩ := hT t ht.le
    rw [hderiv t htr, hwt, mul_zero]
  · obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (r ^ N)⁻¹).and
      ((hlim.eventually (eventually_nhdsWithin_iff.mp hne)).and
        (hlim.eventually (hw0.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖w 0‖))))))
    refine ⟨T, hcont.mono fun t ht ↦ (hT t (le_of_lt ht)).1, Or.inr ⟨‖w 0‖ + 1, fun t ht ↦ ?_⟩⟩
    obtain ⟨htr, hwt, hbound⟩ := hT t ht.le
    have ht0 := pos_of_inv_pow_lt hr htr
    rw [hderiv t htr]
    refine ⟨mul_ne_zero (inv_ne_zero ht0.ne') (hwt (Real.rpow_pos_of_pos ht0 _).ne'), ?_⟩
    rw [abs_mul, abs_inv, abs_of_pos ht0, inv_mul_eq_div]
    gcongr
    exact hbound.le

/-- Let `g` and `h` have vanishing `(D + 1)`-st derivative on `(T, ∞)`. If at `D + 1` integers there
`g` takes integer values and `h` vanishes, then on `(T, ∞)` the function `g` is a polynomial with
rational coefficients and `h` is zero. This is applied to the real and imaginary parts of a
branch. -/
private theorem exists_forall_eq_eval₂_and_eq_zero {g h : ℝ → ℝ} {T : ℝ} {D : ℕ}
    (hg : ContDiffOn ℝ (D + 1 : ℕ) g (Ioi T)) (hg0 : ∀ t > T, iteratedDeriv (D + 1) g t = 0)
    (hh : ContDiffOn ℝ (D + 1 : ℕ) h (Ioi T)) (hh0 : ∀ t > T, iteratedDeriv (D + 1) h t = 0)
    {s : Finset ℤ} (hs : s.card = D + 1) (hsT : ∀ t ∈ s, T < t)
    (hval : ∀ t ∈ s, (∃ k : ℤ, g t = k) ∧ h t = 0) :
    ∃ P : ℚ[X], ∀ t > T, g t = P.eval₂ (algebraMap ℚ ℝ) t ∧ h t = 0 := by
  rw [← hs] at hg hg0 hh hh0
  obtain ⟨P, hP⟩ := hg.exists_forall_eq_eval₂_of_iteratedDeriv_eq_zero (algebraMap ℚ ℝ) hg0
    (v := fun t : ℤ ↦ (t : ℚ)) (fun i _ j _ h ↦ Int.cast_injective h)
    (fun t ht ↦ by simpa using hsT t ht)
    fun t ht ↦ by
      obtain ⟨k, hk⟩ := (hval t ht).1
      exact ⟨k, by simpa using hk⟩
  refine ⟨P, fun t ht ↦ ⟨hP t ht, ?_⟩⟩
  rw [hh.eq_eval_interpolate_of_iteratedDeriv_eq_zero hh0 (v := fun t : ℤ ↦ (t : ℝ))
    (fun i _ j _ h ↦ Int.cast_injective h) hsT ht,
    Lagrange.interpolate_eq_of_values_eq_on (h ∘ fun t : ℤ ↦ (t : ℝ)) 0
      fun i hi ↦ by simp [(hval i hi).2], map_zero, eval_zero]

/-- **Few integer values of a Puiseux branch.** Let `φ(t) = t ^ D u(t ^ (-1 / N))` with `u`
analytic at `0`, and suppose that `φ` does not agree on any half-line `(T, ∞)` with a
polynomial with rational coefficients. Then for every large `x`, at most `D + 1` of the integers
in the window `[x, x + x ^ β]`, `β = 1 / (2 (D + 1)²)`, are mapped by `φ` to integers. -/
theorem _root_.AnalyticAt.eventually_card_le_of_branch {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (N D : ℕ) (hP : ∀ (P : ℚ[X]) (T : ℝ), ∃ t > T,
      (t : ℂ) ^ D * u ((t ^ (-(N : ℝ)⁻¹) : ℝ)) ≠ ((P.eval₂ (algebraMap ℚ ℝ) t : ℝ) : ℂ)) :
    ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℤ, (∀ t ∈ s, x ≤ t ∧
      (t : ℝ) ≤ x + x ^ (2 * ((D + 1 : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ∃ k : ℤ, ((t : ℝ) : ℂ) ^ D * u (((t : ℝ) ^ (-(N : ℝ)⁻¹) : ℝ)) = k) → s.card ≤ D + 1 := by
  set re : ℝ → ℝ := fun t ↦ t ^ D * (u ((t ^ (-(N : ℝ)⁻¹) : ℝ))).re
  set im : ℝ → ℝ := fun t ↦ t ^ D * (u ((t ^ (-(N : ℝ)⁻¹) : ℝ))).im
  have hre (t : ℝ) : re t = ((t : ℂ) ^ D * u ((t ^ (-(N : ℝ)⁻¹) : ℝ))).re := by
    simp [re, ← Complex.ofReal_pow]
  have him (t : ℝ) : im t = ((t : ℂ) ^ D * u ((t ^ (-(N : ℝ)⁻¹) : ℝ))).im := by
    simp [im, ← Complex.ofReal_pow]
  have hu0 : AnalyticAt ℂ u ((0 : ℝ) : ℂ) := by simpa using hu
  obtain ⟨T₁, hc₁, h₁⟩ := hu0.re_ofReal.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le N D
  obtain ⟨T₂, hc₂, h₂⟩ := hu0.im_ofReal.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le N D
  rcases h₁ with h₁ | ⟨C₁, h₁⟩
  · rcases h₂ with h₂ | ⟨C₂, h₂⟩
    · -- Both parts are polynomials of degree at most `D`, determined by `D + 1` integer values.
      filter_upwards [eventually_gt_atTop (max T₁ T₂)] with x hx s hs
      by_contra! hcard
      obtain ⟨s₀, hs₀, hcard₀⟩ := Finset.exists_subset_card_eq hcard.le
      obtain ⟨P, hP'⟩ := exists_forall_eq_eval₂_and_eq_zero (g := re) (h := im)
        (hc₁.mono (Ioi_subset_Ioi (le_max_left T₁ T₂)))
        (fun t ht ↦ h₁ t ((le_max_left _ _).trans_lt ht))
        (hc₂.mono (Ioi_subset_Ioi (le_max_right T₁ T₂)))
        (fun t ht ↦ h₂ t ((le_max_right _ _).trans_lt ht)) hcard₀
        (fun t ht ↦ hx.trans_le (hs t (hs₀ ht)).1) fun t ht ↦ by
          obtain ⟨k, hk⟩ := (hs t (hs₀ ht)).2.2
          exact ⟨⟨k, by rw [hre, hk, Complex.intCast_re]⟩, by rw [him, hk, Complex.intCast_im]⟩
      obtain ⟨t, ht, hne⟩ := hP P (max T₁ T₂)
      refine hne (Complex.ext ?_ ?_)
      · rw [← hre, (hP' t ht).1, Complex.ofReal_re]
      · rw [← him, (hP' t ht).2, Complex.ofReal_im]
    · filter_upwards [hc₂.eventually_card_le_of_iteratedDeriv_ne_zero (fun t ht ↦ (h₂ t ht).1)
        (fun t ht ↦ (h₂ t ht).2)] with x hx s hs
      refine hx s fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2.1, 0, ?_⟩
      obtain ⟨k, hk⟩ := (hs t ht).2.2
      exact (him _).trans (by rw [hk]; simp)
  · filter_upwards [hc₁.eventually_card_le_of_iteratedDeriv_ne_zero (fun t ht ↦ (h₁ t ht).1)
      (fun t ht ↦ (h₁ t ht).2)] with x hx s hs
    refine hx s fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2.1, ?_⟩
    obtain ⟨k, hk⟩ := (hs t ht).2.2
    exact ⟨k, (hre _).trans (by rw [hk]; simp)⟩

end TauCeti
