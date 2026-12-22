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
public import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.Analysis.Calculus.IteratedDeriv.IntegerValues
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Puiseux branches at infinity and their integer values

A monic polynomial `Q(t, Y)` over `ℂ[t]` that is separable for all large `|t|` splits, for real
`t → ∞`, into linear factors `Y - t ^ D u_i(t ^ (-1 / N))`, where the `u_i` are analytic at `0`
(`TauCeti.exists_map_evalRingHom_eq_prod_X_sub_C_atTop`). This is the local Puiseux theorem
`TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow` applied at `s = 1 / t` to the
polynomial with roots scaled by `s ^ D`, which is monic with polynomial coefficients in `s`.

For a branch `φ(t) = t ^ D u(t ^ (-1 / N))`, the real and imaginary parts have the form
`g(t) = t ^ D a(t ^ (-1 / N))` with `a` real analytic at `0`, and the `(D + 1)`-st derivative of
such a `g` is `t⁻¹ w(t ^ (-1 / N))` with `w` analytic at `0`. So either it vanishes for all large
`t`, or it never vanishes and is `O(1 / t)` there
(`TauCeti.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le`). With Hilbert's estimate
`TauCeti.eventually_card_le_of_iteratedDeriv_ne_zero`, this bounds the number of integers in a
short window at which a branch takes integer values, unless the branch is a polynomial with
rational coefficients (`TauCeti.eventually_card_le_of_branch`).

## Main results

* `TauCeti.exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le`: the dichotomy for the
  `(D + 1)`-st derivative of `t ^ D a(t ^ (-1 / N))`.
* `TauCeti.eventually_card_le_of_branch`: few integer values of a Puiseux branch in short windows.
* `TauCeti.exists_map_evalRingHom_eq_prod_X_sub_C_atTop`: Puiseux branches at infinity.

## References

* P. Dèbes, *Arithmétique des revêtements de la droite*, §5.2.3, Théorème 5.2.9.
* J.-P. Serre, *Lectures on the Mordell–Weil theorem*, §9.6.
-/

public section

open Filter Metric Polynomial Set Topology

namespace TauCeti

section Branch

variable {N : ℕ}

/-- `(t ^ (-1 / N)) ^ N = t⁻¹` for `t ≥ 0` and `N ≠ 0`. -/
private theorem rpow_neg_inv_pow (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (-(N : ℝ)⁻¹)) ^ N = t⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht, neg_mul, inv_mul_cancel₀ (by exact_mod_cast hN),
    Real.rpow_neg_one]

/-- For `t > (r ^ N)⁻¹` the point `t ^ (-1 / N)` lies in `(0, r)`. -/
private theorem rpow_neg_inv_mem_Ioo (hN : N ≠ 0) {r t : ℝ} (hr : 0 < r) (ht : (r ^ N)⁻¹ < t) :
    t ^ (-(N : ℝ)⁻¹) ∈ Ioo 0 r := by
  have ht0 : 0 < t := (inv_pos.mpr (pow_pos hr N)).trans ht
  refine ⟨Real.rpow_pos_of_pos ht0 _, ?_⟩
  rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg ht0.le _) hr.le hN, rpow_neg_inv_pow hN ht0.le]
  exact inv_lt_of_inv_lt₀ (pow_pos hr N) ht

/-- The coefficients `w_k` of the derivatives of `t ^ D a(t ^ (-1 / N))`: `w_0 = a` and
`w_{k + 1}(τ) = -(e_k w_k(τ) + τ w_k'(τ)) / N` with `e_k = N k - N D`. -/
private noncomputable def branchCoeff (N D : ℕ) (a : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => a
  | k + 1 => fun τ ↦ -(N : ℝ)⁻¹ *
      ((((N : ℤ) * k - N * D : ℤ) : ℝ) * branchCoeff N D a k τ + τ * deriv (branchCoeff N D a k) τ)

private theorem analyticOnNhd_branchCoeff {a : ℝ → ℝ} {U : Set ℝ} (ha : AnalyticOnNhd ℝ a U)
    (D k : ℕ) : AnalyticOnNhd ℝ (branchCoeff N D a k) U := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    exact analyticOnNhd_const.mul ((analyticOnNhd_const.mul ih).add (analyticOnNhd_id.mul ih.deriv))

/-- **Derivatives of `t ^ D a(t ^ (-1 / N))`.** With `ρ = t ^ (-1 / N)`, the `k`-th derivative is
`ρ ^ (N k - N D) w_k(ρ)` as long as `ρ` stays in the disc where `a` is analytic. -/
private theorem iteratedDeriv_eq_branchCoeff (hN : N ≠ 0) {a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ a (ball 0 r)) (D k : ℕ) {t : ℝ} (ht : (r ^ N)⁻¹ < t) :
    iteratedDeriv k (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t =
      (t ^ (-(N : ℝ)⁻¹)) ^ ((N : ℤ) * k - N * D) * branchCoeff N D a k (t ^ (-(N : ℝ)⁻¹)) := by
  have hpos (t : ℝ) (ht : (r ^ N)⁻¹ < t) : 0 < t := (inv_pos.mpr (pow_pos hr N)).trans ht
  have hball (t : ℝ) (ht : (r ^ N)⁻¹ < t) : t ^ (-(N : ℝ)⁻¹) ∈ ball (0 : ℝ) r := by
    have := rpow_neg_inv_mem_Ioo hN hr ht
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos this.1]
    exact this.2
  induction k generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero, CharP.cast_eq_zero, mul_zero, zero_sub]
    congr 1
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, pow_mul, rpow_neg_inv_pow hN (hpos t ht).le,
      inv_pow, inv_inv]
  | succ k ih =>
    set ρ := t ^ (-(N : ℝ)⁻¹)
    have ht0 := hpos t ht
    have hρ0 : ρ ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    set e : ℤ := (N : ℤ) * k - N * D
    set w := branchCoeff N D a k
    have heq : iteratedDeriv k (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) =ᶠ[𝓝 t]
        fun t ↦ (t ^ (-(N : ℝ)⁻¹)) ^ e * w (t ^ (-(N : ℝ)⁻¹)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy ↦ ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hρd : HasDerivAt (fun t : ℝ ↦ t ^ (-(N : ℝ)⁻¹)) (-(N : ℝ)⁻¹ * ρ ^ (N + 1)) t := by
      have h := Real.hasDerivAt_rpow_const (p := -(N : ℝ)⁻¹) (Or.inl ht0.ne')
      convert h using 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      field_simp
      ring
    have hw : HasDerivAt w (deriv w ρ) ρ :=
      ((analyticOnNhd_branchCoeff ha D k ρ (hball t ht)).differentiableAt).hasDerivAt
    have hd := ((hasDerivAt_zpow e ρ (Or.inl hρ0)).comp t hρd).mul (hw.comp t hρd)
    rw [show (fun t ↦ (t ^ (-(N : ℝ)⁻¹)) ^ e * w (t ^ (-(N : ℝ)⁻¹))) =
      ((fun x : ℝ ↦ x ^ e) ∘ fun t ↦ t ^ (-(N : ℝ)⁻¹)) * (w ∘ fun t ↦ t ^ (-(N : ℝ)⁻¹)) from rfl,
      hd.deriv]
    simp only [branchCoeff, Function.comp_apply, show branchCoeff N D a k = w from rfl,
      show t ^ (-(N : ℝ)⁻¹) = ρ from rfl]
    have he : (N : ℤ) * ↑(k + 1) - N * D = e + N := by push_cast [e]; ring
    rw [he, zpow_add₀ hρ0, zpow_sub_one₀ hρ0, zpow_natCast]
    simp only [e, pow_succ]
    field_simp
    ring

/-- `t ^ D a(t ^ (-1 / N))` is smooth for `t > (s ^ N)⁻¹` when `a` is analytic on the ball of
radius `s` about `0`. -/
private theorem contDiffOn_pow_mul_comp_rpow (hN : N ≠ 0) {a : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (ha : AnalyticOnNhd ℝ a (ball 0 s)) (D k : ℕ) :
    ContDiffOn ℝ k (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) (Ioi (s ^ N)⁻¹) := by
  intro t ht
  have hρ := rpow_neg_inv_mem_Ioo hN hs ht
  have ht0 : t ≠ 0 := ((inv_pos.mpr (pow_pos hs N)).trans ht).ne'
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_id.pow D).mul ?_)
  refine ContDiffAt.comp t ?_ (Real.contDiffAt_rpow_const_of_ne ht0)
  refine (ha _ ?_).contDiffAt.of_le le_top
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
  exact hρ.2

/-- **The `(D + 1)`-st derivative of `t ^ D a(t ^ (-1 / N))`.** For `a` real analytic at `0`,
the function `g(t) = t ^ D a(t ^ (-1 / N))` is `D + 1` times continuously differentiable
for large `t`, and its `(D + 1)`-st derivative either vanishes for all large `t` or, for all
large `t`, does not vanish and is at most `C / t` in absolute value. -/
theorem exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0)
    (N D : ℕ) :
    ∃ T : ℝ, ContDiffOn ℝ (D + 1 : ℕ) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) (Ioi T) ∧
      ((∀ t > T, iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t = 0) ∨
        ∃ C : ℝ, ∀ t > T, iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t ≠ 0 ∧
          |iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t| ≤ C / t) := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- For `N = 0` the function is `t ^ D a(1)`, a polynomial of degree `D`.
    refine ⟨0, ?_, Or.inl fun t _ ↦ ?_⟩
    · simpa using ((contDiff_id.pow D).mul contDiff_const).contDiffOn
    · simp
  obtain ⟨r, hr, har⟩ := ha.exists_ball_analyticOnNhd
  set w := branchCoeff N D a (D + 1)
  have hwa : AnalyticOnNhd ℝ w (ball 0 r) := analyticOnNhd_branchCoeff har D (D + 1)
  -- The `(D + 1)`-st derivative is `t⁻¹ w(t ^ (-1 / N))`.
  have hderiv (t : ℝ) (ht : (r ^ N)⁻¹ < t) :
      iteratedDeriv (D + 1) (fun t ↦ t ^ D * a (t ^ (-(N : ℝ)⁻¹))) t =
        t⁻¹ * w (t ^ (-(N : ℝ)⁻¹)) := by
    rw [iteratedDeriv_eq_branchCoeff hN hr har D (D + 1) ht]
    have ht0 : 0 ≤ t := ((inv_pos.mpr (pow_pos hr N)).trans ht).le
    rw [show (N : ℤ) * ↑(D + 1) - N * D = N by push_cast; ring, zpow_natCast,
      rpow_neg_inv_pow hN ht0]
  have hcont (s : ℝ) (hs : 0 < s) (hsr : s ≤ r) :=
    contDiffOn_pow_mul_comp_rpow hN hs (har.mono (ball_subset_ball hsr)) D (D + 1)
  rcases (hwa 0 (mem_ball_self hr)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff_ball.mp h0
    set s := min ε r
    have hs : 0 < s := lt_min hε hr
    refine ⟨(s ^ N)⁻¹, hcont s hs (min_le_right _ _), Or.inl fun t ht ↦ ?_⟩
    have hρ := rpow_neg_inv_mem_Ioo hN hs ht
    have hsle : (r ^ N)⁻¹ ≤ (s ^ N)⁻¹ := inv_anti₀ (pow_pos hs N)
      (pow_le_pow_left₀ hs.le (min_le_right _ _) N)
    rw [hderiv t (hsle.trans_lt ht), hεw _ ?_, mul_zero]
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
    exact hρ.2.trans_le (min_le_left _ _)
  · obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp hne)
    obtain ⟨δ, hδ, hδw⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hwa 0 (mem_ball_self hr)).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖w 0‖)))
    set s := min (min ε δ) r
    have hs : 0 < s := lt_min (lt_min hε hδ) hr
    have hsr : s ≤ r := min_le_right _ _
    refine ⟨(s ^ N)⁻¹, hcont s hs hsr, Or.inr ⟨‖w 0‖ + 1, fun t ht ↦ ?_⟩⟩
    have hρ := rpow_neg_inv_mem_Ioo hN hs ht
    have ht0 : 0 < t := (inv_pos.mpr (pow_pos hs N)).trans ht
    have hsle : (r ^ N)⁻¹ ≤ (s ^ N)⁻¹ := inv_anti₀ (pow_pos hs N) (pow_le_pow_left₀ hs.le hsr N)
    have hmem (c : ℝ) (hc : s ≤ c) : t ^ (-(N : ℝ)⁻¹) ∈ ball (0 : ℝ) c := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
      exact hρ.2.trans_le hc
    rw [hderiv t (hsle.trans_lt ht)]
    refine ⟨mul_ne_zero (inv_ne_zero ht0.ne')
      (hεw _ (hmem ε ((min_le_left _ _).trans (min_le_left _ _))) hρ.1.ne'), ?_⟩
    rw [abs_mul, abs_inv, abs_of_pos ht0, inv_mul_eq_div]
    gcongr
    exact (hδw _ (hmem δ ((min_le_left _ _).trans (min_le_right _ _)))).le

/-- A function `f : ℝ → ℂ` whose real and imaginary parts have vanishing `(D + 1)`-st derivative
on `(T, ∞)`, and which takes integer values at `D + 1` integers there, agrees on `(T, ∞)` with a
polynomial with rational coefficients: its Lagrange interpolant at these integers. -/
private theorem exists_forall_eq_eval₂_of_iteratedDeriv_eq_zero {f : ℝ → ℂ} {T : ℝ} {D : ℕ}
    (hre : ContDiffOn ℝ (D + 1 : ℕ) (fun t ↦ (f t).re) (Ioi T))
    (hre0 : ∀ t > T, iteratedDeriv (D + 1) (fun t ↦ (f t).re) t = 0)
    (him : ContDiffOn ℝ (D + 1 : ℕ) (fun t ↦ (f t).im) (Ioi T))
    (him0 : ∀ t > T, iteratedDeriv (D + 1) (fun t ↦ (f t).im) t = 0)
    {s : Finset ℤ} (hs : s.card = D + 1) (hsT : ∀ t ∈ s, T < t)
    (hsk : ∀ t ∈ s, ∃ k : ℤ, f t = k) :
    ∃ P : ℚ[X], ∀ t > T, f t = ((P.eval₂ (algebraMap ℚ ℝ) t : ℝ) : ℂ) := by
  classical
  choose k hk using hsk
  have hinj : InjOn (fun i : ℤ ↦ (i : ℝ)) s := fun i _ j _ h ↦ Int.cast_injective h
  set K : ℤ → ℚ := fun i ↦ if h : i ∈ s then (k i h : ℚ) else 0
  refine ⟨Lagrange.interpolate s (fun i : ℤ ↦ (i : ℚ)) K, fun t ht ↦ ?_⟩
  -- Interpolation at the nodes `s` recovers both parts.
  have hPmap : (Lagrange.interpolate s (fun i : ℤ ↦ (i : ℚ)) K).map (algebraMap ℚ ℝ) =
      Lagrange.interpolate s (fun i : ℤ ↦ (i : ℝ)) ((fun t ↦ (f t).re) ∘ fun i : ℤ ↦ (i : ℝ)) := by
    simp only [Lagrange.interpolate_apply, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Lagrange.map_basis, eq_ratCast, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [K, hi, hk i hi]
  have him0' : Lagrange.interpolate s (fun i : ℤ ↦ (i : ℝ))
      ((fun t ↦ (f t).im) ∘ fun i : ℤ ↦ (i : ℝ)) = 0 := by
    rw [← map_zero (Lagrange.interpolate s (fun i : ℤ ↦ (i : ℝ)))]
    refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi ↦ ?_
    simp [hk i hi]
  refine Complex.ext ((eq_eval_interpolate_of_iteratedDeriv_eq_zero (f := fun t ↦ (f t).re)
    (by rw [hs]; exact hre) (by rw [hs]; exact hre0) hinj hsT ht).trans ?_)
    ((eq_eval_interpolate_of_iteratedDeriv_eq_zero (f := fun t ↦ (f t).im)
      (by rw [hs]; exact him) (by rw [hs]; exact him0) hinj hsT ht).trans ?_)
  · rw [← hPmap, eval_map, Complex.ofReal_re]
  · rw [him0', eval_zero, Complex.ofReal_im]

/-- **Few integer values of a Puiseux branch.** Let `φ(t) = t ^ D u(t ^ (-1 / N))` with `u`
analytic at `0`, and suppose that `φ` does not agree on any half-line `(T, ∞)` with a
polynomial with rational coefficients. Then for every large `x`, at most `D + 1` of the integers
in the window `[x, x + x ^ β]`, `β = 1 / (2 (D + 1)²)`, are mapped by `φ` to integers. -/
theorem eventually_card_le_of_branch {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (N D : ℕ)
    (hP : ∀ (P : ℚ[X]) (T : ℝ), ∃ t > T,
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
  obtain ⟨T₁, hc₁, h₁⟩ := exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le hu0.re_ofReal N D
  obtain ⟨T₂, hc₂, h₂⟩ := exists_contDiffOn_iteratedDeriv_eq_zero_or_ne_zero_le hu0.im_ofReal N D
  rcases h₁ with h₁ | ⟨C₁, h₁⟩
  · rcases h₂ with h₂ | ⟨C₂, h₂⟩
    · -- Both parts are polynomials of degree at most `D`, determined by `D + 1` integer values.
      filter_upwards [eventually_gt_atTop (max T₁ T₂)] with x hx s hs
      by_contra! hcard
      obtain ⟨s₀, hs₀, hcard₀⟩ := Finset.exists_subset_card_eq hcard.le
      have hT (t : ℤ) (ht : t ∈ s₀) : max T₁ T₂ < t := hx.trans_le (hs t (hs₀ ht)).1
      obtain ⟨P, hP'⟩ := exists_forall_eq_eval₂_of_iteratedDeriv_eq_zero (T := max T₁ T₂)
        (by rw [show (fun t ↦ (_ : ℂ).re) = re from funext fun t ↦ (hre t).symm]
            exact hc₁.mono (Ioi_subset_Ioi (le_max_left _ _)))
        (by rw [show (fun t ↦ (_ : ℂ).re) = re from funext fun t ↦ (hre t).symm]
            exact fun t ht ↦ h₁ t ((le_max_left _ _).trans_lt ht))
        (by rw [show (fun t ↦ (_ : ℂ).im) = im from funext fun t ↦ (him t).symm]
            exact hc₂.mono (Ioi_subset_Ioi (le_max_right _ _)))
        (by rw [show (fun t ↦ (_ : ℂ).im) = im from funext fun t ↦ (him t).symm]
            exact fun t ht ↦ h₂ t ((le_max_right _ _).trans_lt ht))
        hcard₀ hT fun t ht ↦ (hs t (hs₀ ht)).2.2
      obtain ⟨t, ht, hne⟩ := hP P (max T₁ T₂)
      exact hne (hP' t ht)
    · filter_upwards [eventually_card_le_of_iteratedDeriv_ne_zero hc₂ (fun t ht ↦ (h₂ t ht).1)
        (fun t ht ↦ (h₂ t ht).2)] with x hx s hs
      refine hx s fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2.1, 0, ?_⟩
      obtain ⟨k, hk⟩ := (hs t ht).2.2
      exact (him _).trans (by rw [hk]; simp)
  · filter_upwards [eventually_card_le_of_iteratedDeriv_ne_zero hc₁ (fun t ht ↦ (h₁ t ht).1)
      (fun t ht ↦ (h₁ t ht).2)] with x hx s hs
    refine hx s fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2.1, ?_⟩
    obtain ⟨k, hk⟩ := (hs t ht).2.2
    exact ⟨k, (hre _).trans (by rw [hk]; simp)⟩

end Branch

section AtTop

/-- **Roots scaled at infinity.** For `Q` monic over `ℂ[t]` of degree `n` in `Y`, there are `D`
and a family `F(s)` of monic polynomials of degree `n`, with coefficients polynomial in `s`,
whose roots for `s ≠ 0` are `s ^ D` times those of `Q(1 / s, Y)`. -/
private theorem exists_eq_scaleRoots_map_evalRingHom_inv {Q : ℂ[X][X]} (hQ : Q.Monic) :
    ∃ (D : ℕ) (F : ℂ → ℂ[X]), (∀ s, (F s).Monic) ∧ (∀ s, (F s).natDegree = Q.natDegree) ∧
      (∀ k < Q.natDegree, ∃ b : ℂ[X], ∀ s, (F s).coeff k = b.eval s) ∧
      ∀ s ≠ 0, F s = (Q.map (evalRingHom s⁻¹)).scaleRoots (s ^ D) := by
  classical
  set n := Q.natDegree
  set D := (Finset.range n).sup fun k ↦ (Q.coeff k).natDegree
  have hD (k : ℕ) (hk : k < n) : (Q.coeff k).natDegree ≤ (n - k) * D :=
    (Finset.le_sup (f := fun k ↦ (Q.coeff k).natDegree) (Finset.mem_range.mpr hk)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  set b : ℕ → ℂ[X] := fun k ↦ reflect ((n - k) * D) (Q.coeff k)
  set F : ℂ → ℂ[X] := fun s ↦ X ^ n + ∑ k : Fin n, C ((b k).eval s) * X ^ (k : ℕ)
  have hmonic (s : ℂ) : (F s).Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hdeg (s : ℂ) : (F s).natDegree = n := by
    simp only [F]
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
      natDegree_X_pow]
  have hcoeff (s : ℂ) (k : ℕ) (hk : k < n) : (F s).coeff k = (b k).eval s := by
    simp only [F, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp [hk.ne]
    · intro j _ hj
      simp only [ite_eq_right_iff]
      exact fun h ↦ (hj (Fin.ext h.symm)).elim
    · simp
  refine ⟨D, F, hmonic, hdeg, fun k hk ↦ ⟨b k, fun s ↦ hcoeff s k hk⟩, fun s hs ↦ ?_⟩
  ext k
  rw [coeff_scaleRoots, hQ.natDegree_map, coeff_map, coe_evalRingHom]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [hcoeff s k hk]
    have h : (b k).eval s * s⁻¹ ^ ((n - k) * D) = (Q.coeff k).eval s⁻¹ := by
      let := invertibleOfNonzero (inv_ne_zero hs)
      simpa [invOf_eq_inv] using
        eval₂_reflect_mul_pow (RingHom.id ℂ) s⁻¹ ((n - k) * D) (Q.coeff k) (hD k hk)
    rw [← h, ← pow_mul, mul_comm D, mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow,
      mul_one]
  · have h1 : (F s).coeff Q.natDegree = 1 := by
      have := (hmonic s).coeff_natDegree
      rwa [hdeg s] at this
    rw [h1, hQ.coeff_natDegree, eval_one, Nat.sub_self, pow_zero, mul_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hdeg s]), coeff_eq_zero_of_natDegree_lt hk,
      eval_zero, zero_mul]

/-- **Puiseux branches at infinity.** Let `Q(t, Y)` be monic in `Y` with coefficients in `ℂ[t]`,
and separable in `Y` at every `t` with `|t| > R`. Then there are `N ≠ 0`, `D`, a threshold `T`
and functions `u_i`, analytic at `0`, such that for every real `t > T` the specialization
`Q(t, Y)` is the product of the linear factors `Y - t ^ D u_i(t ^ (-1 / N))`. -/
theorem exists_map_evalRingHom_eq_prod_X_sub_C_atTop {Q : ℂ[X][X]} (hQ : Q.Monic) {R : ℝ}
    (hsep : ∀ t : ℂ, R < ‖t‖ → (Q.map (evalRingHom t)).Separable) :
    ∃ (N D : ℕ) (T : ℝ) (u : Fin Q.natDegree → ℂ → ℂ), N ≠ 0 ∧ (∀ i, AnalyticAt ℂ (u i) 0) ∧
      ∀ t : ℝ, T < t → Q.map (evalRingHom (t : ℂ)) =
        ∏ i, (X - C ((t : ℂ) ^ D * u i ((t ^ (-(N : ℝ)⁻¹) : ℝ)))) := by
  obtain ⟨D, F, hmonic, hdeg, hcoeff, hscale⟩ := exists_eq_scaleRoots_map_evalRingHom_inv hQ
  -- Apply the local Puiseux theorem to `F` at `s = 0`.
  set R₀ := (max R 0 + 1)⁻¹
  have hR₀ : 0 < R₀ := inv_pos.mpr (by positivity)
  have hF : ∀ k < Q.natDegree, AnalyticOnNhd ℂ (fun y ↦ (F y).coeff k) (ball 0 R₀) :=
    fun k hk y _ ↦ by
      obtain ⟨b, hb⟩ := hcoeff k hk
      rw [show (fun y ↦ (F y).coeff k) = fun y ↦ b.eval y from funext hb]
      exact AnalyticOnNhd.eval_polynomial b y (mem_univ y)
  have hsepF : ∀ y ∈ ball (0 : ℂ) R₀, y ≠ 0 → (F y).Separable := fun y hy hy0 ↦ by
    rw [hscale y hy0]
    refine (hsep y⁻¹ ?_).scaleRoots (hy0.isUnit.pow D)
    rw [mem_ball_zero_iff] at hy
    rw [norm_inv]
    calc R < max R 0 + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
      _ = R₀⁻¹ := (inv_inv _).symm
      _ < ‖y‖⁻¹ := inv_strictAnti₀ (norm_pos_iff.mpr hy0) hy
  set N := Q.natDegree.factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  set R' := min R₀ 1
  have hR' : 0 < R' := lt_min hR₀ one_pos
  have hR'le : R' ^ N ≤ R₀ :=
    (pow_le_of_le_one hR'.le (min_le_right _ _) hN).trans (min_le_left _ _)
  obtain ⟨u, hu, hfac, -⟩ := TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow
    (F := F) (c := 0) hF (fun y _ ↦ hmonic y) (fun y _ ↦ hdeg y) hsepF hN hR'le dvd_rfl
  refine ⟨N, D, (R' ^ N)⁻¹, u, hN, fun i ↦ hu i 0 (mem_ball_self hR'), fun t ht ↦ ?_⟩
  -- Substitute `s = t⁻¹ = ζ ^ N` with `ζ = t ^ (-1 / N)` and undo the scaling of the roots.
  have hζ := rpow_neg_inv_mem_Ioo hN hR' ht
  have ht0 : 0 < t := (inv_pos.mpr (pow_pos hR' N)).trans ht
  have hζball : ((t ^ (-(N : ℝ)⁻¹) : ℝ) : ℂ) ∈ ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hζ.1.le]
    exact hζ.2
  have hpow : (((t ^ (-(N : ℝ)⁻¹) : ℝ) : ℂ)) ^ N = (t : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, rpow_neg_inv_pow hN ht0.le, Complex.ofReal_inv]
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h := hfac _ hζball
  rw [zero_add, hpow, hscale _ (inv_ne_zero ht0'), inv_inv] at h
  have h2 := congrArg (fun p ↦ p.scaleRoots ((t : ℂ) ^ D)) h
  simp only [← scaleRoots_mul, ← mul_pow, inv_mul_cancel₀ ht0', one_pow, scaleRoots_one,
    prod_scaleRoots, X_sub_C_scaleRoots] at h2
  exact h2.trans (Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm])

end AtTop

end TauCeti
