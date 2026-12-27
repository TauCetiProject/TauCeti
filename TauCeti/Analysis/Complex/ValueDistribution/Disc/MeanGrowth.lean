/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCover
public import TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.ValueDistribution.Proximity.LogDeriv
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Uniform mean growth of maps omitting the roots of unity

Let `F` be holomorphic on the unit disc with `F 0 = 0`, and suppose that `F` omits the `N`-th roots
of unity for some `N ≥ 2`. This file bounds the circle means of `log⁺ ‖F ^ N‖`, that is, the
Nevanlinna proximity function `m(r, F ^ N)`, with constants that do not depend on `N`:

`m(r, F ^ N) ≤ 8 log (1 / (1 - r)) + 4 log⁺ (1 / ‖F' 0‖) + 74 log 2` for `0 ≤ r < 1`.

For the universal covering `F` of `ℂ ∖ μ_N` based at `0` one has `‖F' 0‖ ≥ 1`, because the unit disc
omits `μ_N`. This gives the uniform mean growth theorem of Calegari, Dimitrov and Tang: the three
functions `F ^ N`, `F ^ N / (F ^ N - 1)` and `1 / (F ^ N - 1)` have circle means of `log⁺` at most
`C log (N / (1 - r))`, with one absolute constant `C` for all `N ≥ 2`. It is the integral input for
the holonomy rank bound in the proof of the unbounded denominators conjecture.

## Outline of the proof

Write `S(r) = m(r, F ^ N) = N m(r, F)` and let `p_N(x) = x ^ N / (x ^ N - 1)` be the pivot.

* By the first main theorem, `S(r) - log 4 ≤ m(r, p_N ∘ F)`.
* By the chain identity for the pivot, `m(r, p_N ∘ F)` is at most `m(r, F / F')` plus the proximity
  function of the logarithmic derivative of `1 - F ^ N`.
* By Jensen's inequality for `F'`, `m(r, F / F')` is at most `m(r, F)`, plus the proximity function
  of the logarithmic derivative of `1 - F`, plus a constant depending on `‖F' 0‖`.
* Both `1 - F` and `1 - F ^ N` are free of zeros, so both logarithmic derivatives are bounded by
  `log⁺` of `(S(R) + log 2) / (R - r)` for any `R` with `r < R < 1`.

Since `m(r, F) = S(r) / N ≤ S(r) / 2`, this bounds `S(r)` by the logarithm of `S(R) / (R - r)`, and
`Real.le_of_forall_le_add_mul_posLog_div` turns that into logarithmic growth.

Calegari, Dimitrov and Tang first bound the maximum of `‖F‖` on circles through the uniformization
of `ℂ ∖ μ_N` and treat small `N` separately. The absorption argument used here needs neither, and
applies to every holomorphic map omitting `μ_N`, not only to the covering.

## Main results

* `DifferentiableOn.proximity_pow_top_le_of_pow_ne_one`: the explicit bound for `m(r, F ^ N)`.
* `TauCeti.PointedCover.one_le_norm_deriv_toFun_zero_of_pow_ne_one`: `1 ≤ ‖F' 0‖` for the covering.
* `TauCeti.PointedCover.proximity_pow_top_le`, `TauCeti.PointedCover.proximity_pivotMap_top_le` and
  `TauCeti.PointedCover.proximity_one_div_pow_sub_one_top_le`: explicit bounds for the three
  functions of the covering.
* `TauCeti.uniform_mean_growth`: the uniform mean growth theorem.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  **38** (2025), 627–702, Theorem 6.0.1 (p. 679) and §6.2 (pp. 682–684).
-/

public section

open Filter Metric Real Set TauCeti ValueDistribution

variable {F : ℂ → ℂ} {N : ℕ} {r : ℝ}

/-- The logarithmic derivative estimate for `1 - F`, where `F 0 = 0` and `F` omits the value `1`,
with `m(t, F)` replaced by an upper bound `M` for it and the numerical factor taken out of `log⁺`.
-/
private theorem AnalyticOnNhd.proximity_logDeriv_one_sub_top_le {s t M : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 t)) (hF₀ : F 0 = 0)
    (hF₁ : ∀ z ∈ closedBall 0 t, F z ≠ 1) (hs : 0 ≤ s) (hst : s < t) (hM : proximity F ⊤ t ≤ M) :
    proximity (logDeriv fun z ↦ 1 - F z) ⊤ s ≤
      log⁺ ((M + Real.log 2) / (t - s)) + 2 * Real.log 2 + Real.exp (-1) := by
  have h := hF.proximity_logDeriv_const_sub_top_le hF₁ (by simp [hF₀])
    ((abs_of_nonneg hs).trans_lt hst)
  rw [norm_one, posLog_one, add_zero, abs_of_nonneg hs, mul_div_assoc] at h
  have : 0 < t - s := sub_pos.2 hst
  have hm₀ : 0 ≤ proximity F ⊤ t := proximity_nonneg t
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmono : log⁺ ((proximity F ⊤ t + Real.log 2) / (t - s)) ≤
      log⁺ ((M + Real.log 2) / (t - s)) :=
    posLog_le_posLog ((neg_nonpos.2 zero_le_one).trans (by positivity)) (by gcongr)
  have h4 : log⁺ (4 : ℝ) = 2 * Real.log 2 := by rw [posLog_eq_log (by norm_num), Real.log_four_eq]
  linarith [posLog_mul (x := 4) (y := (proximity F ⊤ t + Real.log 2) / (t - s))]

/-- For `F` holomorphic on the unit disc with `F 0 = 0`, `F' 0 ≠ 0` and `F ^ N ≠ 1`, the zero-free
logarithmic derivative estimate bounds `m(s, F ^ N)` by the logarithm of `m(t, F ^ N) / (t - s)` for
`0 < s < t < 1`. The constants do not depend on `N ≥ 2`. -/
private theorem proximity_pow_top_add_log_two_le (hN : 2 ≤ N) {s t : ℝ} (hs₀ : 0 < s)
    (hst : s < t) (ht : t < 1) (hF : AnalyticOnNhd ℂ F (ball 0 1)) (hF₀ : F 0 = 0)
    (hF₁ : deriv F 0 ≠ 0) (hFN : ∀ z ∈ ball 0 1, F z ^ N ≠ 1) :
    proximity (F ^ N) ⊤ s + Real.log 2 ≤
      15 * Real.log 2 + 4 * Real.exp (-1) + 2 * log⁺ ‖deriv F 0‖⁻¹ +
        4 * log⁺ ((proximity (F ^ N) ⊤ t + Real.log 2) / (t - s)) := by
  have hN₀ : N ≠ 0 := by lia
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow (x : ℝ) : proximity (F ^ N) ⊤ x = N * proximity F ⊤ x := by
    rw [proximity_pow_top, Pi.smul_apply, nsmul_eq_mul]
  have hFt : AnalyticOnNhd ℂ F (closedBall 0 t) := hF.mono (closedBall_subset_ball ht)
  have hFs : AnalyticOnNhd ℂ F (closedBall 0 s) := hFt.mono (closedBall_subset_closedBall hst.le)
  have hFs' : AnalyticOnNhd ℂ F (closedBall 0 |s|) := by rwa [abs_of_pos hs₀]
  -- the zero-free estimate, for `F` and for `F ^ N`
  have hM : proximity F ⊤ t ≤ proximity (F ^ N) ⊤ t := by
    rw [hpow]
    exact le_mul_of_one_le_left (proximity_nonneg t) (by linarith)
  have hL₁ := hFt.proximity_logDeriv_one_sub_top_le hF₀
    (fun z hz h ↦ hFN z (closedBall_subset_ball ht hz) (by simp [h])) hs₀.le hst hM
  have hLN := (hFt.pow N).proximity_logDeriv_one_sub_top_le (by simp [hF₀, hN₀])
    (fun z hz ↦ hFN z (closedBall_subset_ball ht hz)) hs₀.le hst le_rfl
  -- the pivot, from above and from below
  have h0mem : (0 : ℂ) ∈ closedBall 0 |s| := mem_closedBall_self (abs_nonneg s)
  have hF'ne : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |s|), deriv F z ≠ 0 :=
    codiscreteWithin_mono sphere_subset_closedBall
      (hFs'.deriv.preimage_zero_mem_codiscreteWithin hF₁ h0mem
        ⟨⟨0, h0mem⟩, (convex_closedBall 0 |s|).isPreconnected⟩)
  have hup := (hFs'.mono sphere_subset_closedBall).meromorphicOn.proximity_pivotMap_top_le
    hs₀.ne' hF'ne N
  have hquot := hFs'.proximity_div_deriv_top_le hs₀.ne' hF₁ 1
  have hlow := hFs.meromorphicOn.mul_discCharacteristic_sub_log_four_le_discCharacteristic_pivotMap
    ((hFs' 0 h0mem).meromorphicOrderAt_pos_iff_eq_zero.2 hF₀) hs₀ N
  have hsb : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball (hst.trans ht).le
  rw [(hF.mono hsb).discCharacteristic_eq_proximity_top,
    ((hF.pivotMap hFN).mono hsb).discCharacteristic_eq_proximity_top] at hlow
  have hc : -Real.log ‖deriv F 0‖ ≤ log⁺ ‖deriv F 0‖⁻¹ := by
    rw [← Real.log_inv]
    exact le_max_right _ _
  have hhalf : 2 * proximity F ⊤ s ≤ proximity (F ^ N) ⊤ s := by
    rw [hpow]
    gcongr
    exact proximity_nonneg s
  rw [← hpow, Real.log_four_eq] at hlow
  rw [norm_one, posLog_one] at hquot
  simp only [Pi.pow_apply] at hLN
  linarith

/-- **Uniform mean growth for maps omitting the roots of unity.** Let `N ≥ 2` and let `F` be
holomorphic on the unit disc with `F 0 = 0`, `F' 0 ≠ 0` and `F z ^ N ≠ 1` for all `z`. Then for
`0 ≤ r < 1` the mean of `log⁺ ‖F ^ N‖` over the circle of radius `r` is at most
`8 log (1 / (1 - r)) + 4 log⁺ (1 / ‖F' 0‖) + 74 log 2`. The bound does not depend on `N`. -/
theorem DifferentiableOn.proximity_pow_top_le_of_pow_ne_one (hF : DifferentiableOn ℂ F (ball 0 1))
    (hF₀ : F 0 = 0) (hF₁ : _root_.deriv F 0 ≠ 0) (hN : 2 ≤ N) (hFN : ∀ z ∈ ball 0 1, F z ^ N ≠ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    proximity (F ^ N) ⊤ r ≤
      8 * Real.log (1 - r)⁻¹ + 4 * log⁺ ‖_root_.deriv F 0‖⁻¹ + 74 * Real.log 2 := by
  rcases hr₀.eq_or_lt with rfl | hr
  · have h : proximity (F ^ N) ⊤ 0 = 0 := by simp [proximity_top, hF₀]
    rw [h, sub_zero, inv_one, Real.log_one]
    have := Real.log_pos one_lt_two
    have := posLog_nonneg (x := ‖_root_.deriv F 0‖⁻¹)
    positivity
  -- absorption on `[r, 1)`
  have h := Real.le_of_forall_le_add_mul_posLog_div (r := r) (ρ := 1) (b := 4)
    (S := fun x ↦ proximity (F ^ N) ⊤ x + Real.log 2) (by norm_num) hr₁
    (fun x _ ↦ add_nonneg (proximity_nonneg x) (Real.log_nonneg one_le_two))
    fun x hx t ht ↦ proximity_pow_top_add_log_two_le hN (hr.trans_le hx.1) ht.1 ht.2
      (hF.analyticOnNhd isOpen_ball) hF₀ hF₁ hFN
  have h8 : log⁺ (2 * 4 : ℝ) = 3 * Real.log 2 := by
    rw [posLog_eq_log (by norm_num), show (2 * 4 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hgap : log⁺ (1 - r)⁻¹ = Real.log (1 - r)⁻¹ := by
    have h1r : 0 < 1 - r := sub_pos.2 hr₁
    rw [posLog_eq_log]
    exact ((one_le_inv₀ h1r).2 (by linarith)).trans (le_abs_self _)
  rw [h8, hgap] at h
  linarith [Real.exp_neg_one_lt_d9, Real.log_two_gt_d9]

namespace TauCeti

namespace PointedCover

/-- If the complement of the `N`-th roots of unity has a pointed cover at `0`, then `N ≠ 0`, since
`0` lies in that complement. -/
theorem ne_zero_of_pow_ne_one (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0) : N ≠ 0 := by
  rintro rfl
  exact F.base_mem (pow_zero 0)

/-- If the complement of the `N`-th roots of unity has a pointed cover at `0`, then `2 ≤ N`: the
entire function `1 - exp` omits the value `1`, which excludes `N = 1` by Liouville's theorem. -/
theorem two_le_of_pow_ne_one (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0) : 2 ≤ N := by
  have h₀ := F.ne_zero_of_pow_ne_one
  have h₁ : N ≠ 1 := by
    rintro rfl
    have h := F.apply_eq_apply_of_differentiable (f := fun z ↦ 1 - Complex.exp z) (by fun_prop)
      (fun z ↦ by simp) 0 (Real.pi * Complex.I)
    norm_num [Complex.exp_pi_mul_I] at h
  lia

/-- A pointed cover of the complement of the `N`-th roots of unity, based at `0`, has derivative of
norm at least `1` at the origin, since the unit disc itself omits the `N`-th roots of unity. -/
theorem one_le_norm_deriv_toFun_zero_of_pow_ne_one (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0) :
    1 ≤ ‖deriv F.toFun 0‖ := by
  refine F.le_norm_deriv_toFun_zero_of_ball_subset fun z hz (h : z ^ N = 1) ↦ ?_
  exact (mem_ball_zero_iff.1 hz).ne (Complex.norm_eq_one_of_pow_eq_one h F.ne_zero_of_pow_ne_one)

variable (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0)

/-- For the covering `F` of the complement of the `N`-th roots of unity based at `0`, the mean of
`log⁺ ‖F ^ N‖` over the circle of radius `r` is at most `74 log (N / (1 - r))`. -/
theorem proximity_pow_top_le (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    proximity (fun z ↦ F.toFun z ^ N) ⊤ r ≤ 74 * Real.log (N / (1 - r)) := by
  have h := F.differentiableOn.proximity_pow_top_le_of_pow_ne_one F.map_zero
    (F.deriv_ne_zero (mem_ball_self one_pos)) F.two_le_of_pow_ne_one (fun z hz ↦ F.mapsTo hz)
    hr₀ hr₁
  have hc : log⁺ ‖deriv F.toFun 0‖⁻¹ = 0 := by
    rw [posLog_eq_zero_iff, abs_inv, abs_norm]
    exact inv_le_one_of_one_le₀ F.one_le_norm_deriv_toFun_zero_of_pow_ne_one
  have h1r : 0 < 1 - r := sub_pos.2 hr₁
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast F.two_le_of_pow_ne_one
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos hN'
  have hlogr : 0 ≤ Real.log (1 - r)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ h1r).2 (by linarith))
  rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity)]
  rw [hc, Pi.pow_def] at h
  exact h.trans (by linarith)

/-- A function `g`, analytic on the unit disc, whose characteristic differs from that of `F ^ N` by
at most `log 4` satisfies the bound for `F ^ N` with the constant `76` in place of `74`. -/
private theorem proximity_top_le_of_abs_discCharacteristic_sub_le (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hg₀ : ‖g 0‖ ≤ 1)
    (h : 0 < r →
      |discCharacteristic (fun z ↦ F.toFun z ^ N) r - discCharacteristic g r| ≤ Real.log 4) :
    proximity g ⊤ r ≤ 76 * Real.log (N / (1 - r)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast F.two_le_of_pow_ne_one
  have hlog : Real.log 2 ≤ Real.log (N / (1 - r)) :=
    Real.log_le_log two_pos (hN'.trans (le_div_self (by positivity) (sub_pos.2 hr₁) (by linarith)))
  rcases hr₀.eq_or_lt with rfl | hr
  · have hg₀' : log⁺ ‖g 0‖ = 0 := by rwa [posLog_eq_zero_iff, abs_norm]
    rw [proximity_top, circleAverage_zero, hg₀']
    linarith [Real.log_pos one_lt_two]
  replace h := h hr
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr₁.le
  rw [((F.differentiableOn.fun_pow N).mono hsub).discCharacteristic_eq_proximity_top,
    (hg.mono hsub).discCharacteristic_eq_proximity_top, Real.log_four_eq] at h
  linarith [(abs_le.1 h).1, F.proximity_pow_top_le hr₀ hr₁]

/-- For the covering `F` of the complement of the `N`-th roots of unity based at `0`, the mean of
`log⁺ ‖F ^ N / (F ^ N - 1)‖` over the circle of radius `r` is at most `76 log (N / (1 - r))`. -/
theorem proximity_pivotMap_top_le (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    proximity (fun z ↦ pivotMap N (F.toFun z)) ⊤ r ≤ 76 * Real.log (N / (1 - r)) := by
  have hF := F.differentiableOn.analyticOnNhd isOpen_ball
  exact F.proximity_top_le_of_abs_discCharacteristic_sub_le hr₀ hr₁
    (hF.pivotMap fun z hz ↦ F.mapsTo hz)
    (by simp [pivotMap_def, F.map_zero, F.ne_zero_of_pow_ne_one])
    fun hr ↦ ((hF.mono (closedBall_subset_ball hr₁)).meromorphicOn
      |>.abs_discCharacteristic_pow_sub_discCharacteristic_pivotMap_le
        ((hF 0 (mem_ball_self one_pos)).meromorphicOrderAt_pos_iff_eq_zero.2 F.map_zero) hr N)

/-- For the covering `F` of the complement of the `N`-th roots of unity based at `0`, the mean of
`log⁺ ‖1 / (F ^ N - 1)‖` over the circle of radius `r` is at most `76 log (N / (1 - r))`. -/
theorem proximity_one_div_pow_sub_one_top_le (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    proximity (fun z ↦ 1 / (F.toFun z ^ N - 1)) ⊤ r ≤ 76 * Real.log (N / (1 - r)) := by
  have hF := F.differentiableOn.analyticOnNhd isOpen_ball
  refine F.proximity_top_le_of_abs_discCharacteristic_sub_le hr₀ hr₁
    (analyticOnNhd_const.div ((hF.fun_pow N).sub analyticOnNhd_const)
      fun z hz ↦ sub_ne_zero.2 (F.mapsTo hz)) (by simp [F.map_zero, F.ne_zero_of_pow_ne_one])
    fun hr ↦ (((hF.mono (closedBall_subset_ball hr₁)).meromorphicOn
      |>.abs_discCharacteristic_pow_sub_discCharacteristic_one_div_pow_sub_one_le
        ((hF 0 (mem_ball_self one_pos)).meromorphicOrderAt_pos_iff_eq_zero.2 F.map_zero)
        hr N).trans
      (Real.log_le_log two_pos (by norm_num)))

end PointedCover

/-- **Uniform mean growth of the covering powers** (Calegari–Dimitrov–Tang, Theorem 6.0.1). There is
an absolute constant `C` such that for every `N`, every pointed cover `F` of the complement of the
`N`-th roots of unity at `0` and every `0 ≤ r < 1`, the means of `log⁺ ‖·‖` over the circle of
radius `r` of the three functions `F ^ N`, `F ^ N / (F ^ N - 1)` and `1 / (F ^ N - 1)` are at most
`C log (N / (1 - r))`. Such a cover can exist only for `N ≥ 2`
(`TauCeti.PointedCover.two_le_of_pow_ne_one`). The proof gives `C = 76`. -/
theorem uniform_mean_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∀ F : PointedCover {x : ℂ | x ^ N ≠ 1} 0, ∀ r : ℝ, 0 ≤ r → r < 1 →
        proximity (fun z ↦ F.toFun z ^ N) ⊤ r ≤ C * Real.log (N / (1 - r)) ∧
        proximity (fun z ↦ pivotMap N (F.toFun z)) ⊤ r ≤ C * Real.log (N / (1 - r)) ∧
        proximity (fun z ↦ 1 / (F.toFun z ^ N - 1)) ⊤ r ≤ C * Real.log (N / (1 - r)) := by
  refine ⟨76, by norm_num, fun N F r hr₀ hr₁ ↦ ⟨?_, F.proximity_pivotMap_top_le hr₀ hr₁,
    F.proximity_one_div_pow_sub_one_top_le hr₀ hr₁⟩⟩
  exact F.proximity_top_le_of_abs_discCharacteristic_sub_le hr₀ hr₁
    ((F.differentiableOn.analyticOnNhd isOpen_ball).fun_pow N)
    (by simp [F.map_zero, F.ne_zero_of_pow_ne_one])
    fun _ ↦ by simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)

end TauCeti
