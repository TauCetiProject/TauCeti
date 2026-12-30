/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.Poisson.Logarithm
import TauCeti.Analysis.Complex.ValueDistribution.Proximity.Basic
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.MeasureTheory.Integral.PosLog

/-!
# The proximity function of a logarithmic derivative

This file bounds the Nevanlinna proximity function `m(r, g'/g) = proximity (logDeriv g) ⊤ r` of a
logarithmic derivative, uniformly in `g`, and compares `m(r, g/g')` with `m(r, g)`.

* Let `g` be holomorphic and zero-free on a neighbourhood of the closed disc `closedBall 0 R`, with
  `‖g 0‖ = 1`. Then `m(r, g'/g)` is bounded in terms of `m(R, g)` for `|r| < R`, including `r = 0`.
  For `0 < r < R` the bound implies
  `m(r, g'/g) ≤ log⁺ ((m(R, g) / r) * R / (R - r)) + log 2 + exp (-1)`.
* If `g` omits a value `w` with `‖w - g 0‖ = 1` instead of the value `0`, the same holds for the
  logarithmic derivative of `w - g`, with a bound in terms of `m(R, g)` and `‖w‖`.
* Passing from `g` to `w - g` in a logarithmic derivative, and from `g` to `g/g'`, needs no omitted
  value: the errors are proximity functions on the same circle and constants.

Estimates of this kind (lemmas on the logarithmic derivative) control `m(r, g'/g)` by the
characteristic of `g` with only a logarithmic loss, and are the analytic input to bounds on the
mean growth of covering maps of punctured planes.

The proof of the zero-free estimate starts from the circle-mean bound
`AnalyticOnNhd.circleAverage_norm_logDeriv_le` (in `TauCeti.Analysis.Complex.Poisson.Logarithm`),
obtained by differentiating the Herglotz representation of `log g`:

`circleAverage ‖g'/g‖ c r ≤ 2 R / (R ^ 2 - r ^ 2) * circleAverage |log ‖g‖| c R`.

When `‖g 0‖ = 1`, the mean of `|log ‖g‖|` over `sphere 0 R` is `2 m(R, g)`
(`AnalyticOnNhd.circleAverage_abs_log_norm_of_ne_zero`), and the entropy estimate
`CircleIntegrable.circleAverage_posLog_le_posLog_circleAverage_add` converts the mean of `‖g'/g‖`
into a bound for the mean of `log⁺ ‖g'/g‖`.

## Main results

* `AnalyticOnNhd.proximity_logDeriv_top_le`: the zero-free logarithmic derivative estimate
  `m(r, g'/g) ≤ log⁺ ((m(R, g) / r) * R / (R - r)) + log 2 + exp (-1)` for `‖g 0‖ = 1` and
  `0 < r < R`. It follows from `AnalyticOnNhd.proximity_logDeriv_top_le_sq_sub_sq`, where the
  argument of `log⁺` is `4 R m(R, g) / (R ^ 2 - r ^ 2)` and only `|r| < R` is assumed.
* `AnalyticOnNhd.proximity_logDeriv_const_sub_top_le`: the corresponding estimate for `w - g`, where
  `g` omits the value `w` and `‖w - g 0‖ = 1`, in terms of `m(R, g)` and `1 / (R - |r|)`.
* `MeromorphicOn.proximity_logDeriv_top_le_add`: for every `w` and `r ≠ 0`,
  `m(r, g'/g) ≤ m(r, (w - g)'/(w - g)) + m(r, 1/g) + log⁺ ‖w‖ + log 2`.
* `AnalyticOnNhd.proximity_div_deriv_top_le`: when `g' 0 ≠ 0`, for every `w` and `r ≠ 0`,
  `m(r, g/g') ≤ m(r, g) + m(r, (w - g)'/(w - g)) + log⁺ ‖w‖ + log 2 - log ‖g' 0‖`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. **38** (2025), 627–702, Lemma 6.1.7 and its proof (pp. 680–681), where the
  bound is stated with a strict inequality. The comparison of `g / g'` with `g` is the
  corresponding step of §6.2 there, done here with proximity functions only.
* W. K. Hayman, *Meromorphic Functions*, Oxford University Press (1964), §2.3.
-/

public section

open Complex Filter Metric Real Set Topology ValueDistribution

/-- **Change of the omitted value in a logarithmic derivative.** If `g` is meromorphic on the circle
`‖z‖ = |r|`, then for every `w` the proximity function of `g' / g` is at most that of the
logarithmic derivative of `w - g`, plus that of `1 / g`, plus constants. The two logarithmic
derivatives differ by the factor `1 - w / g`. -/
theorem MeromorphicOn.proximity_logDeriv_top_le_add {g : ℂ → ℂ} {r : ℝ}
    (hg : MeromorphicOn g (sphere 0 |r|)) (hr : r ≠ 0) (w : ℂ) :
    proximity (logDeriv g) ⊤ r ≤
      proximity (logDeriv fun z ↦ w - g z) ⊤ r + proximity g⁻¹ ⊤ r + log⁺ ‖w‖ + Real.log 2 := by
  have hcongr : logDeriv g =ᶠ[codiscreteWithin (sphere 0 |r|)]
      (logDeriv fun z ↦ w - g z) * ((fun _ ↦ 1) - (fun _ ↦ w) * g⁻¹) := by
    rw [EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro x hx
    -- Near `x`, a constant value `0` or `w` of `g` makes both sides vanish.
    have hconst (c : ℂ) : (∀ᶠ z in 𝓝[≠] x, deriv g z = 0) ∨ ∀ᶠ z in 𝓝[≠] x, g z ≠ c := by
      refine ((hg x hx).sub (MeromorphicAt.const c x)).eventually_eq_zero_or_eventually_ne_zero.imp
        (fun h ↦ ?_) fun h ↦ h.mono fun z ↦ sub_ne_zero.1
      have : g =ᶠ[𝓝[≠] x] fun _ ↦ c := h.mono fun z ↦ sub_eq_zero.1
      filter_upwards [this.nhdsNE_deriv] with z hz using by simpa using hz
    refine mem_of_superset (?_ : {z | logDeriv g z = _} ∈ 𝓝[≠] x) subset_union_left
    rcases hconst 0 with h | h₀
    · filter_upwards [h] with z hz
      simp [logDeriv_apply, hz]
    rcases hconst w with h | hw
    · filter_upwards [h] with z hz
      simp [logDeriv_apply, hz]
    filter_upwards [h₀, hw] with z hz hzw
    have : w - g z ≠ 0 := sub_ne_zero.2 hzw.symm
    simp only [Pi.inv_apply, Pi.mul_apply, Pi.sub_apply, logDeriv_apply, deriv_const_sub]
    field_simp
    ring
  rw [proximity_congr_codiscreteWithin hcongr hr]
  have hwg : MeromorphicOn ((fun _ ↦ w) * g⁻¹) (sphere 0 |r|) := (MeromorphicOn.const w).mul hg.inv
  have h₀ := ((MeromorphicOn.const w).fun_sub hg).logDeriv.proximity_mul_top_le
    ((MeromorphicOn.const 1).sub hwg)
  have h₁ := hwg.neg.proximity_add_top_le (MeromorphicOn.const (1 : ℂ))
  have h₂ := (MeromorphicOn.const w).proximity_mul_top_le hg.inv
  rw [TauCeti.proximity_neg_top, neg_add_eq_sub] at h₁
  simp only [proximity_const, norm_one, posLog_one, add_zero] at h₁ h₂
  linarith

namespace AnalyticOnNhd

variable {g : ℂ → ℂ} {r R : ℝ}

/-- **The zero-free logarithmic derivative estimate, central form.** If `g` is analytic and
zero-free on a neighbourhood of `closedBall 0 R` with `‖g 0‖ = 1`, then for `|r| < R` the proximity
function of `logDeriv g = deriv g / g` satisfies
`m(r, g'/g) ≤ log⁺ (4 R m(R, g) / (R ^ 2 - r ^ 2)) + exp (-1)`. The bound stays finite at `r = 0`.
-/
theorem proximity_logDeriv_top_le_sq_sub_sq (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hn : ∀ w ∈ closedBall 0 R, g w ≠ 0) (h0 : ‖g 0‖ = 1) (hrR : |r| < R) :
    proximity (logDeriv g) ⊤ r ≤
      log⁺ (4 * R * proximity g ⊤ R / (R ^ 2 - r ^ 2)) + Real.exp (-1) := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hrR
  -- The mean of `‖g'/g‖` over `sphere 0 r` is at most `2 R / (R ^ 2 - r ^ 2) * 2 m(R, g)`.
  have hmean : circleAverage (fun z ↦ ‖logDeriv g z‖) 0 r ≤
      4 * R * proximity g ⊤ R / (R ^ 2 - r ^ 2) := by
    have hg' : AnalyticOnNhd ℂ g (closedBall 0 |R|) := by rwa [abs_of_pos hR]
    have hn' : ∀ u ∈ closedBall (0 : ℂ) |R|, g u ≠ 0 := by rwa [abs_of_pos hR]
    have habs := hg'.circleAverage_abs_log_norm_of_ne_zero hn'
    rw [h0, Real.log_one, sub_zero] at habs
    calc circleAverage (fun z ↦ ‖logDeriv g z‖) 0 r
        ≤ 2 * R / (R ^ 2 - r ^ 2) * circleAverage (fun w ↦ |Real.log ‖g w‖|) 0 R :=
          hg.circleAverage_norm_logDeriv_le hn hrR
      _ = 4 * R * proximity g ⊤ R / (R ^ 2 - r ^ 2) := by
          rw [habs, proximity_top]
          ring
  have hnonneg : 0 ≤ circleAverage (fun z ↦ ‖logDeriv g z‖) 0 r :=
    circleAverage_nonneg_of_nonneg fun _ _ ↦ norm_nonneg _
  have hsub : sphere (0 : ℂ) |r| ⊆ closedBall 0 R :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)
  rw [proximity_top]
  refine (((hg.mono hsub).circleIntegrable_norm_logDeriv fun w hw ↦ hn w (hsub hw))
    |>.circleAverage_posLog_le_posLog_circleAverage_add fun _ _ ↦ norm_nonneg _).trans ?_
  gcongr
  linarith

/-- **The zero-free logarithmic derivative estimate.** If `g` is analytic and zero-free on a
neighbourhood of `closedBall 0 R` with `‖g 0‖ = 1` (for instance `g 0 = 1`), then for `0 < r < R`
the proximity function of `logDeriv g = deriv g / g` satisfies
`m(r, g'/g) ≤ log⁺ ((m(R, g) / r) * R / (R - r)) + log 2 + exp (-1)`. -/
theorem proximity_logDeriv_top_le (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hn : ∀ w ∈ closedBall 0 R, g w ≠ 0) (h0 : ‖g 0‖ = 1) (hr : 0 < r) (hrR : r < R) :
    proximity (logDeriv g) ⊤ r ≤
      log⁺ (proximity g ⊤ R / r * R / (R - r)) + Real.log 2 + Real.exp (-1) := by
  have hR : 0 < R := hr.trans hrR
  have hRr : 0 < R - r := sub_pos.2 hrR
  have hm : 0 ≤ proximity g ⊤ R := proximity_nonneg R
  -- The central form is at most twice `(m(R, g) / r) * R / (R - r)`, since `2 r ≤ R + r`.
  have hcmp : 4 * R * proximity g ⊤ R / (R ^ 2 - r ^ 2) ≤
      2 * (proximity g ⊤ R / r * R / (R - r)) := by
    rw [sq_sub_sq R r, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hm hR.le) hRr.le]
  have hnonneg : 0 ≤ 4 * R * proximity g ⊤ R / (R ^ 2 - r ^ 2) := by
    rw [sq_sub_sq R r]
    positivity
  have hlog := (posLog_le_posLog (by linarith) hcmp).trans posLog_mul
  rw [posLog_eq_log (x := 2) (by norm_num)] at hlog
  linarith [hg.proximity_logDeriv_top_le_sq_sub_sq hn h0 ((abs_of_pos hr).trans_lt hrR)]

/-- **The logarithmic derivative estimate for an omitted value.** If `g` is analytic on a
neighbourhood of `closedBall 0 R` and omits there a value `w` at distance `1` from `g 0`, then for
`|r| < R` the proximity function of `logDeriv (w - g) = g' / (g - w)` is bounded by the logarithm
of the proximity function of `g` itself on the larger circle. -/
theorem proximity_logDeriv_const_sub_top_le (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) {w : ℂ}
    (hw : ∀ z ∈ closedBall 0 R, g z ≠ w) (h0 : ‖w - g 0‖ = 1) (hrR : |r| < R) :
    proximity (logDeriv fun z ↦ w - g z) ⊤ r ≤
      log⁺ (4 * (proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) / (R - |r|)) + Real.exp (-1) := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hrR
  have : 0 < R - |r| := sub_pos.2 hrR
  have hsub : MeromorphicOn g (sphere 0 |R|) := by
    rw [abs_of_pos hR]
    exact (hg.mono sphere_subset_closedBall).meromorphicOn
  have hm : proximity (fun z ↦ w - g z) ⊤ R ≤ proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2 := by
    have h := (abs_le.1 (hsub.abs_proximity_sub_const_sub_proximity_top_le w)).2
    rw [← TauCeti.proximity_neg_top] at h
    have hneg : (-fun z ↦ g z - w) = fun z ↦ w - g z := by
      ext z
      simp
    rw [hneg] at h
    linarith
  have hm₀ : 0 ≤ proximity (fun z ↦ w - g z) ⊤ R := proximity_nonneg R
  refine ((analyticOnNhd_const.fun_sub hg).proximity_logDeriv_top_le_sq_sub_sq
    (fun z hz ↦ sub_ne_zero.2 (hw z hz).symm) h0 hrR).trans ?_
  rw [← sq_abs r, sq_sub_sq R]
  gcongr ?_ + _
  refine posLog_le_posLog ((neg_nonpos.2 zero_le_one).trans (by positivity)) ?_
  calc 4 * R * proximity (fun z ↦ w - g z) ⊤ R / ((R + |r|) * (R - |r|))
      = R / (R + |r|) * (4 * proximity (fun z ↦ w - g z) ⊤ R / (R - |r|)) := by
        field_simp
    _ ≤ 4 * proximity (fun z ↦ w - g z) ⊤ R / (R - |r|) :=
        mul_le_of_le_one_left (by positivity)
          (div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg r)) (by positivity))
    _ ≤ 4 * (proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) / (R - |r|) := by gcongr

/-- **Comparing `g / g'` with `g`.** Let `g` be analytic on a neighbourhood of `closedBall 0 |r|`
with `g' 0 ≠ 0`. For every `w`, the proximity function of `g / g'` is at most that of `g`, up to the
proximity function of the logarithmic derivative of `w - g` and explicit constants. In the
applications `g` omits `w`, so that `AnalyticOnNhd.proximity_logDeriv_const_sub_top_le` bounds the
logarithmic derivative.

No counting functions enter: the zeros of `g'` only help, by Jensen's inequality for `log ‖g'‖`. -/
theorem proximity_div_deriv_top_le (hg : AnalyticOnNhd ℂ g (closedBall 0 |r|)) (hr : r ≠ 0)
    (h0 : deriv g 0 ≠ 0) (w : ℂ) :
    proximity (g / deriv g) ⊤ r ≤
      proximity g ⊤ r + proximity (logDeriv fun z ↦ w - g z) ⊤ r + log⁺ ‖w‖ + Real.log 2 -
        Real.log ‖deriv g 0‖ := by
  have hg' : AnalyticOnNhd ℂ (deriv g) (closedBall 0 |r|) := hg.deriv
  have hsub : sphere (0 : ℂ) |r| ⊆ closedBall 0 |r| := sphere_subset_closedBall
  have h0mem : (0 : ℂ) ∈ closedBall 0 |r| := mem_closedBall_self (abs_nonneg r)
  have hgm : MeromorphicOn g (sphere 0 |r|) := (hg.mono hsub).meromorphicOn
  have hg'm : MeromorphicOn (deriv g) (sphere 0 |r|) := (hg'.mono hsub).meromorphicOn
  -- `g` and `g'` have only isolated zeros on the circle
  have hconn := (convex_closedBall (0 : ℂ) |r|).isPreconnected
  have hd := (hg 0 h0mem).differentiableAt.hasDerivAt
  have hgne : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), g z ≠ 0 :=
    (hg.meromorphicOn.eventually_codiscreteWithin_ne_zero_of_isPreconnected hconn h0mem
      (hd.eventually_ne h0)).filter_mono (codiscreteWithin_mono hsub)
  have hg'ne : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), deriv g z ≠ 0 :=
    codiscreteWithin_mono hsub
      (hg'.preimage_zero_mem_codiscreteWithin h0 h0mem ⟨⟨0, h0mem⟩, hconn⟩)
  -- the mean of `log ‖g / g'‖` is controlled by Jensen's inequality for `g'`
  have hmean : circleAverage (Real.log ‖(g / deriv g) ·‖) 0 r ≤
      proximity g ⊤ r - proximity g⁻¹ ⊤ r - Real.log ‖deriv g 0‖ := by
    rw [hgm.proximity_top_sub_proximity_inv_top_eq_circleAverage]
    have hcongr : (fun z ↦ Real.log ‖(g / deriv g) z‖) =ᶠ[codiscreteWithin (sphere 0 |r|)]
        (fun z ↦ Real.log ‖g z‖) - fun z ↦ Real.log ‖deriv g z‖ := by
      filter_upwards [hgne, hg'ne] with z hz hz'
      simp [Real.log_div (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hz')]
    rw [circleAverage_congr_codiscreteWithin hcongr hr,
      circleAverage_sub hgm.circleIntegrable_log_norm hg'm.circleIntegrable_log_norm]
    exact sub_le_sub_left (hg'.log_norm_le_circleAverage_log_norm h0) _
  have hinv := hgm.proximity_logDeriv_top_le_add hr w
  have hlog : logDeriv g = (g / deriv g)⁻¹ := by
    ext z
    simp [logDeriv_apply]
  rw [hlog] at hinv
  have := (hgm.div hg'm).proximity_top_sub_proximity_inv_top_eq_circleAverage
  linarith

end AnalyticOnNhd
