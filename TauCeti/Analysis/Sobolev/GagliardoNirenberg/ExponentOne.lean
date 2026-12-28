/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.Line

/-!
# The one-step interpolation inequality with the second derivative in `L¹`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`. This file
proves the one-step interpolation inequality

`‖DU‖_q ^ 2 ≤ C ‖U‖_a ‖D²U‖_1`, `2 / q = 1 / a + 1`, `1 ≤ a ≤ ∞`,

for compactly supported `C²` maps `U` from `E` to a real normed space
(`TauCeti.exists_eLpNorm_fderiv_sq_le_mul_eLpNorm_one`). It is the endpoint `b = 1` of the
inequality `‖DU‖_q ^ 2 ≤ C ‖U‖_a ‖D²U‖_b` of
`TauCeti.Analysis.Sobolev.GagliardoNirenberg.MaximalFunction`, whose proof uses the boundedness of
the Hardy–Littlewood maximal function on `L^b` and so needs `b > 1`. It is the step that the
Gagliardo–Nirenberg inequality with an `L^∞` endpoint (`TauCeti.exists_eLpNorm_iteratedFDeriv_le`)
needs at `p = 1`.

## The argument

This is Nirenberg's proof by balanced intervals. Let `u : ℝ → F` be `C²` with compact support and
let `I` be an interval of length `ℓ`. Comparing the values of `u` at a point of the first third and
a point of the last third of `I` gives, on `I`,

`‖u'‖ ≤ 9 ℓ⁻² ∫_I ‖u‖ + ∫_I ‖u''‖`.

Fix `δ > 0` and a left endpoint `s`. If `∫ ‖u‖ ≤ δ² ∫ ‖u''‖` on `[s, s + δ]`, take `ℓ = δ`.
Otherwise, by the intermediate value theorem, there is `ℓ > δ` with `∫ ‖u‖ = ℓ² ∫ ‖u''‖` on
`I = [s, s + ℓ]`, unless `u' = 0` on `[s, ∞)`. In the balanced case Hölder's inequality
`∫_I ‖u‖ ≤ ℓ ^ (1 - 1 / a) ‖u‖_{L^a(I)}` makes the length `ℓ` cancel, with the result

`∫_I ‖u'‖ ^ q ≤ 10 ^ q (‖u‖_{L^a(I)} ∫_I ‖u''‖) ^ (q / 2)`.

In the first case `∫_I ‖u'‖ ^ q` is at most `10 ^ q δ (∫ ‖u''‖) ^ (q - 1) ∫_I ‖u''‖`. Every interval
has length at least `δ`, so finitely many of them cover the support of `u'`. Hölder's inequality for
sums adds up the bounds, since `q / (2 a) + q / 2 = 1`, and `δ → 0` gives the inequality on the
line.

On `E`, the inequality on the line is applied to `t ↦ U (x + t • v)`. Integrating over all lines
parallel to `v` (`TauCeti.exists_measurePreserving_add_smul`) and using Hölder's inequality with the
same exponents bounds the derivative of `U` in the direction `v`, and summing over a basis of `E`
bounds `DU`.

To treat `a < ∞` and `a = ∞` together, the inequality on the line is stated for data `g`, `N` and
`θ = 1 / a` with `∫_I ‖u‖ ≤ N ℓ ^ (1 - θ) (∫_I g) ^ θ` on every interval `I` of length `ℓ`: for
`a < ∞` these are `g = ‖u‖ ^ a` and `N = 1`, and for `a = ∞` they are `g = 0` and `N = ‖U‖_∞`.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section Line

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous function on `[a, b]` is somewhere at most its mean value. -/
private theorem exists_mul_le_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) : ∃ x ∈ Icc a b, (b - a) * f x ≤ ∫ t in a..b, f t := by
  obtain ⟨x, hx, h⟩ := exists_eq_interval_average hab.ne hf.continuousOn
  rw [uIoo_of_le hab.le] at hx
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  rw [h, interval_average_eq, smul_eq_mul, mul_inv_cancel_left₀ (sub_pos.2 hab).ne']

/-- If the derivative of `u` stays within `V` of a vector `c` on an interval of length `ℓ`, then
`‖c‖ ≤ 9 ℓ⁻² ∫ ‖u‖ + V`: compare the values of `u` at a point of the first third and at a point of
the last third where `‖u‖` is at most its mean value there. -/
private theorem norm_le_integral_norm_add {u u' : ℝ → F} (hu : ∀ t, HasDerivAt u (u' t) t)
    {s ℓ V : ℝ} {c : F} (hℓ : 0 < ℓ) (hV : ∀ τ ∈ Icc s (s + ℓ), ‖u' τ - c‖ ≤ V) :
    ‖c‖ ≤ 9 / ℓ ^ 2 * (∫ t in s..s + ℓ, ‖u t‖) + V := by
  have hcont : Continuous fun t ↦ ‖u t‖ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hu t).continuousAt).norm
  have hi (a b : ℝ) : IntervalIntegrable (fun t ↦ ‖u t‖) volume a b := hcont.intervalIntegrable a b
  obtain ⟨x, hx, hxu⟩ := exists_mul_le_intervalIntegral hcont (show s < s + ℓ / 3 by linarith)
  obtain ⟨y, hy, hyu⟩ := exists_mul_le_intervalIntegral hcont
    (show s + 2 * ℓ / 3 < s + ℓ by linarith)
  have hmid : 0 ≤ ∫ t in (s + ℓ / 3)..(s + 2 * ℓ / 3), ‖u t‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  have hsum : (∫ t in s..s + ℓ / 3, ‖u t‖) + (∫ t in (s + ℓ / 3)..(s + 2 * ℓ / 3), ‖u t‖) +
      (∫ t in (s + 2 * ℓ / 3)..(s + ℓ), ‖u t‖) = ∫ t in s..s + ℓ, ‖u t‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hxy : ℓ / 3 ≤ y - x := by linarith [hx.2, hy.1]
  have hmvt : ‖(u y - y • c) - (u x - x • c)‖ ≤ V * ‖y - x‖ :=
    (convex_Icc s (s + ℓ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ u t - t • c) (f' := fun t ↦ u' t - c)
      (fun t _ ↦ by simpa using ((hu t).fun_sub ((hasDerivAt_id t).smul_const c)).hasDerivWithinAt)
      hV ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy.2⟩
  rw [Real.norm_of_nonneg (by linarith)] at hmvt
  have hc : (y - x) * ‖c‖ ≤ ‖u y‖ + ‖u x‖ + V * (y - x) := by
    calc (y - x) * ‖c‖ = ‖(u y - u x) - ((u y - y • c) - (u x - x • c))‖ := by
          rw [← Real.norm_of_nonneg (show 0 ≤ y - x by linarith), ← norm_smul]
          congr 1
          module
      _ ≤ ‖u y - u x‖ + ‖(u y - y • c) - (u x - x • c)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) hmvt
  have hux : ‖u y‖ + ‖u x‖ ≤ 3 / ℓ * ∫ t in s..s + ℓ, ‖u t‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
    linarith
  rw [← sub_le_iff_le_add]
  have h1 : (y - x) * (‖c‖ - V) ≤ 3 / ℓ * ∫ t in s..s + ℓ, ‖u t‖ := by linarith
  have hI : 0 ≤ ∫ t in s..s + ℓ, ‖u t‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  rcases le_total (‖c‖ - V) 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h2 : ℓ / 3 * (‖c‖ - V) ≤ 3 / ℓ * ∫ t in s..s + ℓ, ‖u t‖ :=
      (mul_le_mul_of_nonneg_right hxy h0).trans h1
    calc ‖c‖ - V = 3 / ℓ * (ℓ / 3 * (‖c‖ - V)) := by field_simp
      _ ≤ 3 / ℓ * (3 / ℓ * ∫ t in s..s + ℓ, ‖u t‖) := by gcongr
      _ = _ := by ring

/-- On an interval of length `ℓ`, `‖u'‖ ≤ 9 ℓ⁻² ∫ ‖u‖ + ∫ ‖u''‖`. -/
private theorem norm_deriv_le_integral_add_integral {u u' u'' : ℝ → F}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'')
    {s ℓ c : ℝ} (hℓ : 0 < ℓ) (hcs : c ∈ Icc s (s + ℓ)) :
    ‖u' c‖ ≤ 9 / ℓ ^ 2 * (∫ t in s..s + ℓ, ‖u t‖) + ∫ t in s..s + ℓ, ‖u'' t‖ := by
  have hle (a b : ℝ) (hab : a ≤ b) (ha : s ≤ a) (hb : b ≤ s + ℓ) :
      ‖u' b - u' a‖ ≤ ∫ t in s..s + ℓ, ‖u'' t‖ :=
    (norm_sub_le_integral_of_norm_deriv_le_of_le hab
      (fun t _ ↦ (hu' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hu' t).differentiableAt.differentiableWithinAt)
      (ae_of_all _ fun t _ ↦ by rw [(hu' t).deriv]) (hc.norm.intervalIntegrable _ _)).trans
      (intervalIntegral.integral_mono_interval ha hab hb
        (ae_of_all _ fun _ ↦ norm_nonneg _) (hc.norm.intervalIntegrable _ _))
  refine norm_le_integral_norm_add hu hℓ fun τ hτ ↦ ?_
  rcases le_total c τ with h | h
  · exact hle c τ h hcs.1 hτ.2
  · rw [norm_sub_rev]
    exact hle τ c h hτ.1 hcs.2

/-- If `∫ ‖u‖ ≤ ℓ² ∫ ‖u''‖` on an interval of length `ℓ`, then `∫ ‖u'‖ ^ q ≤ ℓ (10 ∫ ‖u''‖) ^ q`
there. -/
private theorem integral_norm_deriv_rpow_le {u u' u'' : ℝ → F}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'')
    {s ℓ q : ℝ} (hq : 0 ≤ q) (hℓ : 0 < ℓ)
    (hle : ∫ t in s..s + ℓ, ‖u t‖ ≤ ℓ ^ 2 * ∫ t in s..s + ℓ, ‖u'' t‖) :
    ∫ t in s..s + ℓ, ‖u' t‖ ^ q ≤ ℓ * (10 * ∫ t in s..s + ℓ, ‖u'' t‖) ^ q := by
  have hcont : Continuous u' := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
  have hbound (t : ℝ) (ht : t ∈ Icc s (s + ℓ)) :
      ‖u' t‖ ^ q ≤ (10 * ∫ t in s..s + ℓ, ‖u'' t‖) ^ q := by
    refine Real.rpow_le_rpow (norm_nonneg _)
      ((norm_deriv_le_integral_add_integral hu hu' hc hℓ ht).trans ?_) hq
    calc 9 / ℓ ^ 2 * (∫ t in s..s + ℓ, ‖u t‖) + ∫ t in s..s + ℓ, ‖u'' t‖
        ≤ 9 / ℓ ^ 2 * (ℓ ^ 2 * ∫ t in s..s + ℓ, ‖u'' t‖) + ∫ t in s..s + ℓ, ‖u'' t‖ := by gcongr
      _ = _ := by field_simp; ring
  simpa using intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    ((hcont.norm.rpow_const fun _ ↦ Or.inr hq).intervalIntegrable _ _)
    intervalIntegrable_const hbound

/-- The exponent count on a balanced interval: if `ℓ² V ≤ N ℓ ^ (1 - θ) G ^ θ` and
`q (1 + θ) = 2`, then the length `ℓ` disappears from the bound of `ℓ V ^ q`. -/
private theorem mul_rpow_le_of_sq_mul_le {ℓ V N G θ q : ℝ} (hℓ : 0 < ℓ) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hG : 0 ≤ G) (hq : 0 < q) (hqθ : q * (1 + θ) = 2)
    (h : ℓ ^ 2 * V ≤ N * ℓ ^ (1 - θ) * G ^ θ) :
    ℓ * V ^ q ≤ N ^ (q / 2) * (G ^ (θ * q / 2) * V ^ (q / 2)) := by
  have h1 : V ≤ N * ℓ ^ (-(1 + θ)) * G ^ θ := by
    have h2 : ℓ ^ (1 - θ) = ℓ ^ 2 * ℓ ^ (-(1 + θ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hℓ]
      norm_num
      ring_nf
    rw [h2] at h
    refine le_of_mul_le_mul_left (h.trans_eq ?_) (pow_pos hℓ 2)
    ring
  have h3 : V ^ (q / 2) ≤ N ^ (q / 2) * ℓ⁻¹ * G ^ (θ * q / 2) := by
    refine (Real.rpow_le_rpow hV h1 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hN (by positivity),
      ← Real.rpow_mul hℓ.le, ← Real.rpow_mul hG, ← Real.rpow_neg_one,
      show -(1 + θ) * (q / 2) = -1 by linarith, mul_div_assoc]
  calc ℓ * V ^ q = ℓ * (V ^ (q / 2) * V ^ (q / 2)) := by
        rw [← Real.rpow_add' hV (by positivity), add_halves]
    _ ≤ ℓ * (N ^ (q / 2) * ℓ⁻¹ * G ^ (θ * q / 2) * V ^ (q / 2)) := by gcongr
    _ = _ := by field_simp

/-- Hölder's inequality for sums of two terms, with exponents `α + β = 1`. -/
private theorem rpow_mul_rpow_add_le {a₁ a₂ b₁ b₂ α β : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    a₁ ^ α * b₁ ^ β + a₂ ^ α * b₂ ^ β ≤ (a₁ + a₂) ^ α * (b₁ + b₂) ^ β := by
  simpa using Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ (w := ![α, β])
    (a := ![a₁, b₁]) (b := ![a₂, b₂]) (by simp [Fin.forall_fin_two, hα, hβ]) (by simpa using hαβ)
    (by simp [Fin.forall_fin_two, ha₁, hb₁]) (by simp [Fin.forall_fin_two, ha₂, hb₂])

variable {u u' u'' : ℝ → F} {g : ℝ → ℝ} {q θ N M : ℝ}

/-- If `ℓ² ∫ ‖u''‖ ≤ ∫ ‖u‖` on `[s, s + ℓ]` for all large `ℓ`, and `u` is integrable, then
`u' = 0` on `[s, ∞)`. -/
private theorem deriv_eq_zero_of_forall_sq_mul_le (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'') (hui : Integrable fun t ↦ ‖u t‖)
    {s δ : ℝ} (h : ∀ ℓ ≥ δ, ℓ ^ 2 * ∫ t in s..s + ℓ, ‖u'' t‖ ≤ ∫ t in s..s + ℓ, ‖u t‖)
    {c : ℝ} (hsc : s ≤ c) : u' c = 0 := by
  have hlim : Tendsto (fun ℓ : ℝ ↦ 10 * (∫ t, ‖u t‖) / ℓ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop δ, eventually_ge_atTop (c - s), eventually_gt_atTop 0]
    with ℓ hδ hcs hℓ
  have hI : ∫ t in s..s + ℓ, ‖u t‖ ≤ ∫ t, ‖u t‖ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hui (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hV : ∫ t in s..s + ℓ, ‖u'' t‖ ≤ (∫ t, ‖u t‖) / ℓ ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (h ℓ hδ).trans hI
  calc ‖u' c‖ ≤ 9 / ℓ ^ 2 * (∫ t in s..s + ℓ, ‖u t‖) + ∫ t in s..s + ℓ, ‖u'' t‖ :=
        norm_deriv_le_integral_add_integral hu hu' hc hℓ ⟨hsc, by linarith⟩
    _ ≤ 9 / ℓ ^ 2 * (∫ t, ‖u t‖) + (∫ t, ‖u t‖) / ℓ ^ 2 := by gcongr
    _ = _ := by ring

/-- **One interval.** Unless `u' = 0` on `[s, ∞)`, there is an interval `[s, s + ℓ]` with `ℓ ≥ δ`
on which either `ℓ = δ` and `∫ ‖u‖ ≤ ℓ² ∫ ‖u''‖`, or `∫ ‖u‖ = ℓ² ∫ ‖u''‖`. The two cases give the
two terms of the bound. -/
private theorem exists_integral_norm_deriv_rpow_le (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'') (hui : Integrable fun t ↦ ‖u t‖)
    (hg0 : ∀ t, 0 ≤ g t) (hN : 0 ≤ N) (hM : 0 ≤ M) (hq : 1 ≤ q) (hqθ : q * (1 + θ) = 2) {s δ : ℝ}
    (hle : ∀ ℓ > 0, ∫ t in s..s + ℓ, ‖u t‖ ≤ N * ℓ ^ (1 - θ) * (∫ t in s..s + ℓ, g t) ^ θ)
    (hMle : ∀ ℓ > 0, (∫ t in s..s + ℓ, ‖u'' t‖) ^ (q - 1) ≤ M) (hδ : 0 < δ)
    (hne : ¬ ∀ c ≥ s, u' c = 0) :
    ∃ ℓ ≥ δ, ∫ t in s..s + ℓ, ‖u' t‖ ^ q ≤ 10 ^ q * (N ^ (q / 2) *
      ((∫ t in s..s + ℓ, g t) ^ (θ * q / 2) * (∫ t in s..s + ℓ, ‖u'' t‖) ^ (q / 2)) +
        δ * M * ∫ t in s..s + ℓ, ‖u'' t‖) := by
  have hnn {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 ≤ ∫ t in s..s + ℓ, f t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hf t
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu t).continuousAt
  set h : ℝ → ℝ := fun ℓ ↦ ℓ ^ 2 * (∫ t in s..s + ℓ, ‖u'' t‖) - ∫ t in s..s + ℓ, ‖u t‖
  rcases le_or_gt 0 (h δ) with h0 | h0
  · refine ⟨δ, le_rfl, (integral_norm_deriv_rpow_le hu hu' hc (by linarith) hδ
      (sub_nonneg.1 h0)).trans ?_⟩
    have hV := hnn (fun t ↦ norm_nonneg (u'' t)) hδ
    have hG := hnn hg0 hδ
    set V := ∫ t in s..s + δ, ‖u'' t‖
    have hVq : V ^ q ≤ M * V := by
      rw [← sub_add_cancel q 1, Real.rpow_add' hV (by linarith), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (hMle δ hδ) hV
    rw [Real.mul_rpow (by norm_num) hV]
    rw [mul_left_comm, mul_assoc δ]
    gcongr
    exact (mul_le_mul_of_nonneg_left hVq hδ.le).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨ℓ₁, hℓ₁, h1⟩ : ∃ ℓ₁ ≥ δ, 0 ≤ h ℓ₁ := by
    by_contra! hcon
    exact hne fun c hsc ↦ deriv_eq_zero_of_forall_sq_mul_le hu hu' hc hui
      (fun ℓ hℓ ↦ (sub_neg.1 (hcon ℓ hℓ)).le) hsc
  have hprim {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun ℓ ↦ ∫ t in s..s + ℓ, f t :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) s).comp
      (by fun_prop)
  have hcont : Continuous h := ((continuous_pow 2).mul (hprim hc.norm)).sub (hprim hcu.norm)
  obtain ⟨ℓ, hℓ, hℓ0⟩ := intermediate_value_Icc hℓ₁ hcont.continuousOn ⟨h0.le, h1⟩
  have hpos : 0 < ℓ := hδ.trans_le hℓ.1
  have heq : ℓ ^ 2 * (∫ t in s..s + ℓ, ‖u'' t‖) = ∫ t in s..s + ℓ, ‖u t‖ := sub_eq_zero.1 hℓ0
  refine ⟨ℓ, hℓ.1, (integral_norm_deriv_rpow_le hu hu' hc (by linarith) hpos heq.ge).trans ?_⟩
  have hV := hnn (fun t ↦ norm_nonneg (u'' t)) hpos
  rw [Real.mul_rpow (by norm_num) hV, mul_left_comm]
  gcongr
  exact (mul_rpow_le_of_sq_mul_le hpos hV hN (hnn hg0 hpos) (by linarith) hqθ
    (heq.trans_le (hle ℓ hpos))).trans (le_add_of_nonneg_right (by positivity))

/-- **Summation over the intervals**, by induction on the number of steps of length `δ` needed to
leave the support of `u'`. -/
private theorem integral_Ioi_norm_deriv_rpow_le (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'') (hui : Integrable fun t ↦ ‖u t‖)
    (hu'q : Integrable fun t ↦ ‖u' t‖ ^ q) (hu''i : Integrable fun t ↦ ‖u'' t‖)
    (hgi : Integrable g) (hg0 : ∀ t, 0 ≤ g t) (hN : 0 ≤ N) (hM : 0 ≤ M) (hq : 1 ≤ q) (hθ : 0 ≤ θ)
    (hqθ : q * (1 + θ) = 2)
    (hle : ∀ s, ∀ ℓ > 0, ∫ t in s..s + ℓ, ‖u t‖ ≤ N * ℓ ^ (1 - θ) * (∫ t in s..s + ℓ, g t) ^ θ)
    (hMle : ∀ s, ∀ ℓ > 0, (∫ t in s..s + ℓ, ‖u'' t‖) ^ (q - 1) ≤ M) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ s, (∀ c ≥ s + m * δ, u' c = 0) → ∫ t in Ioi s, ‖u' t‖ ^ q ≤ 10 ^ q * (N ^ (q / 2) *
      ((∫ t in Ioi s, g t) ^ (θ * q / 2) * (∫ t in Ioi s, ‖u'' t‖) ^ (q / 2)) +
        δ * M * ∫ t in Ioi s, ‖u'' t‖) := by
  have hnn {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (s : ℝ) : 0 ≤ ∫ t in Ioi s, f t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hf t
  have hzero (s : ℝ) (hs : ∀ c ≥ s, u' c = 0) : ∫ t in Ioi s, ‖u' t‖ ^ q ≤ 10 ^ q * (N ^ (q / 2) *
      ((∫ t in Ioi s, g t) ^ (θ * q / 2) * (∫ t in Ioi s, ‖u'' t‖) ^ (q / 2)) +
        δ * M * ∫ t in Ioi s, ‖u'' t‖) := by
    have := hnn hg0 s
    have := hnn (fun t ↦ norm_nonneg (u'' t)) s
    rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [hs t (le_of_lt ht), norm_zero, Real.zero_rpow (by linarith)]]
    positivity
  induction m with
  | zero => exact fun s hs ↦ hzero s (by simpa using hs)
  | succ m ih =>
    intro s hs
    by_cases hall : ∀ c ≥ s, u' c = 0
    · exact hzero s hall
    obtain ⟨ℓ, hℓ, hstep⟩ := exists_integral_norm_deriv_rpow_le hu hu' hc hui hg0 hN hM hq hqθ
      (hle s) (hMle s) hδ hall
    have htail := ih (s + ℓ) fun c hc ↦ hs c (by push_cast; linarith)
    have hsplit {f : ℝ → ℝ} (hf : Integrable f) :
        ∫ t in Ioi s, f t = (∫ t in s..s + ℓ, f t) + ∫ t in Ioi (s + ℓ), f t :=
      (intervalIntegral.integral_interval_add_Ioi hf.integrableOn hf.integrableOn).symm
    have hI {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ ∫ t in s..s + ℓ, f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hf t
    have hholder := rpow_mul_rpow_add_le (hI hg0) (hnn hg0 (s + ℓ))
      (hI fun t ↦ norm_nonneg (u'' t)) (hnn (fun t ↦ norm_nonneg (u'' t)) (s + ℓ))
      (show 0 ≤ θ * q / 2 by positivity) (show 0 ≤ q / 2 by positivity) (by linarith)
    rw [hsplit hu'q, hsplit hgi, hsplit hu''i]
    refine (add_le_add hstep htail).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hN (q / 2))
    linarith

/-- **The one-step inequality on the line.** Let `u` be `C²` with compact support and derivatives
`u'` and `u''`, let `0 ≤ θ`, `1 ≤ q` with `q (1 + θ) = 2`, and suppose that
`∫ ‖u‖ ≤ N ℓ ^ (1 - θ) (∫ g) ^ θ` on every interval of length `ℓ`. Then
`∫ ‖u'‖ ^ q ≤ 10 ^ q N ^ (q / 2) (∫ g) ^ (θ q / 2) (∫ ‖u''‖) ^ (q / 2)`. -/
private theorem integral_norm_deriv_rpow_le_of_forall_interval (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'') (hcs : HasCompactSupport u)
    (hgi : Integrable g) (hg0 : ∀ t, 0 ≤ g t) (hN : 0 ≤ N) (hq : 1 ≤ q) (hθ : 0 ≤ θ)
    (hqθ : q * (1 + θ) = 2)
    (hle : ∀ s, ∀ ℓ > 0, ∫ t in s..s + ℓ, ‖u t‖ ≤ N * ℓ ^ (1 - θ) * (∫ t in s..s + ℓ, g t) ^ θ) :
    ∫ t, ‖u' t‖ ^ q ≤ 10 ^ q * (N ^ (q / 2) *
      ((∫ t, g t) ^ (θ * q / 2) * (∫ t, ‖u'' t‖) ^ (q / 2))) := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu t).continuousAt
  have hcu' : Continuous u' := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
  have hcs' : HasCompactSupport u' := (funext fun t ↦ (hu t).deriv : deriv u = u') ▸ hcs.deriv
  have hcs'' : HasCompactSupport u'' := (funext fun t ↦ (hu' t).deriv : deriv u' = u'') ▸ hcs'.deriv
  have hui : Integrable fun t ↦ ‖u t‖ := (hcu.integrable_of_hasCompactSupport hcs).norm
  have hu''i : Integrable fun t ↦ ‖u'' t‖ := (hc.integrable_of_hasCompactSupport hcs'').norm
  have hu'q : Integrable fun t ↦ ‖u' t‖ ^ q :=
    (hcu'.norm.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (hcs'.norm.comp_left (g := fun x : ℝ ↦ x ^ q) (Real.zero_rpow (by linarith)))
  obtain ⟨R, hR⟩ := hcs'.isBounded.subset_closedBall 0
  have hout (c : ℝ) (hcR : R < |c|) : u' c = 0 := by
    by_contra hne
    exact hcR.not_ge (by simpa using hR (subset_tsupport _ hne))
  set B := ∫ t, ‖u'' t‖
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  have hle_all {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ t, 0 ≤ f t) (s : ℝ) :
      ∫ t in Ioi s, f t ≤ ∫ t, f t := setIntegral_le_integral hf (ae_of_all _ hf0)
  have hMle (s ℓ : ℝ) (hℓ : ℓ > 0) : (∫ t in s..s + ℓ, ‖u'' t‖) ^ (q - 1) ≤ B ^ (q - 1) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _)
      (setIntegral_le_integral hu''i (ae_of_all _ fun _ ↦ norm_nonneg _)) (by linarith)
  set s : ℝ := -(|R| + 1)
  have hs : ∫ t in Ioi s, ‖u' t‖ ^ q = ∫ t, ‖u' t‖ ^ q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have ht' : t ≤ -(|R| + 1) := not_lt.1 ht
      rw [hout t (by rw [abs_of_nonpos (by linarith [abs_nonneg R])]; linarith [le_abs_self R]),
        norm_zero, Real.zero_rpow (by linarith)]
  have hG : 0 ≤ ∫ t in Ioi s, g t := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hg0 t
  have : 0 ≤ ∫ t in Ioi s, ‖u'' t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have key (δ : ℝ) (hδ : 0 < δ) : ∫ t, ‖u' t‖ ^ q ≤ 10 ^ q * (N ^ (q / 2) *
      ((∫ t, g t) ^ (θ * q / 2) * B ^ (q / 2)) + δ * B ^ (q - 1) * B) := by
    obtain ⟨m, hm⟩ := exists_nat_ge ((2 * (|R| + 1)) / δ)
    rw [div_le_iff₀ hδ] at hm
    rw [← hs]
    refine (integral_Ioi_norm_deriv_rpow_le hu hu' hc hui hu'q hu''i hgi hg0 hN
      (Real.rpow_nonneg hB _) hq hθ hqθ hle hMle hδ m s fun c hc ↦ hout c ?_).trans ?_
    · have : -(|R| + 1) + m * δ ≤ c := hc
      exact lt_of_lt_of_le (by linarith [le_abs_self R]) (le_abs_self c)
    · have hG' : 0 ≤ ∫ t, g t := integral_nonneg hg0
      have h1 := hle_all hgi hg0 s
      have h2 := hle_all hu''i (fun _ ↦ norm_nonneg _) s
      gcongr
  have hlim : Tendsto (fun δ : ℝ ↦ 10 ^ q * (N ^ (q / 2) *
      ((∫ t, g t) ^ (θ * q / 2) * B ^ (q / 2)) + δ * B ^ (q - 1) * B)) (𝓝[>] 0)
      (𝓝 (10 ^ q * (N ^ (q / 2) * ((∫ t, g t) ^ (θ * q / 2) * B ^ (q / 2)) +
        0 * B ^ (q - 1) * B))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ ↦ key δ hδ)

/-- `TauCeti.integral_norm_deriv_rpow_le_of_forall_interval` for Lebesgue integrals. -/
private theorem lintegral_enorm_deriv_rpow_le_of_forall_interval
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t) (hc : Continuous u'')
    (hcs : HasCompactSupport u) (hgi : Integrable g) (hg0 : ∀ t, 0 ≤ g t) (hN : 0 ≤ N)
    (hq : 1 ≤ q) (hθ : 0 ≤ θ) (hqθ : q * (1 + θ) = 2)
    (hle : ∀ s, ∀ ℓ > 0, ∫ t in s..s + ℓ, ‖u t‖ ≤ N * ℓ ^ (1 - θ) * (∫ t in s..s + ℓ, g t) ^ θ) :
    ∫⁻ t, ‖u' t‖ₑ ^ q ≤ ENNReal.ofReal (10 ^ q * N ^ (q / 2)) *
      ((∫⁻ t, ENNReal.ofReal (g t)) ^ (θ * q / 2) * (∫⁻ t, ‖u'' t‖ₑ) ^ (q / 2)) := by
  have hcu' : Continuous u' := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
  have hcs' : HasCompactSupport u' := (funext fun t ↦ (hu t).deriv : deriv u = u') ▸ hcs.deriv
  have hcs'' : HasCompactSupport u'' := (funext fun t ↦ (hu' t).deriv : deriv u' = u'') ▸ hcs'.deriv
  have hu'q : Integrable fun t ↦ ‖u' t‖ ^ q :=
    (hcu'.norm.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (hcs'.norm.comp_left (g := fun x : ℝ ↦ x ^ q) (Real.zero_rpow (by linarith)))
  have hG : 0 ≤ ∫ t, g t := integral_nonneg hg0
  have hV : 0 ≤ ∫ t, ‖u'' t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc ∫⁻ t, ‖u' t‖ₑ ^ q = ENNReal.ofReal (∫ t, ‖u' t‖ ^ q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hu'q (ae_of_all _ fun t ↦ by positivity)]
        exact lintegral_congr fun t ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    _ ≤ ENNReal.ofReal (10 ^ q * N ^ (q / 2) *
          ((∫ t, g t) ^ (θ * q / 2) * (∫ t, ‖u'' t‖) ^ (q / 2))) := by
        rw [mul_assoc]
        exact ENNReal.ofReal_le_ofReal
          (integral_norm_deriv_rpow_le_of_forall_interval hu hu' hc hcs hgi hg0 hN hq hθ hqθ hle)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (p := (∫ t, g t) ^ (θ * q / 2)) (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hG (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hV (by positivity),
          ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
          ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs'').norm
            (ae_of_all _ fun _ ↦ norm_nonneg _)]
        simp_rw [ofReal_norm]

end Line

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : E → G} {g : E → ℝ} {q θ N : ℝ}

/-- **Integration over the lines parallel to `v`** of the inequality on the line. -/
private theorem lintegral_enorm_fderiv_apply_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) (hN : 0 ≤ N) (hq : 1 ≤ q) (hθ : 0 ≤ θ) (hqθ : q * (1 + θ) = 2) {v : E}
    (hv : v ≠ 0)
    (hle : ∀ x, ∀ s, ∀ ℓ > 0, ∫ t in s..s + ℓ, ‖U (x + t • v)‖ ≤
      N * ℓ ^ (1 - θ) * (∫ t in s..s + ℓ, g (x + t • v)) ^ θ) :
    ∫⁻ x, ‖fderiv ℝ U x v‖ₑ ^ q ∂μ ≤ ENNReal.ofReal (10 ^ q * N ^ (q / 2)) *
      ((∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ (θ * q / 2) *
        (∫⁻ x, ‖fderiv ℝ (fderiv ℝ U) x v v‖ₑ ∂μ) ^ (q / 2)) := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.2 ⟨v, hv⟩
  obtain ⟨ι, ν, _, hmp⟩ := exists_measurePreserving_add_smul
    (E' := Fin (Module.finrank ℝ E - 1) → ℝ) μ (by rw [Module.finrank_fin_fun]; lia) hv
  have hU1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hD2 : Continuous fun x ↦ fderiv ℝ (fderiv ℝ U) x v v :=
    ((hU1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hline (x : E) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hemb (x : E) : Topology.IsClosedEmbedding fun t : ℝ ↦ x + t • v :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  -- Tonelli's theorem in the coordinates `x = ι y + t • v`.
  have hton {f : E → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f x ∂μ = ∫⁻ y, (∫⁻ t : ℝ, f (ι y + t • v)) ∂ν := by
    rw [← hmp.lintegral_comp hf]
    exact lintegral_prod _ (hf.comp hmp.measurable).aemeasurable
  have hmeas {f : E → ℝ≥0∞} (hf : Measurable f) :
      Measurable fun y ↦ ∫⁻ t : ℝ, f (ι y + t • v) :=
    Measurable.lintegral_prod_right' (hf.comp hmp.measurable)
  have hgm : Measurable fun x ↦ ENNReal.ofReal (g x) := hg.measurable.ennreal_ofReal
  have hm2 : Measurable fun x ↦ ‖fderiv ℝ (fderiv ℝ U) x v v‖ₑ := hD2.eNorm.measurable
  rw [hton (((hU1.continuous.clm_apply continuous_const).eNorm.measurable).pow_const q), hton hgm,
    hton hm2]
  refine (lintegral_mono fun y ↦ lintegral_enorm_deriv_rpow_le_of_forall_interval
    (u := fun t ↦ U (ι y + t • v)) (g := fun t ↦ g (ι y + t • v)) (fun t ↦ ?_) (fun t ↦ ?_)
    (hD2.comp (hemb (ι y)).continuous) (hc.comp_isClosedEmbedding (hemb (ι y)))
    ((hg.comp (hemb (ι y)).continuous).integrable_of_hasCompactSupport
      (hgc.comp_isClosedEmbedding (hemb (ι y)))) (fun t ↦ hg0 _) hN hq hθ hqθ (hle (ι y))).trans ?_
  · exact ((hU.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hline (ι y) t)
  · exact ((((hU1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
      (hline (ι y) t)).clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact ENNReal.lintegral_mul_norm_pow_le (hmeas hgm).aemeasurable (hmeas hm2).aemeasurable
      (by positivity) (by positivity) (by linarith)

/-- **The one-step inequality in the direction `v`**, with the norm of `U` in the abstract form
`N (∫ g) ^ θ`. -/
private theorem eLpNorm_fderiv_apply_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) (hN : 0 ≤ N) (hq : 1 ≤ q) (hθ : 0 ≤ θ) (hqθ : q * (1 + θ) = 2) (v : E)
    (hle : ∀ v x : E, ∀ s, ∀ ℓ > 0, ∫ t in s..s + ℓ, ‖U (x + t • v)‖ ≤
      N * ℓ ^ (1 - θ) * (∫ t in s..s + ℓ, g (x + t • v)) ^ θ) :
    eLpNorm (fun x ↦ fderiv ℝ U x v) (ENNReal.ofReal q) μ ^ 2 ≤ 100 * ‖v‖ₑ ^ 2 *
      (ENNReal.ofReal N * (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ θ) *
        eLpNorm (iteratedFDeriv ℝ 2 U) 1 μ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hq0 : 0 < q := by linarith
  have hD : Continuous fun x ↦ fderiv ℝ U x v :=
    (hU.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have h2 : ∫⁻ x, ‖fderiv ℝ (fderiv ℝ U) x v v‖ₑ ∂μ ≤
      ‖v‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hU.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun x ↦ ?_
    have hn : ‖fderiv ℝ (fderiv ℝ U) x‖ₑ = ‖iteratedFDeriv ℝ 2 U x‖ₑ := by
      rw [← ofReal_norm, norm_fderiv_fderiv, ofReal_norm]
    calc ‖fderiv ℝ (fderiv ℝ U) x v v‖ₑ ≤ ‖fderiv ℝ (fderiv ℝ U) x‖ₑ * ‖v‖ₑ * ‖v‖ₑ :=
          (ContinuousLinearMap.le_opENorm _ _).trans
            (mul_le_mul_left (ContinuousLinearMap.le_opENorm _ _) _)
      _ = _ := by rw [hn]; ring
  have key := ENNReal.rpow_le_rpow (lintegral_enorm_fderiv_apply_rpow_le μ hU hc hg hgc hg0 hN hq hθ
    hqθ hv (hle v)) (show 0 ≤ 2 / q by positivity)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    hD.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    one_div_mul_eq_div]
  refine key.trans ?_
  have hK : ENNReal.ofReal (10 ^ q * N ^ (q / 2)) ^ (2 / q) = 100 * ENNReal.ofReal N := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hN, show q * (2 / q) = (2 : ℕ) by field_simp; norm_num,
      show q / 2 * (2 / q) = 1 by field_simp, Real.rpow_natCast, Real.rpow_one,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hK,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show θ * q / 2 * (2 / q) = θ by field_simp, show q / 2 * (2 / q) = 1 by field_simp,
    ENNReal.rpow_one]
  calc _ ≤ 100 * ENNReal.ofReal N * ((∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ θ *
        (‖v‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) 1 μ)) := by gcongr
    _ = _ := by ring

/-- Hölder's inequality on an interval of length `ℓ`:
`∫ ‖u‖ ≤ ℓ ^ (1 - 1 / α) (∫ ‖u‖ ^ α) ^ (1 / α)`. -/
private theorem intervalIntegral_norm_le_rpow_mul {F : Type*} [NormedAddCommGroup F] {u : ℝ → F}
    (hu : Continuous u) {α : ℝ} (hα : 1 ≤ α) (s : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ t in s..s + ℓ, ‖u t‖ ≤ 1 * ℓ ^ (1 - α⁻¹) * (∫ t in s..s + ℓ, ‖u t‖ ^ α) ^ α⁻¹ := by
  have hα0 : 0 < α := by linarith
  have hαc : Continuous fun t ↦ ‖u t‖ ^ α := hu.norm.rpow_const fun _ ↦ Or.inr hα0.le
  have hI : 0 ≤ ∫ t in s..s + ℓ, ‖u t‖ ^ α :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hαi : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), one_mul, mul_comm,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hI (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hℓ.le (by linarith),
    intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    ofReal_integral_eq_lintegral_ofReal ((hu.norm.intervalIntegrable s (s + ℓ)).1)
      (ae_of_all _ fun _ ↦ norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal ((hαc.intervalIntegrable s (s + ℓ)).1)
      (ae_of_all _ fun _ ↦ by positivity)]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioc s (s + ℓ)))
    (f := fun t ↦ ENNReal.ofReal (‖u t‖ ^ α)) (g := 1) hαc.measurable.ennreal_ofReal.aemeasurable
    aemeasurable_const (inv_nonneg.2 hα0.le) (sub_nonneg.2 hαi) (by ring)
  simpa [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le, ← ENNReal.rpow_mul, hα0.ne']
    using h

/-- The one-step inequality in the direction `v`, with the `L^a` norm of `U`. The two cases
`a < ∞` and `a = ∞` choose the data `g`, `N`, `θ` of `TauCeti.eLpNorm_fderiv_apply_sq_le`. -/
private theorem eLpNorm_fderiv_apply_sq_le_eLpNorm (μ : Measure E) [μ.IsAddHaarMeasure]
    {a s : ℝ≥0∞} (ha : 1 ≤ a) [ENNReal.HolderTriple a 1 s] (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U) (v : E) :
    eLpNorm (fun x ↦ fderiv ℝ U x v) (s * 2) μ ^ 2 ≤
      100 * ‖v‖ₑ ^ 2 * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) 1 μ := by
  have hs := ENNReal.HolderTriple.inv_add_inv_eq_inv a 1 s
  rw [inv_one] at hs
  have hUm : AEStronglyMeasurable U μ := hU.continuous.aestronglyMeasurable
  rcases eq_or_ne a ∞ with rfl | hat
  · obtain rfl : s = 1 := by simpa using hs.symm
    have hfin : eLpNorm U ∞ μ ≠ ∞ := (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
    have hsup (x : E) : ‖U x‖ ≤ (eLpNorm U ∞ μ).toReal := by
      have h : ∀ x, ‖U x‖ₑ ≤ eLpNorm U ∞ μ := by
        rw [eLpNorm_exponent_top hUm]
        exact fun x ↦ (isClosed_le hU.continuous.eNorm continuous_const).closure_subset
          (Measure.dense_of_ae ae_le_eLpNormEssSup x)
      simpa using ENNReal.toReal_mono hfin (h x)
    have h := eLpNorm_fderiv_apply_sq_le (g := 0) (N := (eLpNorm U ∞ μ).toReal) (q := 2) (θ := 0) μ
      hU hc continuous_const .zero (fun _ ↦ le_rfl) ENNReal.toReal_nonneg one_le_two le_rfl
      (by norm_num) v fun v x s ℓ hℓ ↦ by
        have hUl : Continuous fun t : ℝ ↦ U (x + t • v) := hU.continuous.comp (by fun_prop)
        have := intervalIntegral.integral_mono_on (μ := volume) (show s ≤ s + ℓ by linarith)
          (hUl.norm.intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦ hsup (x + t • v)
        simpa [mul_comm] using this
    simpa [ENNReal.ofReal_toReal hfin] using h
  · have hα : 1 ≤ a.toReal := by simpa using ENNReal.toReal_mono hat ha
    have hα0 : 0 < a.toReal := by linarith
    have ha0 : a ≠ 0 := (one_pos.trans_le ha).ne'
    have hq : ENNReal.ofReal (2 / (1 + a.toReal⁻¹)) = s * 2 := by
      rw [← inv_inv s, ← hs, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_inv_of_pos hα0,
        ENNReal.ofReal_toReal hat, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
        add_comm]
    have hαi : a.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
    have h := eLpNorm_fderiv_apply_sq_le (g := fun x ↦ ‖U x‖ ^ a.toReal) (N := 1)
      (q := 2 / (1 + a.toReal⁻¹)) (θ := a.toReal⁻¹) μ hU hc
      (hU.continuous.norm.rpow_const fun _ ↦ Or.inr hα0.le)
      (hc.norm.comp_left (g := fun x : ℝ ↦ x ^ a.toReal) (Real.zero_rpow hα0.ne'))
      (fun _ ↦ by positivity) zero_le_one (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by positivity) (by field_simp) v fun v x s ℓ hℓ ↦
        intervalIntegral_norm_le_rpow_mul (hU.continuous.comp (by fun_prop)) hα s hℓ
    rw [hq] at h
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha0 hat hUm, one_div]
    simpa [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le] using h

/-- **The one-step interpolation inequality with `D²U` in `L¹`.** Let `1 ≤ a ≤ ∞` and
`1 / s = 1 / a + 1`. There is a constant `C`, depending only on `E` and the target space `G`, such
that every compactly supported `C²` map `U` from `E` to `G` satisfies

`‖DU‖_{2 s} ^ 2 ≤ C ‖U‖_a ‖D²U‖_1`.

This is the endpoint `b = 1` of `TauCeti.exists_eLpNorm_fderiv_sq_le`, whose proof by maximal
functions needs `1 < b`. -/
theorem exists_eLpNorm_fderiv_sq_le_mul_eLpNorm_one (μ : Measure E) [μ.IsAddHaarMeasure]
    {a s : ℝ≥0∞} (ha : 1 ≤ a) [ENNReal.HolderTriple a 1 s] :
    ∃ C : ℝ≥0, ∀ U : E → G, ContDiff ℝ 2 U → HasCompactSupport U →
      eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2 ≤
        C * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) 1 μ := by
  have hs1 : 1 ≤ s * 2 := by
    have hs := ENNReal.HolderTriple.inv_add_inv_eq_inv a 1 s
    rw [← ENNReal.inv_le_inv, ENNReal.mul_inv (by simp) (by simp), ← hs, inv_one]
    calc (a⁻¹ + 1) * 2⁻¹ ≤ (1 + 1) * 2⁻¹ := by gcongr; exact ENNReal.inv_le_one.2 ha
      _ = 1 := by rw [one_add_one_eq_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  let b := Module.finBasis ℝ E
  obtain ⟨C, hC, hCb⟩ := b.exists_opNorm_le (F := G)
  refine ⟨C.toNNReal ^ 2 * (Module.finrank ℝ E * ∑ i, 100 * ‖b i‖₊ ^ 2), fun U hU hc ↦ ?_⟩
  have hD (v : E) : Continuous fun x ↦ fderiv ℝ U x v :=
    (hU.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hsum : eLpNorm (fderiv ℝ U) (s * 2) μ ≤
      C.toNNReal * ∑ i, eLpNorm (fun x ↦ fderiv ℝ U x (b i)) (s * 2) μ := by
    calc eLpNorm (fderiv ℝ U) (s * 2) μ
        ≤ eLpNorm (C • ∑ i, fun x ↦ ‖fderiv ℝ U x (b i)‖) (s * 2) μ := by
          refine eLpNorm_mono_real
            (hU.continuous_fderiv two_ne_zero).aestronglyMeasurable fun x ↦ ?_
          simpa using hCb (Finset.sum_nonneg fun i _ ↦ norm_nonneg (fderiv ℝ U x (b i))) fun i ↦
            Finset.single_le_sum (f := fun i ↦ ‖fderiv ℝ U x (b i)‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)
      _ ≤ C.toNNReal * ∑ i, eLpNorm (fun x ↦ ‖fderiv ℝ U x (b i)‖) (s * 2) μ := by
          rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC.le]
          exact mul_le_mul_right (eLpNorm_sum_le hs1) _
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm _ (hD (b i)).aestronglyMeasurable
  have hsq := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ
    (fun i ↦ eLpNorm (fun x ↦ fderiv ℝ U x (b i)) (s * 2) μ) one_le_two
  norm_num at hsq
  calc eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2
      ≤ (C.toNNReal : ℝ≥0∞) ^ 2 * (Module.finrank ℝ E *
          ∑ i, eLpNorm (fun x ↦ fderiv ℝ U x (b i)) (s * 2) μ ^ 2) := by
        refine (pow_le_pow_left hsum 2).trans ?_
        rw [mul_pow]
        gcongr
    _ ≤ (C.toNNReal : ℝ≥0∞) ^ 2 * (Module.finrank ℝ E * ∑ i, 100 * ‖b i‖ₑ ^ 2 * eLpNorm U a μ *
          eLpNorm (iteratedFDeriv ℝ 2 U) 1 μ) := by
        gcongr with i
        exact eLpNorm_fderiv_apply_sq_le_eLpNorm μ ha hU hc (b i)
    _ = _ := by
        simp_rw [← Finset.sum_mul]
        push_cast [eNorm_eq_nnNorm]
        ring

end Space

end TauCeti
