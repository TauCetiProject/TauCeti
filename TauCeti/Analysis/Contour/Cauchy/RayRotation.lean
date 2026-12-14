/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Complex.Ray
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Rotating the ray of integration

Let `f` be complex differentiable at every point `r e^{iy}` with `r > 0` and `y` between `0`
and `α`, and suppose that `‖f(r e^{iy})‖ ≤ g(r)` there, for a function `g` integrable on
`(0, ∞)`. Then the integrals of `f` along the rays from `0` in the directions `1` and `e^{iα}`
agree:

`∫₀^∞ f(r) dr = e^{iα} ∫₀^∞ f(r e^{iα}) dr`.

No restriction on `α` is needed: the hypotheses are about the points `r e^{iy}`, and the proof
works in logarithmic coordinates `t = e^w`, where the sector between the rays becomes the strip
`0 ≤ Im w ≤ α` (or `α ≤ Im w ≤ 0`). Cauchy's theorem for rectangles
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) is applied to `w ↦ e^w f(e^w)`
on `[a, b] × [0, α]`; the horizontal sides are the two ray integrals after the substitution
`r = e^s` (`integral_comp_exp`), and the vertical sides are bounded by `|α| e^a g(e^a)` and
`|α| e^b g(e^b)`. Since `s ↦ e^s g(e^s)` is integrable on `ℝ`, these bounds are frequently small
as `a → -∞` and `b → ∞`, which is all the limit needs; no decay of `g` beyond its integrability
is assumed.

This is the contour rotation used with Watson's lemma for Laplace integrals (DLMF §2.4(i)).

## Main results

* `Complex.integral_Ioi_eq_exp_smul_integral_Ioi_rotate`: the rotation formula.

The proof is adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
file `DLMFMathlib/Analysis/Complex/RotateRay.lean` (`integral_Ioi_eq_exp_mul_integral_Ioi_rotate`,
with explicit bounds at `0` and at `∞` in place of the integrable majorant).

## References

* NIST Digital Library of Mathematical Functions, §2.4(i), <https://dlmf.nist.gov/2.4.i>.
-/

public section

noncomputable section

open MeasureTheory Set Filter

open scoped Interval Topology

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral along the horizontal line `Im w = y` of `w ↦ e^w f(e^w)` is the integral of `f`
along the ray of direction `e^{iy}`, times `e^{iy}`. -/
private theorem integrable_and_integral_line {f : ℂ → E} {y : ℝ}
    (hf : IntegrableOn (fun r : ℝ => f (r * exp (y * I))) (Ioi 0)) :
    Integrable (fun s : ℝ => exp (s + y * I) • f (exp (s + y * I))) ∧
      ∫ s : ℝ, exp (s + y * I) • f (exp (s + y * I)) =
        exp (y * I) • ∫ r in Ioi (0 : ℝ), f (r * exp (y * I)) := by
  have hfun : (fun s : ℝ => exp (s + y * I) • f (exp (s + y * I))) =
      fun s : ℝ => Real.exp s • (exp (y * I) • f (Real.exp s * exp (y * I))) := by
    funext s
    rw [← coe_smul, smul_smul, ofReal_exp, ← exp_add]
  rw [hfun, integral_comp_exp (fun r : ℝ => exp (y * I) • f (r * exp (y * I))), integral_smul]
  exact ⟨(integrable_comp_exp _).2 (hf.smul (exp (y * I))), rfl⟩

/-- Cauchy's theorem on the rectangle `[a, b] × [0, α]` for `w ↦ e^w f(e^w)`: the difference of
the integrals along its horizontal sides is bounded by `|α| (e^a g(e^a) + e^b g(e^b))`, the bound
for its vertical sides. -/
private theorem norm_sub_intervalIntegral_le {f : ℂ → E} {g : ℝ → ℝ} {α : ℝ}
    (hd : ∀ r : ℝ, 0 < r → ∀ y ∈ [[0, α]], DifferentiableAt ℂ f (r * exp (y * I)))
    (hfg : ∀ r : ℝ, 0 < r → ∀ y ∈ [[0, α]], ‖f (r * exp (y * I))‖ ≤ g r) (a b : ℝ) :
    ‖(∫ s in a..b, exp s • f (exp s)) - ∫ s in a..b, exp (s + α * I) • f (exp (s + α * I))‖ ≤
      |α| * (Real.exp a * g (Real.exp a) + Real.exp b * g (Real.exp b)) := by
  set G : ℂ → E := fun w => exp w • f (exp w)
  have hexp (w : ℂ) : exp w = (Real.exp w.re : ℂ) * exp (w.im * I) := by
    conv_lhs => rw [← re_add_im w]
    rw [exp_add, ofReal_exp]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn G (a : ℂ) (b + α * I)
    fun w hw => by
      have him : w.im ∈ [[0, α]] := by simpa using (mem_reProdIm.mp hw).2
      have hfd := hd _ (Real.exp_pos w.re) w.im him
      rw [← hexp] at hfd
      exact (differentiableAt_exp.smul (hfd.comp w differentiableAt_exp)).differentiableWithinAt
  simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, ofReal_zero, zero_mul] at h
  have hv (c : ℝ) :
      ‖I • ∫ y in (0 : ℝ)..α, G (c + y * I)‖ ≤ |α| * (Real.exp c * g (Real.exp c)) := by
    rw [norm_smul, norm_I, one_mul, mul_comm]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := α)
      (C := Real.exp c * g (Real.exp c)) (f := fun y : ℝ => G (c + y * I)) fun y hy => by
        simp only [G]
        rw [norm_smul, norm_exp, hexp]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
          add_zero, add_im, mul_im, zero_add]
        exact mul_le_mul_of_nonneg_left (hfg _ (Real.exp_pos c) y (uIoc_subset_uIcc hy))
          (Real.exp_pos c).le
    rwa [sub_zero] at h
  have hrect : (∫ s in a..b, G s) - (∫ s in a..b, G (s + α * I)) =
      -(I • ∫ y in (0 : ℝ)..α, G (b + y * I)) + I • ∫ y in (0 : ℝ)..α, G (a + y * I) := by
    linear_combination (norm := module) h
  simp only [G] at hrect hv
  rw [hrect, mul_add, add_comm (|α| * _)]
  exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (hv b)) (hv a))

/-- **Rotation of the ray of integration.** If `f` is complex differentiable at every point
`r e^{iy}` with `r > 0` and `y` between `0` and `α`, and `‖f(r e^{iy})‖ ≤ g(r)` there for a
function `g` integrable on `(0, ∞)`, then `∫₀^∞ f(r) dr = e^{iα} ∫₀^∞ f(r e^{iα}) dr`. -/
theorem integral_Ioi_eq_exp_smul_integral_Ioi_rotate {f : ℂ → E} {g : ℝ → ℝ} {α : ℝ}
    (hd : ∀ r : ℝ, 0 < r → ∀ y ∈ [[0, α]], DifferentiableAt ℂ f (r * exp (y * I)))
    (hfg : ∀ r : ℝ, 0 < r → ∀ y ∈ [[0, α]], ‖f (r * exp (y * I))‖ ≤ g r)
    (hg : IntegrableOn g (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r = exp (α * I) • ∫ r in Ioi (0 : ℝ), f (r * exp (α * I)) := by
  -- integrability along each ray of the sector
  have hray (y : ℝ) (hy : y ∈ [[0, α]]) :
      IntegrableOn (fun r : ℝ => f (r * exp (y * I))) (Ioi 0) := by
    exact hg.mono' (ContinuousOn.aestronglyMeasurable
      (continuousOn_ray_of_continuousAt fun r hr => (hd r hr y hy).continuousAt) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => hfg r hr y hy)
  obtain ⟨hi0, hI0⟩ := integrable_and_integral_line (hray 0 left_mem_uIcc)
  obtain ⟨hiα, hIα⟩ := integrable_and_integral_line (hray α right_mem_uIcc)
  simp only [ofReal_zero, zero_mul, exp_zero, mul_one, one_smul, add_zero] at hi0 hI0
  rw [← hI0, ← hIα, ← sub_eq_zero, ← norm_eq_zero]
  -- the horizontal sides converge to the ray integrals, in logarithmic coordinates
  set D := (∫ s : ℝ, exp s • f (exp s)) - ∫ s : ℝ, exp (s + α * I) • f (exp (s + α * I))
  have hlim := (intervalIntegral_tendsto_integral hi0 tendsto_fst tendsto_snd).sub
    (intervalIntegral_tendsto_integral hiα tendsto_fst tendsto_snd) (l := atBot ×ˢ atTop)
  -- the vertical sides are frequently small, since `s ↦ e^s g(e^s)` is integrable on `ℝ`
  have hk : Integrable (fun s : ℝ => Real.exp s * g (Real.exp s)) := (integrable_comp_exp g).2 hg
  have htop (η : ℝ) (hη : 0 < η) (k : ℝ → ℝ) (hk : Integrable k) : ∃ᶠ s in atTop, k s < η := by
    by_contra h
    refine TauCeti.MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm hη 0 ?_
      hk.integrableOn
    filter_upwards [not_frequently.mp h] with s hs
    exact (not_lt.mp hs).trans (Real.le_norm_self _)
  by_contra hD
  set η := ‖D‖ / (2 * (1 + 2 * |α|))
  have hη : 0 < η := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD)) (by positivity)
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hlim η hη)
  obtain ⟨a, ha, haA⟩ :=
    ((tendsto_neg_atTop_atBot.frequently (p := fun s => Real.exp s * g (Real.exp s) < η)
      (htop η hη _ hk.comp_neg)).and_eventually hA).exists
  obtain ⟨b, hb, hbB⟩ := ((htop η hη _ hk).and_eventually hB).exists
  have h1 := hAB haA hbB
  rw [dist_comm, dist_eq_norm] at h1
  have h2 := norm_sub_intervalIntegral_le hd hfg a b
  have h3 := norm_le_norm_sub_add D ((∫ s in a..b, exp s • f (exp s)) -
    ∫ s in a..b, exp (s + α * I) • f (exp (s + α * I)))
  have h4 : |α| * (Real.exp a * g (Real.exp a) + Real.exp b * g (Real.exp b)) ≤ |α| * (η + η) :=
    mul_le_mul_of_nonneg_left (add_le_add ha.le hb.le) (abs_nonneg α)
  have h5 : η + |α| * (η + η) = ‖D‖ / 2 := by
    simp only [η]
    field_simp
    ring
  linarith [lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD)]

end Complex
