/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Annulus.Cut
import TauCeti.Analysis.MellinTransform.UpperTail

/-!
# Hankel loop integrals

Let `F : ℂ → E` and `s ∈ ℂ`. The loop integral `∫_{-∞}^{(0+)} z ^ s F(z) dz` runs along the lower
side of the negative real axis from `-∞` to `-r`, counterclockwise around the circle `|z| = r`, and
back to `-∞` along the upper side, with `z ^ s` principal on the positive axis and continuous along
the path. The boundary values of the power at `-t` are `e^{∓ i π s} t ^ s` on the lower and the
upper side, so the two rays combine into one, and the loop integral is

`-2 i sin (π s) ∫_r^∞ t ^ s F(-t) dt + ∮_{|z| = r} z ^ s F(z) dz`

with the principal power in both terms. This is `TauCeti.Complex.hankelLoopIntegral s F r`.

The loop integral does not depend on the radius, collapses onto the cut when `Re s > -1`, and is a
circle integral when `s` is an integer. Integration by parts along the loop has no boundary terms.
For an integrand with an elementary logarithmic derivative it gives a recurrence in `s`, which
continues identities from `Re s > -1`, where the collapsed form converges, to every `s`.

## Main definitions

* `TauCeti.Complex.hankelLoopIntegral`: the loop integral at radius `r`.

## Main results

* `TauCeti.Complex.hankelLoopIntegral_eq_add_intervalIntegral`: the loop integral with the circle
  parametrized by the angle `θ ∈ [-π, π]`.
* `TauCeti.Complex.hankelLoopIntegral_add`, `TauCeti.Complex.hankelLoopIntegral_const_smul` and
  `TauCeti.Complex.hankelLoopIntegral_add_one`: linearity in `F`, and the shift of the power by a
  factor `z`.
* `TauCeti.Complex.hankelLoopIntegral_eq_of_le`: independence of the radius.
* `TauCeti.Complex.hankelLoopIntegral_eq_smul_integral_Ioi`: for `Re s > -1` the loop integral is
  `-2 i sin (π s) ∫_0^∞ t ^ s F(-t) dt`.
* `TauCeti.Complex.hankelLoopIntegral_intCast` and `TauCeti.Complex.hankelLoopIntegral_neg_one`:
  integer powers.
* `TauCeti.Complex.hankelLoopIntegral_deriv`: integration by parts.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 2, §1.7,
  pp. 37–38 (the loop for `1 / Γ`).
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §12.22, p. 244.
-/

public section

open Complex Set Metric MeasureTheory Filter Topology
open scoped Real Interval

namespace TauCeti.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Hankel loop integral** `∫_{-∞}^{(0+)} z ^ s F(z) dz` at radius `r > 0`: from `-∞` to `-r`
along the lower side of the negative real axis, counterclockwise around `|z| = r`, and back to `-∞`
along the upper side. The rays carry the boundary values `e^{∓ i π s} t ^ s` of the principal power
and are combined into one integral. -/
noncomputable def hankelLoopIntegral (s : ℂ) (F : ℂ → E) (r : ℝ) : E :=
  (-2 * I * sin (π * s)) • (∫ t in Ioi r, (t : ℂ) ^ s • F (-t)) + ∮ z in C(0, r), z ^ s • F z

/-- The loop integral as a ray integral and a circle integral, both with the principal power. -/
theorem hankelLoopIntegral_def (s : ℂ) (F : ℂ → E) (r : ℝ) :
    hankelLoopIntegral s F r =
      (-2 * I * sin (π * s)) • (∫ t in Ioi r, (t : ℂ) ^ s • F (-t)) +
        ∮ z in C(0, r), z ^ s • F z :=
  (rfl)

/-- For `r > 0`, `e ^ log r = r` and `r ^ s = e ^ (s log r)`, with the real logarithm. -/
private theorem exp_log_eq_and_cpow_eq_exp {r : ℝ} (hr : 0 < r) (s : ℂ) :
    exp (Real.log r) = r ∧ (r : ℂ) ^ s = exp (Real.log r * s) :=
  ⟨by rw [← ofReal_exp, Real.exp_log hr], by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), ofReal_log hr.le]⟩

/-- The factor of the ray integral is the difference `e^{- i π s} - e^{i π s}` of the phases of the
power on the lower and the upper side of the cut. -/
private theorem neg_two_mul_I_mul_sin (s : ℂ) :
    -2 * I * sin (π * s) = exp (-(π * s * I)) - exp (π * s * I) := by
  rw [← neg_mul]
  linear_combination -I * two_sin (π * s) - (exp (-(π * s) * I) - exp (π * s * I)) * I_sq

/-- The loop integral with the circle parametrized by the angle: the power is `r ^ s e^{i s θ}` at
`z = r e^{i θ}`, `θ ∈ [-π, π]`, and its values `r ^ s e^{∓ i π s}` at the ends agree with those on
the rays. -/
theorem hankelLoopIntegral_eq_add_intervalIntegral {r : ℝ} (hr : 0 < r) (s : ℂ) (F : ℂ → E) :
    hankelLoopIntegral s F r =
      (exp (-(π * s * I)) - exp (π * s * I)) • (∫ t in Ioi r, (t : ℂ) ^ s • F (-t)) +
        ∫ θ in -π..π, ((r : ℂ) ^ s * exp (s * θ * I) * (r * exp (θ * I) * I)) •
          F (r * exp (θ * I)) := by
  rw [hankelLoopIntegral, neg_two_mul_I_mul_sin,
    circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr, ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  obtain ⟨hexp, hpow⟩ := exp_log_eq_and_cpow_eq_exp hr s
  simp only [smul_smul]
  rw [exp_add, hexp, hpow, show (1 + s) * (Real.log r + θ * I) =
    Real.log r * s + s * θ * I + (Real.log r + θ * I) by ring, exp_add, exp_add _ (θ * I), hexp,
    exp_add]
  congr 1
  ring

/-- Along the circle `|z| = r`, in the coordinate `z = e ^ (log r + i y)`, the integrand of the loop
integral is continuous. -/
private theorem continuous_exp_smul {r : ℝ} (hr : 0 < r) (s : ℂ) {F : ℂ → E}
    (hF : ContinuousOn F (sphere 0 r)) :
    Continuous fun y : ℝ ↦
      exp ((1 + s) * (Real.log r + y * I)) • F (exp (Real.log r + y * I)) := by
  refine Continuous.smul (by fun_prop) (hF.comp_continuous (by fun_prop) fun y ↦ ?_)
  simp [norm_exp, Real.exp_log hr]

/-! ### Linearity in the integrand -/

/-- The loop integral is additive in the integrand. -/
theorem hankelLoopIntegral_add {r : ℝ} (hr : 0 < r) {s : ℂ} {F G : ℂ → E}
    (hF : ContinuousOn F (sphere 0 r)) (hG : ContinuousOn G (sphere 0 r))
    (hFi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • F (-t)) (Ioi r))
    (hGi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • G (-t)) (Ioi r)) :
    hankelLoopIntegral s (fun z ↦ F z + G z) r =
      hankelLoopIntegral s F r + hankelLoopIntegral s G r := by
  simp only [hankelLoopIntegral, circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr]
  simp only [smul_add]
  rw [integral_add hFi hGi, intervalIntegral.integral_add
    ((continuous_exp_smul hr s hF).intervalIntegrable _ _)
    ((continuous_exp_smul hr s hG).intervalIntegrable _ _)]
  module

/-- Constants factor out of the loop integral. -/
@[simp]
theorem hankelLoopIntegral_const_smul (c s : ℂ) (F : ℂ → E) (r : ℝ) :
    hankelLoopIntegral s (fun z ↦ c • F z) r = c • hankelLoopIntegral s F r := by
  simp only [hankelLoopIntegral, smul_comm _ c, integral_smul, circleIntegral.integral_smul,
    smul_add]

/-- A factor `z` in the integrand raises the power by one. -/
theorem hankelLoopIntegral_add_one {r : ℝ} (hr : 0 < r) (s : ℂ) (F : ℂ → E) :
    hankelLoopIntegral (s + 1) F r = hankelLoopIntegral s (fun z ↦ z • F z) r := by
  have hsin : sin (π * (s + 1)) = -sin (π * s) := by rw [mul_add, mul_one, sin_add_pi]
  have hray : ∫ t in Ioi r, (t : ℂ) ^ (s + 1) • F (-t) =
      -∫ t in Ioi r, (t : ℂ) ^ s • (-t : ℂ) • F (-t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ ?_
    simp only [cpow_add _ _ (ofReal_ne_zero.2 (hr.trans ht).ne'), cpow_one]
    module
  rw [hankelLoopIntegral, hankelLoopIntegral, hsin, hray]
  congr 1
  · module
  · refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    simp only [cpow_add _ _ (ne_of_mem_sphere hz hr.ne'), cpow_one, smul_smul]

/-! ### Independence of the radius and collapse onto the cut -/

/-- **The loop integral does not depend on the radius**: for `0 < r ≤ R` the loops at radii `r` and
`R` give the same integral when `F` is continuous on the closed annulus `r ≤ |z| ≤ R` and
holomorphic on its interior. -/
theorem hankelLoopIntegral_eq_of_le {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {s : ℂ} {F : ℂ → E}
    (hFc : ContinuousOn F (closedBall 0 R \ ball 0 r))
    (hFd : DifferentiableOn ℂ F (ball 0 R \ closedBall 0 r))
    (hFi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • F (-t)) (Ioi r)) :
    hankelLoopIntegral s F r = hankelLoopIntegral s F R := by
  have hcut := circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul hr hrR hFc hFd s
  have hsplit := intervalIntegral.integral_interval_add_Ioi hFi (hFi.mono_set (Ioi_subset_Ioi hrR))
  rw [hankelLoopIntegral, hankelLoopIntegral, ← hsplit]
  linear_combination (norm := module) -hcut

/-- **The loop integral collapsed onto the cut**: for `Re s > -1` and `F` continuous on
`|z| ≤ r` and holomorphic for `0 < |z| < r`, the loop integral is
`-2 i sin (π s) ∫_0^∞ t ^ s F(-t) dt`. -/
theorem hankelLoopIntegral_eq_smul_integral_Ioi {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : -1 < s.re)
    {F : ℂ → E} (hFc : ContinuousOn F (closedBall 0 r))
    (hFd : DifferentiableOn ℂ F (ball 0 r \ {0}))
    (hFi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • F (-t)) (Ioi 0)) :
    hankelLoopIntegral s F r =
      (-2 * I * sin (π * s)) • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ s • F (-t) := by
  rw [hankelLoopIntegral, circleIntegral_cpow_smul_eq_smul_intervalIntegral hr hFc hFd hs,
    ← intervalIntegral.integral_interval_add_Ioi hFi (hFi.mono_set (Ioi_subset_Ioi hr))]
  module

/-! ### Integer powers -/

/-- For an integer power the two rays cancel, and the loop integral is a circle integral. -/
theorem hankelLoopIntegral_intCast (n : ℤ) (F : ℂ → E) (r : ℝ) :
    hankelLoopIntegral n F r = ∮ z in C(0, r), z ^ n • F z := by
  simp [hankelLoopIntegral, mul_comm (π : ℂ), sin_int_mul_pi]

/-- For the power `z⁻¹` the loop integral is `2 π i F(0)`, by Cauchy's formula. -/
theorem hankelLoopIntegral_neg_one [CompleteSpace E] {r : ℝ} (hr : 0 < r) {F : ℂ → E}
    (hF : DiffContOnCl ℂ F (ball 0 r)) :
    hankelLoopIntegral (-1) F r = (2 * π * I) • F 0 := by
  have h := hankelLoopIntegral_intCast (-1) F r
  push_cast at h
  rw [h, ← hF.circleIntegral_sub_inv_smul (mem_ball_self hr)]
  simp

/-! ### Integration by parts -/

/-- The increment of `z ^ s F(z)` along the circle from the lower to the upper side of the cut, as
the sum of the circle integrals of `z ^ s F'(z)` and `s z ^ (s - 1) F(z)`. -/
private theorem circleIntegral_cpow_smul_deriv_add [CompleteSpace E] {r : ℝ} (hr : 0 < r) (s : ℂ)
    {F F' : ℂ → E} (hF : ∀ z ∈ sphere (0 : ℂ) r, HasDerivAt F (F' z) z)
    (hF' : ContinuousOn F' (sphere 0 r)) :
    (∮ z in C(0, r), z ^ s • F' z) + s • (∮ z in C(0, r), z ^ (s - 1) • F z) =
      (2 * I * sin (π * s)) • ((r : ℂ) ^ s • F (-r)) := by
  obtain ⟨hexp, hpow⟩ := exp_log_eq_and_cpow_eq_exp hr s
  have hFc : ContinuousOn F (sphere 0 r) := fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt
  have hd (y : ℝ) : HasDerivAt
      (fun y : ℝ ↦ exp (s * (Real.log r + y * I)) • F (exp (Real.log r + y * I)))
      (I • (exp ((1 + s) * (Real.log r + y * I)) • F' (exp (Real.log r + y * I))) +
        (s * I) • (exp ((1 + (s - 1)) * (Real.log r + y * I)) • F (exp (Real.log r + y * I))))
      y := by
    have hw : HasDerivAt (fun y : ℝ ↦ (Real.log r : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (Real.log r : ℂ)
    have hmem : exp (Real.log r + y * I) ∈ sphere (0 : ℂ) r := by
      simp [norm_exp, Real.exp_log hr]
    refine ((hw.const_mul s).cexp.smul ((hF _ hmem).scomp y hw.cexp)).congr_deriv ?_
    rw [show (1 + s) * (Real.log r + y * I) = s * (Real.log r + y * I) + (Real.log r + y * I) by
      ring, exp_add (s * _), add_sub_cancel]
    simp only [Function.comp_apply]
    module
  have hi₁ := ((continuous_exp_smul hr s hF').fun_const_smul I).intervalIntegrable
    (μ := volume) (-π) π
  have hi₂ := ((continuous_exp_smul hr (s - 1) hFc).fun_const_smul (s * I)).intervalIntegrable
    (μ := volume) (-π) π
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, mul_smul,
    ← circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr,
    ← circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr] at hftc
  have hend {c : ℝ} (hc : exp (c * I) = -1) :
      exp (s * (Real.log r + c * I)) • F (exp (Real.log r + c * I)) =
        exp (c * s * I) • ((r : ℂ) ^ s • F (-r)) := by
    rw [exp_add, hexp, hc, mul_neg_one, smul_smul, hpow, ← exp_add]
    ring_nf
  rw [hend (by simp), hend (c := -π) (by simp)] at hftc
  rw [hftc, ← sub_smul]
  congr 1
  rw [ofReal_neg, neg_mul, neg_mul]
  linear_combination neg_two_mul_I_mul_sin s

/-- **Integration by parts along the loop**: if `F` is holomorphic off the origin and
`z ^ s F(z)`, `z ^ s F'(z)` are integrable along the cut, then the loop integral of `z ^ s F'(z)` is
`-s` times that of `z ^ (s - 1) F(z)`. -/
theorem hankelLoopIntegral_deriv [CompleteSpace E] {r : ℝ} (hr : 0 < r) {s : ℂ} {F : ℂ → E}
    (hF : DifferentiableOn ℂ F {0}ᶜ)
    (hFi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • F (-t)) (Ioi r))
    (hFi' : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • deriv F (-t)) (Ioi r)) :
    hankelLoopIntegral s (deriv F) r = -s • hankelLoopIntegral (s - 1) F r := by
  have hd {z : ℂ} (hz : z ≠ 0) : HasDerivAt F (deriv F z) z :=
    (hF.differentiableAt (isOpen_compl_singleton.mem_nhds hz)).hasDerivAt
  have hcirc := circleIntegral_cpow_smul_deriv_add hr s
    (fun z hz ↦ hd (ne_of_mem_sphere hz hr.ne'))
    ((hF.deriv isOpen_compl_singleton).continuousOn.mono fun z hz ↦ ne_of_mem_sphere hz hr.ne')
  have hFi₁ := integrableOn_Ioi_cpow_smul_of_re_le hr (w := s - 1) (by simp) hFi
  have hray (t : ℝ) (ht : t ∈ Ici r) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s • F (-t))
      (s • ((t : ℂ) ^ (s - 1) • F (-t)) - (t : ℂ) ^ s • deriv F (-t)) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr.trans_le ht).ne'
    have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := s)
        (ofReal_mem_slitPlane.2 (hr.trans_le ht))).comp_ofReal
    have hn : HasDerivAt (fun t : ℝ ↦ -(t : ℂ)) (-1) t := (hasDerivAt_id t).ofReal_comp.neg
    refine (hp.smul ((hd (neg_ne_zero.2 ht0)).scomp t hn)).congr_deriv ?_
    simp only [Function.comp_apply]
    module
  have hi := (hFi₁.fun_smul s).sub hFi'
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht ↦ hray t (Ioi_subset_Ici_self ht)) hi hFi
  have hparts := integral_Ioi_of_hasDerivAt_of_tendsto' hray hi hlim
  rw [integral_sub (hFi₁.fun_smul s) hFi', integral_smul] at hparts
  have hsin : sin (π * (s - 1)) = -sin (π * s) := by rw [mul_sub, mul_one, sin_sub_pi]
  rw [hankelLoopIntegral, hankelLoopIntegral, hsin]
  linear_combination (norm := module) hcirc + (2 * I * sin (π * s)) • hparts

end TauCeti.Complex
