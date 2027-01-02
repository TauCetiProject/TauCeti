/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Circles in annuli and punctured discs, arclength circles, and powers of circle maps

## Main results

* `TauCeti.circleMap_zero_one`: the unit circle about `0` is `θ ↦ e^{iθ}`.
* `TauCeti.circleMap_zero_one_two_pi_mul`: at the angle `2π s` it is `e^{2πi s}`.
* `TauCeti.circleMap_neg_pi`: a circle takes the same value at the angles `-π` and `π`.
* `TauCeti.norm_circleMap_sub_center`: the circle of radius `R ≥ 0` about `c` has distance `R`
  from `c`.
* `TauCeti.one_sub_mul_circleMap_ne_zero`: a scaled circle subtracted from `1` avoids zero
  whenever its radius after scaling differs from `1`.
* `TauCeti.circleMap_norm_arg`, `TauCeti.circleMap_norm_sub_arg_sub`: polar coordinates about
  `c`, so every point `w` is `circleMap c ‖w - c‖ (arg (w - c))`.
* `TauCeti.hasDerivAt_circleMap_radius`: along the ray at angle `θ`, the radius derivative of
  `circleMap c R θ` is `e^{iθ}`.
* `TauCeti.deriv_deriv_circleMap`: the second derivative of `circleMap c R` is `θ ↦ -R e^{iθ}`.
* `TauCeti.circleMap_mem_setOf_le_norm_sub_le`: a circle of radius `r ∈ [a, b]`, `0 ≤ a`, about
  `z₀` lies in the closed annulus `a ≤ |z - z₀| ≤ b`.
* `TauCeti.circleMap_mem_closedBall_diff_ball`: the same inclusion, with the annulus written as
  `closedBall z₀ b \ ball z₀ a`.
* `TauCeti.mul_abs_sin_le_norm_circleMap_sub`: the point at angle `θ` of the circle of radius `r`
  about `c` keeps distance at least `r |sin ((θ - arg (w - c)) / 2)|` from any point `w`.
* `TauCeti.norm_circleMap_sub_rpow_le`: hence, on circles of radius `s ≥ ρ > 0`, a nonpositive
  power of the distance to `w` is at most `ρ ^ q |sin ((θ - arg (w - c)) / 2)| ^ q`.
* `TauCeti.circleMap_im`: the imaginary part of `circleMap c r θ` is `c.im + r sin θ`.
* `TauCeti.im_le_circleMap_im_iff`: for `r > 0` and `θ ∈ (-π, π]`, the point at angle `θ` of the
  circle of radius `r` about `z₀` lies in the closed upper half-plane above `z₀` exactly when
  `θ ∈ [0, π]`.
* `TauCeti.isClosed_upperHalfAnnulus`: the closed upper half of the annulus `a ≤ |z - z₀| ≤ b` is
  closed.
* `TauCeti.circleMap_mem_upperHalfAnnulus`: for `θ ∈ [0, π]`, the point at angle `θ` of a circle
  of radius `r ∈ [a, b]`, `0 ≤ a`, about `z₀` lies in the closed upper half of the annulus.
* `TauCeti.circleMap_mem_ball_diff_singleton`: the circle of radius `r < R` about `z₀` lies in the
  punctured disc of radius `R`.
* `TauCeti.hasDerivAt_circleMap_div`: the circle of radius `R` parametrized by arclength,
  `s ↦ c + R e^{i s / R}`, has unit velocity `e^{i s / R} i`.
* `TauCeti.contDiff_circleMap_zpow`: the integer powers `θ ↦ (R e^{iθ}) ^ k` are smooth.
* `AnalyticOnNhd.contDiff_comp_circleMap`: a function complex analytic near a circle is smooth along
  its angle parametrization.
* `ContinuousOn.continuous_uncurry_circleMap`: a function jointly continuous on a product of two
  circles pulls back along the two angle parametrizations to a continuous function on `ℝ × ℝ`.
* `Complex.joukowski_circleMap`: the Joukowski image of the unit circle is parametrized by cosine.
* `Complex.norm_joukowski_sub_cos`: factor the distance from a Joukowski image to a cosine.
* `TauCeti.norm_circleMap_sub_mul_norm_circleMap_sub_conj`: the distances from `e^{iθ}` to
  `e^{iφ}` and to `e^{-iφ}` multiply to `2 |cos φ - cos θ|`.
* `Real.log_abs_cos_sub_cos_eq`: hence, off the angles with `cos θ = cos φ`, `log |cos φ - cos θ|`
  is a sum of logarithmic distances on the unit circle, minus `log 2`.
-/

public section

namespace TauCeti

open Complex Metric Set
open scoped Real

/-- The unit circle about `0` is `θ ↦ e^{iθ}`. -/
theorem circleMap_zero_one (θ : ℝ) : circleMap 0 1 θ = exp (θ * I) := by
  rw [circleMap_zero, ofReal_one, one_mul]

/-- The unit circle about `0` at the angle `2π s` is `e^{2πi s}`. -/
theorem circleMap_zero_one_two_pi_mul (s : ℝ) :
    circleMap 0 1 (2 * π * s) = exp (2 * π * I * s) := by
  rw [circleMap_zero_one]
  congr 1
  push_cast
  ring

/-- A circle takes the same value at the angles `-π` and `π`, so it closes up over `[-π, π]`. -/
theorem circleMap_neg_pi (c : ℂ) (R : ℝ) : circleMap c R (-π) = circleMap c R π := by
  rw [← periodic_circleMap c R (-π), show -π + 2 * π = π by ring]

/-- The circle of radius `R ≥ 0` about `c` has distance `R` from `c`. -/
theorem norm_circleMap_sub_center (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap c R θ - c‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]

/-- Subtracting a point of the scaled circle `z * circleMap 0 ρ θ` from `1` gives a nonzero
point whenever the scaled radius differs from `1`. -/
theorem one_sub_mul_circleMap_ne_zero {z : ℂ} {ρ : ℝ} (hzρ : ‖z‖ * |ρ| ≠ 1) (θ : ℝ) :
    1 - z * circleMap 0 ρ θ ≠ 0 := by
  intro heq
  have hn := congrArg norm (sub_eq_zero.mp heq)
  exact hzρ (by simpa [norm_mul, norm_circleMap_zero] using hn.symm)

/-- Polar coordinates about `c`: the point at radius `‖w‖` and angle `arg w` about `c` is
`c + w`. -/
theorem circleMap_norm_arg (c w : ℂ) : circleMap c ‖w‖ (arg w) = c + w := by
  rw [circleMap, norm_mul_exp_arg_mul_I]

/-- Polar coordinates about `c`: every point `w` lies on the circle of radius `‖w - c‖` about `c`,
at the angle `arg (w - c)`. -/
theorem circleMap_norm_sub_arg_sub (c w : ℂ) : circleMap c ‖w - c‖ (arg (w - c)) = w := by
  rw [circleMap_norm_arg, add_sub_cancel]

/-- Along the ray at angle `θ` about `c`, the derivative of `R ↦ circleMap c R θ` is
`e^{iθ}`. -/
theorem hasDerivAt_circleMap_radius (c : ℂ) (R θ : ℝ) :
    HasDerivAt (fun R : ℝ ↦ circleMap c R θ) (exp (θ * I)) R := by
  have hfun : (fun R : ℝ ↦ circleMap c R θ) = fun R : ℝ ↦ c + (R : ℂ) * exp (θ * I) := by
    funext R
    rw [circleMap]
  rw [hfun]
  simpa only [ofReal_one, one_mul] using
    ((hasDerivAt_id' R).ofReal_comp.mul_const (exp (θ * I))).const_add c

/-- The second derivative of `circleMap c R` is `θ ↦ -R e^{iθ}`. -/
@[simp]
theorem deriv_deriv_circleMap (c : ℂ) (R : ℝ) :
    deriv (deriv (circleMap c R)) = fun θ ↦ -circleMap 0 R θ := by
  have h : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * I := funext (deriv_circleMap c R)
  funext θ
  rw [h, deriv_mul_const (differentiable_circleMap 0 R θ), deriv_circleMap, mul_assoc, I_mul_I,
    mul_neg_one]

/-- A circle of radius `r ∈ [a, b]` about `z₀`, with `0 ≤ a`, lies in the closed annulus
`a ≤ |z - z₀| ≤ b`. -/
theorem circleMap_mem_setOf_le_norm_sub_le {z₀ : ℂ} {a b r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc a b)
    (θ : ℝ) : circleMap z₀ r θ ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  rw [mem_ofPred_eq, norm_circleMap_sub_center z₀ (ha.trans hr.1)]
  exact hr

/-- A circle of radius `r ∈ [a, b]` about `z₀`, with `0 ≤ a`, lies in the closed annulus
`closedBall z₀ b \ ball z₀ a`. -/
theorem circleMap_mem_closedBall_diff_ball {z₀ : ℂ} {a b r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc a b)
    (θ : ℝ) : circleMap z₀ r θ ∈ closedBall z₀ b \ ball z₀ a := by
  have h := circleMap_mem_setOf_le_norm_sub_le (z₀ := z₀) ha hr θ
  exact ⟨mem_closedBall_iff_norm.2 h.2, fun h' ↦ (mem_ball_iff_norm.1 h').not_ge h.1⟩

/-- The point at angle `θ` of the circle of radius `r` about `c` keeps distance at least
`r |sin ((θ - arg (w - c)) / 2)|` from any point `w`. This is Mathlib's
`mul_abs_sin_le_norm_circleMap_zero_sub` moved to the centre `c`. -/
theorem mul_abs_sin_le_norm_circleMap_sub (c w : ℂ) (r θ : ℝ) :
    r * |Real.sin ((θ - arg (w - c)) / 2)| ≤ ‖circleMap c r θ - w‖ := by
  convert mul_abs_sin_le_norm_circleMap_zero_sub r θ (w - c) using 2
  simp only [circleMap]
  ring

/-- On a circle of radius `s ≥ ρ > 0` about `c`, a nonpositive power `q` of the distance to a
point `w` is at most `ρ ^ q |sin ((θ - arg (w - c)) / 2)| ^ q`, uniformly in `s`, at every angle
`θ` where this sine does not vanish. -/
theorem norm_circleMap_sub_rpow_le {c w : ℂ} {ρ s q θ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s)
    (hq : q ≤ 0) (hθ : Real.sin ((θ - arg (w - c)) / 2) ≠ 0) :
    ‖circleMap c s θ - w‖ ^ q ≤ ρ ^ q * |Real.sin ((θ - arg (w - c)) / 2)| ^ q := by
  have hs : 0 < s := hρ.trans_le hρs
  calc ‖circleMap c s θ - w‖ ^ q ≤ (s * |Real.sin ((θ - arg (w - c)) / 2)|) ^ q :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hs (abs_pos.2 hθ))
          (mul_abs_sin_le_norm_circleMap_sub c w s θ) hq
    _ = s ^ q * |Real.sin ((θ - arg (w - c)) / 2)| ^ q := Real.mul_rpow hs.le (abs_nonneg _)
    _ ≤ ρ ^ q * |Real.sin ((θ - arg (w - c)) / 2)| ^ q :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hρ hρs hq) (by positivity)

/-- The imaginary part of the point at angle `θ` of the circle of radius `r` about `c`. -/
theorem circleMap_im (c : ℂ) (r θ : ℝ) : (circleMap c r θ).im = c.im + r * Real.sin θ := by
  rw [← circleMap_zero_im, ← add_im, ← circleMap_sub_center c, add_sub_cancel]

/-- For `r > 0` and `θ ∈ (-π, π]`, the point at angle `θ` of the circle of radius `r` about `z₀`
lies in the closed upper half-plane `z₀.im ≤ z.im` exactly when `θ ∈ [0, π]`. -/
theorem im_le_circleMap_im_iff {z₀ : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    z₀.im ≤ (circleMap z₀ r θ).im ↔ θ ∈ Icc 0 π := by
  rw [circleMap_im, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hr]
  refine ⟨fun h ↦ ⟨not_lt.1 fun hneg ↦ ?_, hθ.2⟩, fun h ↦
    Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2⟩
  exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ.1).not_ge h

/-- The closed upper half `{z | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}` of the annulus of
radii `a` and `b` about `z₀` is closed. -/
theorem isClosed_upperHalfAnnulus (z₀ : ℂ) (a b : ℝ) :
    IsClosed {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  have hn : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  exact (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))

/-- For `θ ∈ [0, π]`, the point at angle `θ` of a circle of radius `r ∈ [a, b]` about `z₀`, with
`0 ≤ a`, lies in the closed upper half of the annulus `a ≤ |z - z₀| ≤ b`. -/
theorem circleMap_mem_upperHalfAnnulus {z₀ : ℂ} {a b r θ : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc a b)
    (hθ : θ ∈ Icc 0 π) :
    circleMap z₀ r θ ∈ {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  refine ⟨?_, circleMap_mem_setOf_le_norm_sub_le ha hr θ⟩
  rw [circleMap_im, le_add_iff_nonneg_right]
  exact mul_nonneg (ha.trans hr.1) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

/-- The circle of radius `0 < r < R` about `z₀` lies in the punctured disc of radius `R`. -/
theorem circleMap_mem_ball_diff_singleton {z₀ : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (θ : ℝ) : circleMap z₀ r θ ∈ ball z₀ R \ {z₀} := by
  have hsph := mem_sphere.1 (circleMap_mem_sphere z₀ hr.le θ)
  refine ⟨mem_ball.2 (hsph.trans_lt hrR), fun h => ?_⟩
  rw [mem_singleton_iff.1 h, dist_self] at hsph
  exact hr.ne hsph

/-- The circle of radius `R ≠ 0` about `c`, parametrized by arclength as
`s ↦ c + R e^{i s / R}`, has velocity `e^{i s / R} i`. -/
theorem hasDerivAt_circleMap_div (c : ℂ) {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ circleMap c R (s / R)) (circleMap 0 1 (s / R) * I) s := by
  refine ((hasDerivAt_circleMap c R (s / R)).scomp s
    ((hasDerivAt_id s).div_const R)).congr_deriv ?_
  rw [circleMap_zero, circleMap_zero, real_smul]
  push_cast
  field_simp [ofReal_ne_zero.2 hR]

/-- The integer powers `θ ↦ (R e^{iθ}) ^ k = R ^ k e^{ikθ}` of a circle about the origin are
smooth. -/
theorem contDiff_circleMap_zpow (R : ℝ) (k : ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun θ ↦ circleMap 0 R θ ^ k := by
  simp_rw [circleMap_zero_zpow]
  exact (contDiff_circleMap 0 (R ^ k)).comp (contDiff_const.mul contDiff_id)

end TauCeti

namespace AnalyticOnNhd

open Metric

/-- A function complex analytic on a neighbourhood of the circle `|z - c| = |R|` is smooth along
its angle parametrization `θ ↦ c + R e^{iθ}`. -/
theorem contDiff_comp_circleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {k : ℂ → E} {c : ℂ} {R : ℝ} (hk : AnalyticOnNhd ℂ k (sphere c |R|))
    {n : WithTop ℕ∞} : ContDiff ℝ n (k ∘ circleMap c R) :=
  contDiff_iff_contDiffAt.2 fun θ ↦
    ((hk _ (circleMap_mem_sphere' c R θ)).contDiffAt.restrict_scalars ℝ).comp θ
      (contDiff_circleMap c R).contDiffAt

end AnalyticOnNhd

namespace ContinuousOn

open Metric

/-- The pullback of a function jointly continuous on a product of circles
`sphere c |R| ×ˢ sphere c' |R'|` along the two angle parametrizations is continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_circleMap {X : Type*} [TopologicalSpace X] {F : ℂ → ℂ → X}
    {c c' : ℂ} {R R' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (sphere c |R| ×ˢ sphere c' |R'|)) :
    Continuous (Function.uncurry fun θ φ ↦ F (circleMap c R θ) (circleMap c' R' φ)) :=
  hF.comp_continuous (f := fun p : ℝ × ℝ ↦ (circleMap c R p.1, circleMap c' R' p.2))
    (by fun_prop) fun p ↦ ⟨circleMap_mem_sphere' c R p.1, circleMap_mem_sphere' c' R' p.2⟩

end ContinuousOn

/-- The Joukowski map sends a point of the unit circle to its real part. -/
theorem Complex.joukowski_circleMap (θ : ℝ) :
    (circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹) / 2 = (Real.cos θ : ℂ) := by
  rw [TauCeti.circleMap_zero_one, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]

/-- `‖z - cos θ‖` at `z = (ξ + ξ⁻¹) / 2`, in terms of the distances of `exp (θ * I)` to `ξ` and
`ξ⁻¹`. -/
theorem Complex.norm_joukowski_sub_cos {ξ : ℂ} (hξ : ξ ≠ 0) (θ : ℝ) :
    ‖(ξ + ξ⁻¹) / 2 - (Real.cos θ : ℂ)‖ = ‖circleMap 0 1 θ - ξ‖ * ‖circleMap 0 1 θ - ξ⁻¹‖ / 2 := by
  have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hu0 : circleMap 0 1 θ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h : (ξ + ξ⁻¹) / 2 - (Real.cos θ : ℂ) =
      -((circleMap 0 1 θ - ξ) * (circleMap 0 1 θ - ξ⁻¹) / (2 * circleMap 0 1 θ)) := by
    rw [← Complex.joukowski_circleMap θ]
    field_simp
    ring
  rw [h, norm_neg, norm_div, norm_mul, norm_mul, hu, mul_one, Complex.norm_two]

namespace TauCeti

open ComplexConjugate

/-- **The chord product of a conjugate pair.** The distances from `e^{iθ}` to `e^{iφ}` and to
`e^{-iφ}` multiply to `2 |cos φ - cos θ|`. -/
theorem norm_circleMap_sub_mul_norm_circleMap_sub_conj (θ φ : ℝ) :
    ‖circleMap 0 1 θ - circleMap 0 1 φ‖ * ‖circleMap 0 1 θ - conj (circleMap 0 1 φ)‖ =
      2 * |Real.cos φ - Real.cos θ| := by
  have h := Complex.norm_joukowski_sub_cos
    (ξ := circleMap 0 1 φ) (norm_ne_zero_iff.mp (by simp)) θ
  rw [Complex.joukowski_circleMap, Complex.inv_eq_conj (by simp), ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  linarith

end TauCeti

namespace Real

open ComplexConjugate

/-- Off the angles with the same cosine, `log |cos φ - cos θ|` is the sum of the logarithmic
distances from `e^{iθ}` to `e^{iφ}` and to `e^{-iφ}`, minus `log 2`: the logarithm of
`TauCeti.norm_circleMap_sub_mul_norm_circleMap_sub_conj`. -/
theorem log_abs_cos_sub_cos_eq {φ θ : ℝ} (h : cos θ ≠ cos φ) :
    log |cos φ - cos θ| =
      log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
        log ‖circleMap 0 1 θ - conj (circleMap 0 1 φ)‖ - log 2 := by
  have hpq := TauCeti.norm_circleMap_sub_mul_norm_circleMap_sub_conj θ φ
  have hpq0 : ‖circleMap 0 1 θ - circleMap 0 1 φ‖ *
      ‖circleMap 0 1 θ - conj (circleMap 0 1 φ)‖ ≠ 0 := by
    rw [hpq]
    exact mul_ne_zero two_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 h.symm))
  rw [← log_mul (left_ne_zero_of_mul hpq0) (right_ne_zero_of_mul hpq0), hpq,
    log_mul two_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 h.symm))]
  ring

end Real
