/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.LIntegral
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere.Inner
import TauCeti.MeasureTheory.Integral.RieszPotential.Density

/-!
# M. Riesz's integral over a ball

Let `E` be a real inner product space of finite dimension `n` and let `0 < α < 2`. This file proves
M. Riesz's formula

`∫_{‖x - a‖ < r} (r² - ‖x - a‖²) ^ (-α/2) ‖x - y‖ ^ (α - n) dx = π ^ (n/2 + 1) / (Γ(n/2) sin(πα/2))`

for every `y` in the closed ball of centre `a` and radius `r > 0`. In other words, the measure on
the ball with density `(r² - ‖x - a‖²) ^ (-α/2)` has constant Riesz potential of order `α` on the
closed ball. So, up to normalization, it is the equilibrium measure of the ball for the kernel
`‖x - y‖ ^ (α - n)` when `α < n`, and the value of the constant gives the capacity of the ball.

The formula holds for every `n` and every `α ∈ (0, 2)`, without assuming `α < n`. For `n = 1` and
`α = 1`, it says that the arcsine density `(r² - x²) ^ (-1/2)` has total mass `π` on `(-r, r)`.

## The argument

Landkof reduces the integral to the exterior of the ball by an inversion. Here it is computed in
polar coordinates about the pole `y`. Put `u = y - a` and `c = r² - ‖u‖² ≥ 0`. Along the ray
`x = y + t θ`, with `‖θ‖ = 1` and slope `b = ⟪u, θ⟫`, the density is `(c - 2bt - t²) ^ (-α/2)`, and
the kernel and the polar Jacobian combine to `t ^ (α - 1)`. Take the parameter

`w = t² / (c - 2bt) = ‖x - y‖² / (r² - ‖x - a‖² + ‖x - y‖²)`,

which increases from `0` at the pole to `1` on the sphere. The density times `t ^ α` is then
`(w / (1 - w)) ^ (α/2)`, so the ray contributes `∫₀¹ (w / (1 - w)) ^ (α/2) d(log t)`. Suppose first
that the pole is interior to the ball, so that `c > 0`. The distances `t` and `t'` at which two
opposite rays reach the parameter `w` are the absolute values of the two roots of one quadratic
equation, and their product is `w c`. Hence `d(log t) + d(log t') = dw / w`, and the two rays
together contribute

`∫₀¹ w ^ (α/2 - 1) (1 - w) ^ (-α/2) dw = Β(α/2, 1 - α/2) = π / sin(πα/2)`,

which depends on neither `θ` nor `y`. Integrating over the unit sphere, of area
`2 π ^ (n/2) / Γ(n/2)`, and halving gives the formula. When `‖y - a‖ = r`, that is `c = 0`, the
argument with two logarithms does not apply: unless the direction is tangent to the sphere, one of
the two rays misses the ball, and on the other one `t = 2 w |b|`, so that `d(log t) = dw / w` and
this ray alone contributes the full amount. The tangent directions form a null set.

## Main declarations

* `TauCeti.setIntegral_ball_rpow_mul_norm_sub_rpow`: the integral formula.
* `TauCeti.integrableOn_ball_rpow_mul_norm_sub_rpow`: the integral converges.
* `TauCeti.rieszPotential_withDensity_ball_rpow`: the formula as a statement about the Riesz
  potential of a measure on the ball.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Appendix, (A.1), pp. 399–401.
* M. Riesz, *Intégrales de Riemann–Liouville et potentiels*, Acta Sci. Math. (Szeged) **9** (1938),
  1–42.
-/

public section

noncomputable section

open MeasureTheory Metric Set Module Real
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### The integral along a line -/

section Line

variable {α b c : ℝ}

/-- The larger root `t` of `t ^ 2 + 2 * w * b * t = w * c`, for `w > 0` and `c ≥ 0`. Here `c` is
`r ^ 2 - ‖u‖ ^ 2` for the position `u` of the pole relative to the centre of the ball. If `0 < c` or
`b < 0`, then for `w < 1` this root is the distance from the pole to the point of parameter `w` on
the ray of slope `b`. In the remaining case `c = 0` and `0 ≤ b`, the pole is on the sphere, the ray
misses the ball, and the root is `0`. -/
private def rayRoot (b c w : ℝ) : ℝ := √(w ^ 2 * b ^ 2 + w * c) - w * b

/-- The radicand in `rayRoot` is positive, except on a sphere with a tangent ray. -/
private theorem radicand_pos (hc : 0 ≤ c) (hbc : 0 < c ∨ b ≠ 0) {w : ℝ} (hw : 0 < w) :
    0 < w ^ 2 * b ^ 2 + w * c := by
  rcases hbc with hc' | hb
  · positivity
  · have : 0 < w ^ 2 * b ^ 2 := by positivity
    positivity

private theorem rayRoot_nonneg (hc : 0 ≤ c) {w : ℝ} (hw : 0 < w) : 0 ≤ rayRoot b c w :=
  sub_nonneg.2 (le_sqrt_of_sq_le (by nlinarith [mul_nonneg hw.le hc]))

private theorem rayRoot_sq (hc : 0 ≤ c) {w : ℝ} (hw : 0 < w) :
    rayRoot b c w ^ 2 = w * (c - 2 * b * rayRoot b c w) := by
  have h := sq_sqrt (show 0 ≤ w ^ 2 * b ^ 2 + w * c by positivity)
  unfold rayRoot
  linear_combination h

private theorem rayRoot_pos (hc : 0 ≤ c) (hbc : 0 < c ∨ b < 0) {w : ℝ} (hw : 0 < w) :
    0 < rayRoot b c w := by
  refine (rayRoot_nonneg hc hw).lt_of_ne' fun h ↦ ?_
  have h2 := rayRoot_sq (b := b) hc hw
  rw [h] at h2
  have hc0 : c = 0 := by simpa [hw.ne'] using h2.symm
  subst hc0
  have hb : b < 0 := by simpa using hbc
  have : 0 ≤ √(w ^ 2 * b ^ 2 + w * 0) := sqrt_nonneg _
  unfold rayRoot at h
  nlinarith [mul_neg_of_pos_of_neg hw hb]

private theorem hasDerivAt_rayRoot (hc : 0 ≤ c) (hbc : 0 < c ∨ b ≠ 0) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (rayRoot b c) (rayRoot b c w ^ 2 / (2 * w * √(w ^ 2 * b ^ 2 + w * c))) w := by
  have hpos := radicand_pos hc hbc hw
  have hS := sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun w ↦ w ^ 2 * b ^ 2 + w * c) (2 * w * b ^ 2 + c) w := by
    simpa using ((hasDerivAt_pow 2 w).mul_const (b ^ 2)).fun_add ((hasDerivAt_id w).mul_const c)
  refine ((h1.sqrt hpos.ne').sub ((hasDerivAt_id w).mul_const b)).congr_deriv ?_
  have h := sq_sqrt hpos.le
  unfold rayRoot
  set S := √(w ^ 2 * b ^ 2 + w * c)
  field_simp
  linear_combination -h

/-- The parametrization `w ↦ rayRoot b c w` is a bijection of `(0, 1)` onto the part of the ray
inside the ball. -/
private theorem image_rayRoot (hc : 0 ≤ c) (hbc : 0 < c ∨ b < 0) :
    rayRoot b c '' Ioo 0 1 = {t | 0 < t ∧ 0 < c - 2 * b * t - t ^ 2} := by
  ext t
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    have ht := rayRoot_pos hc hbc hw0
    have h := rayRoot_sq (b := b) hc hw0
    refine ⟨ht, ?_⟩
    have hq : 0 < c - 2 * b * rayRoot b c w := pos_of_mul_pos_right (h ▸ sq_pos_of_pos ht) hw0.le
    nlinarith
  · rintro ⟨ht, hin⟩
    have hq : 0 < c - 2 * b * t := by nlinarith [sq_nonneg t]
    have hroot : √((t ^ 2 / (c - 2 * b * t)) ^ 2 * b ^ 2 + t ^ 2 / (c - 2 * b * t) * c) =
        t * (c - b * t) / (c - 2 * b * t) := by
      have hcb : 0 < c - b * t := by linarith
      rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      field_simp
      ring
    refine ⟨t ^ 2 / (c - 2 * b * t), ⟨by positivity, (div_lt_one hq).2 (by linarith)⟩, ?_⟩
    rw [rayRoot, hroot, div_mul_eq_mul_div, ← sub_div, div_eq_iff hq.ne']
    ring

private theorem injOn_rayRoot (hc : 0 ≤ c) (hbc : 0 < c ∨ b < 0) :
    InjOn (rayRoot b c) (Ioo 0 1) := by
  intro w hw w' hw' h
  have h1 := rayRoot_sq (b := b) hc hw.1
  have h2 := rayRoot_sq (b := b) hc hw'.1
  have ht := rayRoot_pos hc hbc hw.1
  rw [← h, h1] at h2
  exact mul_right_cancel₀ (pos_of_mul_pos_right (h1 ▸ sq_pos_of_pos ht) hw.1.le).ne' h2

/-- The integral over the part inside the ball of a ray of slope `b` issued from the pole, with `c`
as in `rayRoot`. -/
private def rayIntegral (α b c : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in {t : ℝ | 0 < t ∧ 0 < c - 2 * b * t - t ^ 2},
    ENNReal.ofReal ((c - 2 * b * t - t ^ 2) ^ (-(α / 2)) * t ^ (α - 1))

private theorem measurable_rayIntegral (α c : ℝ) : Measurable fun b ↦ rayIntegral α b c := by
  have hm : Measurable ({p : ℝ × ℝ | 0 < p.2 ∧ 0 < c - 2 * p.1 * p.2 - p.2 ^ 2}.indicator fun p ↦
      ENNReal.ofReal ((c - 2 * p.1 * p.2 - p.2 ^ 2) ^ (-(α / 2)) * p.2 ^ (α - 1))) :=
    Measurable.indicator (by fun_prop) (by measurability)
  convert hm.lintegral_prod_right' (ν := volume) using 2 with b
  rw [rayIntegral, ← lintegral_indicator (by measurability)]
  -- The indicator of a section is the indicator on the plane composed with `t ↦ (b, t)`.
  simp only [← indicator_comp_right (Prod.mk b), preimage_ofPred_eq, Function.comp_def]

/-- The integral over the part of a ray inside the ball, in the parameter `w`. -/
private theorem rayIntegral_eq (hc : 0 ≤ c) (hbc : 0 < c ∨ b ≠ 0) :
    rayIntegral α b c =
      ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal ((w / (1 - w)) ^ (α / 2) *
        (rayRoot b c w / (2 * w * √(w ^ 2 * b ^ 2 + w * c)))) := by
  rw [rayIntegral]
  by_cases hbc' : 0 < c ∨ b < 0
  · rw [← image_rayRoot hc hbc', lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun w hw ↦ (hasDerivAt_rayRoot hc hbc hw.1).hasDerivWithinAt) (injOn_rayRoot hc hbc')]
    refine setLIntegral_congr_fun measurableSet_Ioo fun w ⟨hw0, hw1⟩ ↦ ?_
    have ht := rayRoot_pos hc hbc' hw0
    have hS := sqrt_pos.2 (radicand_pos hc hbc hw0)
    have := sub_pos.2 hw1
    have hin : c - 2 * b * rayRoot b c w - rayRoot b c w ^ 2 =
        (w / (1 - w))⁻¹ * rayRoot b c w ^ 2 := by
      have h := rayRoot_sq (b := b) hc hw0
      field_simp
      linear_combination -h
    have hpow : (rayRoot b c w ^ 2) ^ (-(α / 2)) * rayRoot b c w ^ (α - 1) =
        (rayRoot b c w)⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul ht.le, ← rpow_add ht, ← rpow_neg_one]
      congr 1
      push_cast
      ring
    have hdensity : (c - 2 * b * rayRoot b c w - rayRoot b c w ^ 2) ^ (-(α / 2)) *
        rayRoot b c w ^ (α - 1) = (w / (1 - w)) ^ (α / 2) * (rayRoot b c w)⁻¹ := by
      rw [hin, mul_rpow (by positivity) (by positivity), mul_assoc, hpow,
        rpow_neg_eq_inv_rpow, inv_inv]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), hdensity]
    congr 1
    field_simp
  · -- On the sphere, a ray pointing outwards misses the ball.
    obtain ⟨hc', hb⟩ := not_or.1 hbc'
    obtain rfl : c = 0 := le_antisymm (not_lt.1 hc') hc
    have hb' : 0 < b := (not_lt.1 hb).lt_of_ne' (by simpa using hbc)
    have hempty : {t : ℝ | 0 < t ∧ 0 < 0 - 2 * b * t - t ^ 2} = ∅ :=
      eq_empty_of_forall_notMem fun t ⟨ht, h⟩ ↦ by nlinarith [mul_pos hb' ht, sq_nonneg t]
    rw [hempty, setLIntegral_empty, eq_comm]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun w ⟨hw, _⟩ ↦ ?_).trans lintegral_zero
    have : rayRoot b 0 w = 0 := by
      rw [rayRoot, mul_zero, add_zero, ← mul_pow, sqrt_sq (by positivity), sub_self]
    simp [this]

/-- **The integral along a full line**: the contributions of two opposite rays add up to a Beta
integral that depends neither on the slope `b` nor on `c`. -/
private theorem rayIntegral_add_rayIntegral_neg (hα : 0 < α) (hα2 : α < 2) (hc : 0 ≤ c)
    (hbc : 0 < c ∨ b ≠ 0) :
    rayIntegral α b c + rayIntegral α (-b) c = ENNReal.ofReal (π / sin (π * α / 2)) := by
  have hbeta := lintegral_Ioo_sub_rpow_mul_sub_rpow (half_pos hα) (b := 1 - α / 2) (by linarith)
    one_pos
  rw [ProbabilityTheory.beta_self_one_sub, sub_zero, one_rpow, mul_one, ← mul_div_assoc] at hbeta
  simp only [sub_zero, sub_sub_cancel_left] at hbeta
  rw [rayIntegral_eq hc hbc, rayIntegral_eq hc (by simpa using hbc), ← lintegral_add_left
    (by unfold rayRoot; fun_prop), ← hbeta]
  refine setLIntegral_congr_fun measurableSet_Ioo fun w ⟨hw0, hw1⟩ ↦ ?_
  have hS := sqrt_pos.2 (radicand_pos hc hbc hw0)
  have hw1' : 0 < 1 - w := by linarith
  have h1 := rayRoot_nonneg (b := b) hc hw0
  have h2 := rayRoot_nonneg (b := -b) hc hw0
  have hsum : rayRoot b c w + rayRoot (-b) c w = 2 * √(w ^ 2 * b ^ 2 + w * c) := by
    simp only [rayRoot, neg_sq]
    ring
  rw [neg_sq, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  set S := √(w ^ 2 * b ^ 2 + w * c)
  calc (w / (1 - w)) ^ (α / 2) * (rayRoot b c w / (2 * w * S)) +
        (w / (1 - w)) ^ (α / 2) * (rayRoot (-b) c w / (2 * w * S))
      = (w / (1 - w)) ^ (α / 2) * ((rayRoot b c w + rayRoot (-b) c w) / (2 * w * S)) := by ring
    _ = (w / (1 - w)) ^ (α / 2) * w⁻¹ := by
      rw [hsum]
      field_simp
    _ = w ^ (α / 2 - 1) * (1 - w) ^ (-(α / 2)) := by
      rw [div_rpow hw0.le hw1'.le, rpow_sub_one hw0.ne', rpow_neg hw1'.le]
      ring

end Line

/-! ### The integral over the ball -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polar coordinates about the pole `u`, which is moved to the origin: the integral along the ray
of direction `θ` depends only on the slope `⟪u, θ⟫`. -/
private theorem lintegral_indicator_mul_norm_rpow_eq_lintegral_toSphere [Nontrivial E] (α r : ℝ)
    (u : E) :
    ∫⁻ z, {z : E | 0 < r ^ 2 - ‖u + z‖ ^ 2}.indicator
        (fun z ↦ ENNReal.ofReal ((r ^ 2 - ‖u + z‖ ^ 2) ^ (-(α / 2)))) z *
          ENNReal.ofReal (‖z‖ ^ (α - finrank ℝ E)) =
      ∫⁻ θ : sphere (0 : E) 1, rayIntegral α ⟪u, (θ : E)⟫ (r ^ 2 - ‖u‖ ^ 2)
        ∂(volume : Measure E).toSphere := by
  rw [lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
    (Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop)))]
  refine lintegral_congr fun θ ↦ ?_
  have hnorm (t : ℝ) : r ^ 2 - ‖u + t • (θ : E)‖ ^ 2 =
      r ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, (θ : E)⟫ * t - t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_eq_of_mem_sphere θ, real_inner_smul_right, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hset : {t : ℝ | 0 < t ∧ 0 < r ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, (θ : E)⟫ * t - t ^ 2} =
      {t : ℝ | 0 < r ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, (θ : E)⟫ * t - t ^ 2} ∩ Ioi 0 :=
    ext fun _ ↦ and_comm
  rw [rayIntegral, hset, ← setLIntegral_indicator (by measurability)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (_ : 0 < t) ↦ ?_
  simp only [indicator_apply, mem_ofPred_eq, hnorm]
  split_ifs
  · rw [ENNReal.ofReal_mul (by positivity)]
    congr 3
    ring
  · rw [zero_mul]

/-- M. Riesz's integral over the ball, with the pole `u` moved to the origin. -/
private theorem lintegral_indicator_mul_norm_rpow [Nontrivial E] {α r : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (hr : 0 < r) {u : E} (hu : ‖u‖ ≤ r) :
    ∫⁻ z, {z : E | 0 < r ^ 2 - ‖u + z‖ ^ 2}.indicator
        (fun z ↦ ENNReal.ofReal ((r ^ 2 - ‖u + z‖ ^ 2) ^ (-(α / 2)))) z *
          ENNReal.ofReal (‖z‖ ^ (α - finrank ℝ E)) =
      ENNReal.ofReal (π ^ ((finrank ℝ E : ℝ) / 2 + 1) /
        (Gamma (finrank ℝ E / 2) * sin (π * α / 2))) := by
  rw [lintegral_indicator_mul_norm_rpow_eq_lintegral_toSphere]
  set c : ℝ := r ^ 2 - ‖u‖ ^ 2 with hc_def
  have hc : 0 ≤ c := sub_nonneg.2 (by gcongr)
  have hm : Measurable fun θ : sphere (0 : E) 1 ↦ rayIntegral α ⟪u, (θ : E)⟫ c :=
    (measurable_rayIntegral α c).comp (by fun_prop)
  -- Unless the pole is on the sphere, where tangent rays are excluded, no direction is exceptional.
  have hae : ∀ᵐ θ : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, 0 < c ∨ ⟪u, (θ : E)⟫ ≠ 0 := by
    rcases hc.lt_or_eq with hc' | hc'
    · exact .of_forall fun _ ↦ .inl hc'
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact (sq_pos_of_pos hr).ne (by simpa [hc_def] using hc')
    exact (volume.ae_toSphere_inner_ne_zero hu0).mono fun _ ↦ .inr
  -- Pair each direction with its opposite.
  have htwice : 2 * ∫⁻ θ : sphere (0 : E) 1, rayIntegral α ⟪u, (θ : E)⟫ c
        ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (π / sin (π * α / 2)) * (volume : Measure E).toSphere univ := by
    have hneg := lintegral_neg_eq_self (μ := (volume : Measure E).toSphere)
      fun θ : sphere (0 : E) 1 ↦ rayIntegral α ⟪u, (θ : E)⟫ c
    rw [two_mul]
    nth_rw 2 [← hneg]
    rw [← lintegral_add_left hm, ← lintegral_const]
    refine lintegral_congr_ae (hae.mono fun θ hθ ↦ ?_)
    simpa only [coe_neg_sphere, inner_neg_right] using
      rayIntegral_add_rayIntegral_neg hα hα2 hc hθ
  have hsin : 0 < sin (π * α / 2) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [htwice, toSphere_volume_apply_univ, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, rpow_add_one pi_ne_zero]
  congr 1
  field_simp

private theorem ae_nonneg_integrand (α : ℝ) (a y : E) (r : ℝ) :
    0 ≤ᵐ[volume.restrict (ball a r)]
      fun x ↦ (r ^ 2 - ‖x - a‖ ^ 2) ^ (-(α / 2)) * ‖x - y‖ ^ (α - finrank ℝ E) := by
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hx' : 0 ≤ r ^ 2 - ‖x - a‖ ^ 2 := sub_nonneg.2 (by gcongr; exact (mem_ball_iff_norm.1 hx).le)
  positivity

/-- M. Riesz's integral over a ball, as a lower integral. -/
private theorem setLIntegral_ball_rpow_mul_norm_sub_rpow {α r : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hr : 0 < r) {a y : E} (hy : y ∈ closedBall a r) :
    ∫⁻ x in ball a r,
        ENNReal.ofReal ((r ^ 2 - ‖x - a‖ ^ 2) ^ (-(α / 2)) * ‖x - y‖ ^ (α - finrank ℝ E)) =
      ENNReal.ofReal (π ^ ((finrank ℝ E : ℝ) / 2 + 1) /
        (Gamma (finrank ℝ E / 2) * sin (π * α / 2))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero both sides vanish.
    simp [Subsingleton.elim _ (0 : E), finrank_zero_of_subsingleton, hα.ne', Gamma_zero]
  rw [← lintegral_indicator_mul_norm_rpow hα hα2 hr (mem_closedBall_iff_norm.1 hy),
    ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self (μ := (volume : Measure E)) _ y]
  classical
  refine lintegral_congr fun z ↦ ?_
  have hz : y + z ∈ ball a r ↔ 0 < r ^ 2 - ‖y - a + z‖ ^ 2 := by
    rw [mem_ball_iff_norm, sub_pos, sq_lt_sq₀ (norm_nonneg _) hr.le, add_sub_right_comm]
  simp only [indicator_apply, mem_ofPred_eq, hz, add_sub_cancel_left, add_sub_right_comm y z a]
  split_ifs with h
  · rw [ENNReal.ofReal_mul (rpow_nonneg h.le _)]
  · rw [zero_mul]

/-- M. Riesz's integral over a ball converges: for `0 < α < 2` and every pole `y` in the closed ball
`closedBall a r`, the function `(r² - ‖x - a‖²) ^ (-α/2) ‖x - y‖ ^ (α - n)` is integrable on
`ball a r`, where `n = finrank ℝ E`. -/
theorem integrableOn_ball_rpow_mul_norm_sub_rpow {α r : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {a y : E} (hy : y ∈ closedBall a r) :
    IntegrableOn (fun x ↦ (r ^ 2 - ‖x - a‖ ^ 2) ^ (-(α / 2)) * ‖x - y‖ ^ (α - finrank ℝ E))
      (ball a r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_nonneg_integrand α a y r)).1
    (setLIntegral_ball_rpow_mul_norm_sub_rpow hα hα2 hr hy ▸ ENNReal.ofReal_ne_top)

/-- **M. Riesz's integral over a ball** (Landkof, Appendix, (A.1), p. 401): for `0 < α < 2`, every
radius `r > 0` and every pole `y` in the closed ball `closedBall a r`,

`∫_{‖x - a‖ < r} (r² - ‖x - a‖²) ^ (-α/2) ‖x - y‖ ^ (α - n) dx`
`  = π ^ (n/2 + 1) / (Γ(n/2) sin(πα/2))`,

where `n = finrank ℝ E`. The value is the same for all these poles and all positive radii. -/
theorem setIntegral_ball_rpow_mul_norm_sub_rpow {α r : ℝ} (hα : 0 < α) (hα2 : α < 2) (hr : 0 < r)
    {a y : E} (hy : y ∈ closedBall a r) :
    ∫ x in ball a r, (r ^ 2 - ‖x - a‖ ^ 2) ^ (-(α / 2)) * ‖x - y‖ ^ (α - finrank ℝ E) =
      π ^ ((finrank ℝ E : ℝ) / 2 + 1) / (Gamma (finrank ℝ E / 2) * sin (π * α / 2)) := by
  have hsin : 0 < sin (π * α / 2) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  rw [integral_eq_lintegral_of_nonneg_ae (ae_nonneg_integrand α a y r) (by fun_prop),
    setLIntegral_ball_rpow_mul_norm_sub_rpow hα hα2 hr hy, ENNReal.toReal_ofReal (by positivity)]

/-- **The Riesz potential of M. Riesz's density on a ball is constant on the closed ball.** For
`0 < α < 2` and `r > 0`, the measure on `ball a r` with density `(r² - ‖x - a‖²) ^ (-α/2)` has Riesz
potential of order `α` equal to `π ^ (n/2 + 1) / (Γ(n/2) sin(πα/2))` at every point of
`closedBall a r`, including the points of the sphere, where `n = finrank ℝ E`. -/
theorem rieszPotential_withDensity_ball_rpow {α r : ℝ} (hα : 0 < α) (hα2 : α < 2) (hr : 0 < r)
    {a y : E} (hy : y ∈ closedBall a r) :
    rieszPotential ((volume.restrict (ball a r)).withDensity
        fun x ↦ ENNReal.ofReal ((r ^ 2 - ‖x - a‖ ^ 2) ^ (-(α / 2)))) α (fun _ ↦ (1 : ℝ)) y =
      ENNReal.ofReal (π ^ ((finrank ℝ E : ℝ) / 2 + 1) /
        (Gamma (finrank ℝ E / 2) * sin (π * α / 2))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [rieszPotential_def, Subsingleton.elim _ (0 : E), finrank_zero_of_subsingleton, hα,
      Gamma_zero]
  rw [rieszPotential_withDensity_ofReal (by simp) (by fun_prop),
    ← setLIntegral_ball_rpow_mul_norm_sub_rpow hα hα2 hr hy]
  simp only [norm_sub_rev y, mul_comm]

end TauCeti
