/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Markov

/-!
# Integrals of the kernel `t / (1 + t m)`

Let `ν` be a finite measure on `ℝ` and `m` a complex number off the real axis. The kernel
`t ↦ t / (1 + t m)` is bounded by `|Im m|⁻¹`, so it is `ν`-integrable and its modulus lies in
`L²(ν)`. This file computes the imaginary part `-Im m ∫ |t / (1 + t m)|² dν` of its integral,
factors the difference of two such integrals through `m₁ - m₂`, and bounds their mixed integral by
the Cauchy–Schwarz inequality. When `ν` has a finite second moment and `s |m|² ≤ Im m` for some
`s > 0`, it bounds `Im m ∫ |t / (1 + t m)|² dν` by `s⁻¹ ∫ t² dν`.

The integral of the bounded kernel `(1 + t m)⁻¹` is `ν(ℝ) - m ∫ t / (1 + t m) dν`.

Off the real axis, `m ↦ ∫ t / (1 + t m) dν` is complex differentiable with derivative
`-∫ (t / (1 + t m))² dν`, so it is analytic there.

It also treats `z - y ∫ t / (1 + t m) dν`, the right side of Silverstein's equation
`-m⁻¹ = z - y ∫ t / (1 + t m) dν` for the companion transform of a population covariance spectrum.
Its imaginary part is `Im z + y Im m ∫ |t / (1 + t m)|² dν` for a finite measure. For any measure,
`y ≥ 0` and `m` in the closed upper half-plane, this imaginary part is at least `Im z`, so
`z - y ∫ t / (1 + t m) dν` does not vanish when `z` lies in the upper half-plane.

At a real `m ≠ 0` the kernel has the pole `t = -m⁻¹`. If `mᵢ → m` through nonreal numbers and the
kernels `t mᵢ / (1 + t mᵢ)` are bounded in `L²(ν)`, then `ν` has no mass at this pole.

## Main results

* `TauCeti.integrable_mul_inv_one_add_mul`: for measures on `[0, ∞)`, division by `1 + z t`
  preserves integrability when `z` lies in the slit plane.
* `TauCeti.integrable_ofReal_div_one_add_ofReal_mul`,
  `TauCeti.memLp_norm_ofReal_div_one_add_ofReal_mul`: integrability of the kernel.
* `TauCeti.integral_inv_one_add_ofReal_mul`: the integral of `(1 + t m)⁻¹` in terms of the integral
  of the kernel.
* `TauCeti.hasDerivAt_integral_ofReal_div_one_add_ofReal_mul`,
  `TauCeti.analyticOnNhd_integral_ofReal_div_one_add_ofReal_mul`: the derivative of the integral
  in `m`, and its analyticity off the real axis.
* `TauCeti.im_integral_ofReal_div_one_add_ofReal_mul`,
  `TauCeti.im_integral_ofReal_div_one_add_ofReal_mul_nonpos`,
  `TauCeti.im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_nonneg`: the imaginary part of
  its integral, and its sign.
* `TauCeti.integral_sub_integral_ofReal_div_one_add_ofReal_mul`: the difference of two integrals.
* `TauCeti.norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le`: the Cauchy–Schwarz bound.
* `TauCeti.im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_le`: the second-moment bound.
* `TauCeti.im_sub_mul_integral_ofReal_div_one_add_ofReal_mul`,
  `TauCeti.im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul`,
  `TauCeti.sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero`: the imaginary part of
  `z - y ∫ t / (1 + t m) dν`, its lower bound `Im z`, and its nonvanishing in the upper
  half-plane.
* `TauCeti.ae_one_add_ofReal_mul_ne_zero_of_tendsto`: an `L²` bound for the kernels excludes an
  atom of `ν` at the pole of the limiting kernel.
-/

public section

open MeasureTheory Complex

namespace TauCeti

variable {ν : Measure ℝ} {z m m₁ m₂ : ℂ}

/-- Off the cut, a function integrable against a measure on `[0, ∞)` stays integrable when divided
by `1 + z u`. -/
theorem integrable_mul_inv_one_add_mul (hpos : ∀ᵐ u ∂ν, 0 ≤ u) (hz : z ∈ slitPlane) {g : ℝ → ℂ}
    (hg : Integrable g ν) : Integrable (fun u ↦ g u * (1 + z * u)⁻¹) ν := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_inv_ofReal_add_le (inv_mem_slitPlane_iff.2 hz)
  refine hg.mul_bdd (c := ‖z⁻¹‖ * C) (by fun_prop) ?_
  filter_upwards [hpos] with u hu
  rw [inv_one_add_mul_eq (slitPlane_ne_zero hz), norm_mul, add_comm z⁻¹]
  gcongr
  exact (hbound u hu).trans (mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀ (by linarith)))

/-- For a finite measure `ν` and `m` off the real axis, `t ↦ t / (1 + t m)` is `ν`-integrable. -/
theorem integrable_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν :=
  Integrable.of_bound
    (continuous_ofReal.div (by fun_prop)
      fun t ↦ slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm t)).aestronglyMeasurable
    _ (ae_of_all _ (Complex.norm_ofReal_div_one_add_ofReal_mul_le hm))

/-- For a finite measure `ν` and `m` off the real axis,
`∫ (1 + t m)⁻¹ dν = ν(ℝ) - m ∫ t / (1 + t m) dν`. -/
theorem integral_inv_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    ∫ t, (1 + (t : ℂ) * m)⁻¹ ∂ν = ν.real Set.univ - m * ∫ t, (t : ℂ) / (1 + t * m) ∂ν := by
  have h (t : ℝ) : (1 + (t : ℂ) * m)⁻¹ = 1 - m * ((t : ℂ) / (1 + t * m)) := by
    have := slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm t)
    field_simp
    ring
  simp_rw [h]
  rw [integral_sub (integrable_const _)
    ((integrable_ofReal_div_one_add_ofReal_mul hm).const_mul _), integral_const_mul]
  simp

/-- For a finite measure `ν` and `m` off the real axis, `t ↦ |t / (1 + t m)|` is in `L²(ν)`. -/
theorem memLp_norm_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    MemLp (fun t : ℝ ↦ ‖(t : ℂ) / (1 + t * m)‖) 2 ν :=
  MemLp.of_bound (integrable_ofReal_div_one_add_ofReal_mul hm).1.norm _
    (ae_of_all _ fun t ↦ by
      simpa using Complex.norm_ofReal_div_one_add_ofReal_mul_le hm t)

/-- For a finite measure `ν` and `m` off the real axis, `m ↦ ∫ t / (1 + t m) dν(t)` is complex
differentiable at `m`, with derivative `-∫ (t / (1 + t m))² dν(t)`. -/
theorem hasDerivAt_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    HasDerivAt (fun m ↦ ∫ t, (t : ℂ) / (1 + t * m) ∂ν)
      (-∫ t, ((t : ℂ) / (1 + t * m)) ^ 2 ∂ν) m := by
  -- On the neighbourhood `|Im x| > |Im m| / 2` of `m` the derivative of the kernel is bounded by
  -- `(2 / |Im m|)²`.
  set s : Set ℂ := {x | |m.im| / 2 < |x.im|}
  have hs : s ∈ nhds m := (isOpen_lt continuous_const
    (continuous_abs.comp Complex.continuous_im)).mem_nhds (half_lt_self (abs_pos.2 hm))
  have hs0 {x : ℂ} (hx : x ∈ s) : x.im ≠ 0 :=
    abs_pos.1 ((half_pos (abs_pos.2 hm)).trans hx)
  have hne {x : ℂ} (hx : x.im ≠ 0) (t : ℝ) : (1 : ℂ) + t * x ≠ 0 :=
    slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hx t)
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x (t : ℝ) ↦ (t : ℂ) / (1 + t * x))
    (F' := fun x (t : ℝ) ↦ -((t : ℂ) / (1 + t * x)) ^ 2)
    (bound := fun _ ↦ (2 / |m.im|) ^ 2) hs
    (Filter.eventually_of_mem hs fun x hx ↦
      (integrable_ofReal_div_one_add_ofReal_mul (ν := ν) (hs0 hx)).1)
    (integrable_ofReal_div_one_add_ofReal_mul hm)
    ((integrable_ofReal_div_one_add_ofReal_mul (ν := ν) hm).1.pow 2).neg
    (ae_of_all _ fun t x hx ↦ ?_) (integrable_const _)
    (ae_of_all _ fun t x hx ↦ ?_)).2
  · rw [norm_neg, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _)
      ((Complex.norm_ofReal_div_one_add_ofReal_mul_le (hs0 hx) t).trans ?_) 2
    have hx' : |m.im| / 2 < |x.im| := hx
    rw [inv_le_iff_one_le_mul₀ (abs_pos.2 (hs0 hx)), div_mul_eq_mul_div,
      le_div_iff₀ (abs_pos.2 hm), one_mul]
    linarith
  · have h1 : HasDerivAt (fun x : ℂ ↦ 1 + t * x) t x := by
      simpa using ((hasDerivAt_id x).const_mul (t : ℂ)).const_add 1
    refine ((hasDerivAt_const x (t : ℂ)).div h1 (hne (hs0 hx) t)).congr_deriv ?_
    rw [div_pow]
    ring

/-- For a finite measure `ν`, `m ↦ ∫ t / (1 + t m) dν(t)` is analytic off the real axis. -/
theorem analyticOnNhd_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] :
    AnalyticOnNhd ℂ (fun m ↦ ∫ t, (t : ℂ) / (1 + t * m) ∂ν) {m | m.im ≠ 0} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hm ↦ (hasDerivAt_integral_ofReal_div_one_add_ofReal_mul hm).differentiableAt
      |>.differentiableWithinAt)
    (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- The imaginary part of `∫ t / (1 + t m) dν` is `-Im m ∫ |t / (1 + t m)|² dν`. -/
theorem im_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (m : ℂ) :
    (∫ t, (t : ℂ) / (1 + t * m) ∂ν).im = -m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν := by
  by_cases hf : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν
  · have h := (integral_im hf).symm
    simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_div_one_add_ofReal_mul] at h
    rw [h, integral_const_mul]
  · -- Off the real axis the kernel is integrable, so here `m` is real and both sides vanish.
    have hm : m.im = 0 := not_not.1 fun hm ↦ hf (integrable_ofReal_div_one_add_ofReal_mul hm)
    rw [integral_undef hf, zero_im, hm, neg_zero, zero_mul]

/-- For `m` in the closed upper half-plane, `∫ t / (1 + t m) dν` lies in the closed lower
half-plane. -/
theorem im_integral_ofReal_div_one_add_ofReal_mul_nonpos (hm : 0 ≤ m.im) :
    (∫ t, (t : ℂ) / (1 + t * m) ∂ν).im ≤ 0 := by
  by_cases hf : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν
  · have h := (integral_im hf).symm
    simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_div_one_add_ofReal_mul] at h
    rw [h]
    exact integral_nonpos fun t ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hm) (sq_nonneg _)
  · rw [integral_undef hf, zero_im]

/-- For `m` in the closed upper half-plane, `Im m ∫ |t / (1 + t m)|² dν ≥ 0`. For a finite
measure this quantity is `-Im ∫ t / (1 + t m) dν`. -/
theorem im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_nonneg (hm : 0 ≤ m.im) :
    0 ≤ m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν :=
  mul_nonneg hm (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The difference of `∫ t / (1 + t m) dν` at two points off the real axis factors through the
difference of the points:
`∫ t / (1 + t m₁) dν - ∫ t / (1 + t m₂) dν = -(m₁ - m₂) ∫ t / (1 + t m₁) · t / (1 + t m₂) dν`. -/
theorem integral_sub_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν]
    (hm₁ : m₁.im ≠ 0) (hm₂ : m₂.im ≠ 0) :
    ∫ t, (t : ℂ) / (1 + t * m₁) ∂ν - ∫ t, (t : ℂ) / (1 + t * m₂) ∂ν =
      -(m₁ - m₂) * ∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν := by
  rw [← integral_sub (integrable_ofReal_div_one_add_ofReal_mul hm₁)
    (integrable_ofReal_div_one_add_ofReal_mul hm₂), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [div_sub_div _ _ (slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm₁ t))
    (slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm₂ t)), div_mul_div_comm,
    mul_div_assoc']
  congr 1
  ring

/-- The Cauchy–Schwarz inequality for the integrands `t / (1 + t mᵢ)`:
`|∫ t / (1 + t m₁) · t / (1 + t m₂) dν|² ≤ ∫ |t / (1 + t m₁)|² dν ∫ |t / (1 + t m₂)|² dν`. -/
theorem norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le [IsFiniteMeasure ν]
    (hm₁ : m₁.im ≠ 0) (hm₂ : m₂.im ≠ 0) :
    ‖∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν‖ ^ 2 ≤
      (∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ ^ 2 ∂ν) * ∫ t, ‖(t : ℂ) / (1 + t * m₂)‖ ^ 2 ∂ν := by
  calc _ ≤ (∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ * ‖(t : ℂ) / (1 + t * m₂)‖ ∂ν) ^ 2 := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul])
    _ ≤ _ := sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_norm_ofReal_div_one_add_ofReal_mul hm₁)
        (memLp_norm_ofReal_div_one_add_ofReal_mul hm₂)

/-- If `ν` has a finite second moment and `s |m|² ≤ Im m` for some `s > 0`, then
`Im m ∫ |t / (1 + t m)|² dν ≤ s⁻¹ ∫ t² dν`. -/
theorem im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_le
    (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) {s : ℝ} (hs : 0 < s) (hP : s * ‖m‖ ^ 2 ≤ m.im) :
    m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν ≤ (∫ t, t ^ 2 ∂ν) / s := by
  have hM : 0 ≤ ∫ t, t ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rcases ((by positivity : 0 ≤ s * ‖m‖ ^ 2).trans hP).eq_or_lt with hm | hm
  · rw [← hm, zero_mul]
    positivity
  have hpt (t : ℝ) : m.im ^ 2 * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ≤ ‖m‖ ^ 2 * t ^ 2 := by
    calc m.im ^ 2 * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 = (|m.im| * ‖(t : ℂ) / (1 + t * m)‖) ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ (‖m‖ * |t|) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (Complex.abs_im_mul_norm_ofReal_div_one_add_ofReal_mul_le m t) 2
      _ = ‖m‖ ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
  have hle : m.im ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν ≤ ‖m‖ ^ 2 * ∫ t, t ^ 2 ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hν.const_mul _)
      (ae_of_all _ hpt)
  rw [le_div_iff₀ hs]
  have h2 : ‖m‖ ^ 2 * (∫ t, t ^ 2 ∂ν) * s ≤ m.im * ∫ t, t ^ 2 ∂ν := by
    nlinarith [mul_le_mul_of_nonneg_right hP hM]
  nlinarith

/-- The imaginary part of `z - y ∫ t / (1 + t m) dν` is `Im z + y Im m ∫ |t / (1 + t m)|² dν`. -/
theorem im_sub_mul_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (z : ℂ) (y : ℝ)
    (m : ℂ) :
    (z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν).im =
      z.im + y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by
  rw [sub_im, im_ofReal_mul, im_integral_ofReal_div_one_add_ofReal_mul]
  ring

/-- For `y ≥ 0` and `m` in the closed upper half-plane, the imaginary part of
`z - y ∫ t / (1 + t m) dν` is at least `Im z`. -/
theorem im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul {y : ℝ} (hy : 0 ≤ y)
    (hm : 0 ≤ m.im) : z.im ≤ (z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν).im := by
  rw [sub_im, im_ofReal_mul, le_sub_self_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hy (im_integral_ofReal_div_one_add_ofReal_mul_nonpos hm)

/-- For `y ≥ 0`, `z` in the upper half-plane and `m` in the closed upper half-plane,
`z - y ∫ t / (1 + t m) dν ≠ 0`, since its imaginary part is at least `Im z`. -/
theorem sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero {y : ℝ} (hy : 0 ≤ y)
    (hz : 0 < z.im) (hm : 0 ≤ m.im) :
    z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν ≠ 0 := fun h ↦
  (hz.trans_le (im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul (ν := ν) hy hm)).ne'
    (by rw [h, zero_im])

open Filter Topology in
/-- If nonreal numbers `mᵢ` tend to `m` and the kernels `t mᵢ / (1 + t mᵢ)` are bounded in `L²(ν)`,
then `ν` has no mass at a pole of the kernel at `m`: `1 + t m ≠ 0` for `ν`-almost every `t`. -/
theorem ae_one_add_ofReal_mul_ne_zero_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ms : ι → ℂ}
    {C : ℝ} (him : ∀ᶠ i in l, (ms i).im ≠ 0)
    (hmem : ∀ᶠ i in l, MemLp (fun t : ℝ ↦ (t : ℂ) * ms i / (1 + t * ms i)) 2 ν)
    (hC : ∀ᶠ i in l, ∫ t, ‖(t : ℂ) * ms i / (1 + t * ms i)‖ ^ 2 ∂ν ≤ C)
    (hlim : Tendsto ms l (𝓝 m)) : ∀ᵐ t : ℝ ∂ν, 1 + (t : ℂ) * m ≠ 0 := by
  -- There is at most one pole `t₀`; the kernels at `mᵢ` tend to infinity there.
  by_cases hex : ∃ t₀ : ℝ, 1 + (t₀ : ℂ) * m = 0
  swap
  · exact .of_forall fun t ht ↦ hex ⟨t, ht⟩
  obtain ⟨t₀, ht₀⟩ := hex
  have ht₀m : (t₀ : ℂ) * m = -1 := by linear_combination ht₀
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at ht₀
  have hne {i : ι} (hi : (ms i).im ≠ 0) : 1 + (t₀ : ℂ) * ms i ≠ 0 :=
    slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hi t₀)
  have htop : Tendsto (fun i ↦ ‖(t₀ : ℂ) * ms i / (1 + t₀ * ms i)‖ ^ 2) l atTop := by
    have hden : Tendsto (fun i ↦ 1 + (t₀ : ℂ) * ms i) l (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨ht₀ ▸ (hlim.const_mul _).const_add 1, him.mono fun _ ↦ hne⟩
    have hnum : Tendsto (fun i ↦ ‖(t₀ : ℂ) * ms i‖) l (𝓝 1) := by
      simpa only [ht₀m, norm_neg, norm_one] using (hlim.const_mul (t₀ : ℂ)).norm
    refine (tendsto_pow_atTop two_ne_zero).comp ?_
    simp_rw [div_eq_mul_inv, norm_mul _ (_)⁻¹]
    exact hnum.pos_mul_atTop one_pos (tendsto_norm_inv_nhdsNE_zero_atTop.comp hden)
  -- The mass at `t₀` is finite, since a kernel in `L²(ν)` does not vanish there.
  have hfin : ν {t₀} ≠ ⊤ := fun h ↦ by
    obtain ⟨i, hi, hi0⟩ := (hmem.and (htop.eventually_gt_atTop 0)).exists
    exact not_integrable_of_measure_singleton_eq_top h hi0.ne' (hi.integrable_norm_pow two_ne_zero)
  have hν : ν.real {t₀} = 0 := by
    by_contra h
    have hpos : 0 < ν.real {t₀} := measureReal_nonneg.lt_of_ne' h
    obtain ⟨i, hgt, hi, hle⟩ :=
      ((htop.eventually_gt_atTop (C / ν.real {t₀})).and (hmem.and hC)).exists
    have h1 := measureReal_singleton_mul_le_integral (.of_forall fun _ ↦ sq_nonneg _)
      (hi.integrable_norm_pow two_ne_zero) t₀
    exact ((div_lt_iff₀' hpos).1 hgt).not_ge (h1.trans hle)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff hfin).1 hν)] with t ht h
  refine ht (Set.mem_singleton_iff.2 (ofReal_injective (mul_right_cancel₀ hm0 ?_)))
  linear_combination h - ht₀

end TauCeti
