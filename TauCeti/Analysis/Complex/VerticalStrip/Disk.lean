/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# The unit strip onto the unit disc

For `0 < θ < 1`, the map

`stripToDisk θ z = (exp (π i z) - exp (π i θ)) / (exp (π i z) - exp (-π i θ))`

is holomorphic at every point of the closed strip `0 ≤ re z ≤ 1`, sends the closed strip into the
closed unit disc, sends `θ` to the centre `0` and sends both boundary lines `re z = 0` and
`re z = 1` to the unit circle. It is the composition of `z ↦ exp (π i z)`, which maps the closed
strip into the closed upper half-plane, with the Möbius transformation of the upper half-plane onto
the disc that sends `exp (π i θ)` to `0`.

Through this map, the Poisson integral of the unit disc at the centre gives the harmonic measure
of the strip seen from `θ`. For continuous data `φ` on the unit circle, the exponential of minus
the Herglotz–Riesz integral of `φ`, evaluated at a dilation `r • stripToDisk θ z` with `r < 1`
close to one, is a bounded holomorphic function on the strip of modulus at most
`exp (η - φ (stripToDisk θ z))` on both boundary lines and of modulus `exp (-⨍ φ)` at `θ`, where
`⨍ φ` is the circle average of `φ`. Multiplying strip functions by it transports bounds on their
boundary lines to the circle.

## Main statements

* `TauCeti.Complex.HadamardThreeLines.stripToDisk_self`: `θ` is sent to `0`.
* `TauCeti.Complex.HadamardThreeLines.differentiableAt_stripToDisk`: holomorphy at every point of
  the closed strip.
* `TauCeti.Complex.HadamardThreeLines.norm_stripToDisk_le_one`: the closed strip is sent into the
  closed unit disc.
* `TauCeti.Complex.HadamardThreeLines.norm_stripToDisk_mul_I`,
  `TauCeti.Complex.HadamardThreeLines.norm_stripToDisk_one_add_mul_I`: the two boundary lines are
  sent to the unit circle.
* `TauCeti.Complex.HadamardThreeLines.exists_diffContOnCl_norm_le_exp_sub_stripToDisk`: bounded
  holomorphic multipliers on the strip with prescribed modulus on the boundary lines, up to a
  factor `exp η`, and modulus `exp (-⨍ φ)` at `θ`.
-/

public section

open Complex Complex.HadamardThreeLines Metric Set
open scoped Real Topology

namespace TauCeti.Complex.HadamardThreeLines

variable {θ : ℝ} {z : ℂ}

/-- The conformal map `z ↦ (exp (π i z) - exp (π i θ)) / (exp (π i z) - exp (-π i θ))` of the
strip `0 ≤ re z ≤ 1` into the unit disc, sending `θ` to `0` (for `0 < θ < 1`). -/
noncomputable def stripToDisk (θ : ℝ) (z : ℂ) : ℂ :=
  (exp (π * I * z) - exp (π * I * θ)) / (exp (π * I * z) - exp (-(π * I * θ)))

theorem stripToDisk_def (θ : ℝ) (z : ℂ) :
    stripToDisk θ z =
      (exp (π * I * z) - exp (π * I * θ)) / (exp (π * I * z) - exp (-(π * I * θ))) := by
  rw [stripToDisk]

/-- The point `θ` is sent to the centre of the disc. -/
@[simp]
theorem stripToDisk_self (θ : ℝ) : stripToDisk θ θ = 0 := by
  simp [stripToDisk]

/-- On the closed strip, `exp (π i z)` lies in the closed upper half-plane. -/
theorem im_exp_pi_mul_I_mul_nonneg (hz : z ∈ verticalClosedStrip 0 1) :
    0 ≤ (exp (π * I * z)).im := by
  have hre : z.re ∈ Icc (0 : ℝ) 1 := hz
  rw [exp_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
    simp only [mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im] <;>
    nlinarith [hre.1, hre.2, Real.pi_pos]

private theorem exp_neg_pi_mul_I_mul_re (θ : ℝ) :
    (exp (-(π * I * θ))).re = Real.cos (π * θ) := by
  simp [exp_re, mul_re, mul_im]

private theorem exp_neg_pi_mul_I_mul_im (θ : ℝ) :
    (exp (-(π * I * θ))).im = -Real.sin (π * θ) := by
  simp [exp_im, mul_re, mul_im, Real.sin_neg]

private theorem exp_pi_mul_I_mul_re (θ : ℝ) : (exp (π * I * θ)).re = Real.cos (π * θ) := by
  simp [exp_re, mul_re, mul_im]

private theorem exp_pi_mul_I_mul_im (θ : ℝ) : (exp (π * I * θ)).im = Real.sin (π * θ) := by
  simp [exp_im, mul_re, mul_im]

/-- The denominator of `stripToDisk θ` does not vanish on the closed strip: its imaginary part is
at least `sin (π θ) > 0`. -/
private theorem exp_pi_mul_I_mul_sub_exp_ne_zero (hθ : θ ∈ Ioo 0 1)
    (hz : z ∈ verticalClosedStrip 0 1) : exp (π * I * z) - exp (-(π * I * θ)) ≠ 0 := by
  have hs : 0 < Real.sin (π * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [hθ.2, Real.pi_pos])
  intro h
  have him := congrArg Complex.im h
  rw [sub_im, exp_neg_pi_mul_I_mul_im, zero_im] at him
  linarith [im_exp_pi_mul_I_mul_nonneg hz]

/-- `stripToDisk θ` is holomorphic at every point of the closed strip. -/
theorem differentiableAt_stripToDisk (hθ : θ ∈ Ioo 0 1) (hz : z ∈ verticalClosedStrip 0 1) :
    DifferentiableAt ℂ (stripToDisk θ) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => exp (π * I * w)) z := by fun_prop
  exact (hd.sub_const _).div (hd.sub_const _) (exp_pi_mul_I_mul_sub_exp_ne_zero hθ hz)

/-- The squared distances from `w` to `exp (π i θ)` and to its conjugate `exp (-π i θ)` differ
by `4 sin (π θ) im w`. -/
private theorem norm_sub_exp_sq_add (θ : ℝ) (w : ℂ) :
    ‖w - exp (π * I * θ)‖ ^ 2 + 4 * Real.sin (π * θ) * w.im =
      ‖w - exp (-(π * I * θ))‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, exp_pi_mul_I_mul_re, exp_pi_mul_I_mul_im, exp_neg_pi_mul_I_mul_re,
    exp_neg_pi_mul_I_mul_im]
  ring

/-- `stripToDisk θ` sends the closed strip into the closed unit disc. -/
theorem norm_stripToDisk_le_one (hθ : θ ∈ Ioo 0 1) (hz : z ∈ verticalClosedStrip 0 1) :
    ‖stripToDisk θ z‖ ≤ 1 := by
  have hs : 0 ≤ Real.sin (π * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hθ.1, Real.pi_pos])
      (by nlinarith [hθ.2, Real.pi_pos])
  rw [stripToDisk, norm_div, div_le_one (norm_pos_iff.2 (exp_pi_mul_I_mul_sub_exp_ne_zero hθ hz)),
    ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    ← norm_sub_exp_sq_add θ (exp (π * I * z))]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) hs) (im_exp_pi_mul_I_mul_nonneg hz))

/-- Where `exp (π i z)` is real, `stripToDisk θ z` lies on the unit circle. -/
private theorem norm_stripToDisk_of_im_eq_zero (hθ : θ ∈ Ioo 0 1)
    (hz : z ∈ verticalClosedStrip 0 1) (him : (exp (π * I * z)).im = 0) :
    ‖stripToDisk θ z‖ = 1 := by
  have hsq := norm_sub_exp_sq_add θ (exp (π * I * z))
  rw [him, mul_zero, add_zero] at hsq
  rw [stripToDisk, norm_div, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq,
    div_self (norm_ne_zero_iff.2 (exp_pi_mul_I_mul_sub_exp_ne_zero hθ hz))]

/-- `stripToDisk θ` sends the line `re z = 0` to the unit circle. -/
theorem norm_stripToDisk_mul_I (hθ : θ ∈ Ioo 0 1) (t : ℝ) : ‖stripToDisk θ (t * I)‖ = 1 :=
  norm_stripToDisk_of_im_eq_zero hθ (by simp [verticalClosedStrip])
    (by simp [exp_im, mul_re, mul_im])

/-- `stripToDisk θ` sends the line `re z = 1` to the unit circle. -/
theorem norm_stripToDisk_one_add_mul_I (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    ‖stripToDisk θ (1 + t * I)‖ = 1 :=
  norm_stripToDisk_of_im_eq_zero hθ (by simp [verticalClosedStrip])
    (by simp [exp_im, mul_re, mul_im])

/-- On the open unit disc, the Herglotz–Riesz integral of continuous data `φ` on the unit circle is
holomorphic, and its real part is the Poisson integral of `φ`. -/
private theorem herglotzRiesz_differentiableAt_and_re_eq {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (sphere 0 |1|)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ
        (fun w ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (φ ζ : ℂ)) 0 1) w ∧
      (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (φ ζ : ℂ)) 0 1).re =
        TauCeti.planarPoissonIntegral φ 0 1 w := by
  have hnot : w ∉ sphere (0 : ℂ) |1| := by
    simpa using Set.disjoint_right.mp sphere_disjoint_ball hw
  exact ⟨(differentiableOn_circleAverage_herglotzRieszKernel_smul
      (continuous_ofReal.comp_continuousOn hφ).circleIntegrable').differentiableAt
      (isClosed_sphere.isOpen_compl.mem_nhds hnot),
    (TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul
      hφ.circleIntegrable' hnot).symm⟩

/-- For continuous data `φ` on the unit circle, some radius `r < 1` makes the Poisson integral of
`φ` at `r • ζ` uniformly `η`-close to `φ ζ` on the unit circle. -/
private theorem exists_dist_planarPoissonIntegral_smul_lt {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (sphere 0 |1|)) {η : ℝ} (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : ℂ) 1,
      dist (φ ζ) (TauCeti.planarPoissonIntegral φ 0 1 (r • ζ)) < η := by
  have h := Metric.tendstoUniformlyOn_iff.1
    (TauCeti.tendstoUniformlyOn_planarPoissonIntegral_smul one_ne_zero hφ) η hη
  simp only [zero_add, sub_zero, abs_one] at h
  exact (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one) |>.and h).exists

/-- **Multipliers with prescribed boundary modulus.** Let `0 < θ < 1`, let `φ` be continuous on the
unit circle and `η > 0`. There is a function `m`, holomorphic on the open strip `0 < re z < 1`,
continuous and bounded on its closure, with `‖m z‖ ≤ exp (η - φ (stripToDisk θ z))` on the two
boundary lines and `‖m θ‖ = exp (-⨍ φ)`, where `⨍ φ` is the average of `φ` over the unit circle. -/
theorem exists_diffContOnCl_norm_le_exp_sub_stripToDisk (hθ : θ ∈ Ioo 0 1) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (sphere 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℂ → ℂ, DiffContOnCl ℂ m (verticalStrip 0 1) ∧
      (∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖m z‖ ≤ K) ∧
      (∀ t : ℝ, ‖m (t * I)‖ ≤ Real.exp (η - φ (stripToDisk θ (t * I)))) ∧
      (∀ t : ℝ, ‖m (1 + t * I)‖ ≤ Real.exp (η - φ (stripToDisk θ (1 + t * I)))) ∧
      ‖m θ‖ = Real.exp (-Real.circleAverage φ 0 1) := by
  -- Take `m z = exp (-H (r • stripToDisk θ z))`, where `H` is the Herglotz–Riesz integral of `φ`,
  -- whose real part is the Poisson integral `P` of `φ`, and `r < 1` makes `P (r • ζ)` uniformly
  -- `η`-close to `φ ζ` on the unit circle.
  have hφ' : ContinuousOn φ (sphere 0 |1|) := by simpa using hφ
  set H : ℂ → ℂ := fun w ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (φ ζ : ℂ)) 0 1
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_dist_planarPoissonIntegral_smul_lt hφ' hη
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hφ
  have hball (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) : r • stripToDisk θ z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (norm_stripToDisk_le_one hθ hz)).trans_lt hr1
  have hnorm (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      ‖exp (-H (r • stripToDisk θ z))‖ =
        Real.exp (-TauCeti.planarPoissonIntegral φ 0 1 (r • stripToDisk θ z)) := by
    rw [norm_exp, neg_re, (herglotzRiesz_differentiableAt_and_re_eq hφ' (hball z hz)).2]
  have hline (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) (hz1 : ‖stripToDisk θ z‖ = 1) :
      ‖exp (-H (r • stripToDisk θ z))‖ ≤ Real.exp (η - φ (stripToDisk θ z)) := by
    rw [hnorm z hz, Real.exp_le_exp]
    have := hr _ (mem_sphere_zero_iff_norm.2 hz1)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  refine ⟨fun z ↦ exp (-H (r • stripToDisk θ z)), ?_, ⟨Real.exp C, fun z hz ↦ ?_⟩,
    fun t ↦ hline _ (by simp [verticalClosedStrip]) (norm_stripToDisk_mul_I hθ t),
    fun t ↦ hline _ (by simp [verticalClosedStrip]) (norm_stripToDisk_one_add_mul_I hθ t), ?_⟩
  · refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [TauCeti.Complex.HadamardThreeLines.closure_verticalStrip zero_lt_one] at hz
    exact (((herglotzRiesz_differentiableAt_and_re_eq hφ' (hball z hz)).1.comp z
      ((differentiableAt_stripToDisk hθ hz).const_smul r)).neg.cexp).differentiableWithinAt
  · -- The Poisson integral of `φ` is at least the lower bound `-C` of `φ`.
    rw [hnorm z hz, Real.exp_le_exp, neg_le]
    have hz' : r • stripToDisk θ z ∈ ball (0 : ℂ) |1| := by rw [abs_one]; exact hball z hz
    rw [← TauCeti.planarPoissonIntegral_const hz' (-C)]
    refine TauCeti.planarPoissonIntegral_mono continuousOn_const.circleIntegrable'
      hφ'.circleIntegrable' hz' fun ζ hζ ↦ ?_
    have := hC ζ (by simpa using hζ)
    rw [Real.norm_eq_abs, abs_le] at this
    exact this.1
  · simp only
    rw [stripToDisk_self, smul_zero, norm_exp, neg_re,
      (herglotzRiesz_differentiableAt_and_re_eq hφ' (mem_ball_self one_pos)).2,
      TauCeti.planarPoissonIntegral_self φ 0 one_ne_zero]

end TauCeti.Complex.HadamardThreeLines
