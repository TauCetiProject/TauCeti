/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex rays and exponential images of strips

This file records neighbourhoods and powers on rays `r e^{iy}`, continuity of restrictions to
rays, and the exponential map from horizontal strips to sectors. These facts support rotation
of Laplace integrals in logarithmic coordinates.

The sector and strip lemmas are adapted from the ray Laplace development of B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMFMathlib/Analysis/Integral/RayLaplace.lean`.
-/

public section

open Set Filter Real
open scoped Topology Interval

namespace Complex

/-- The real part of `e^{ζ + iu}` is `e^{Re ζ} cos (Im ζ + u)`. -/
theorem re_exp_add_mul_I (ζ : ℂ) (u : ℝ) :
    (exp (ζ + u * I)).re = Real.exp ζ.re * Real.cos (ζ.im + u) := by
  simp [exp_re]

/-- The norm of `r e^{iy}` is `r` for `r ≥ 0`. -/
theorem norm_ofReal_mul_exp_mul_I {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    ‖(r : ℂ) * exp (y * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- Restricting a function differentiable at every point of a ray to its positive radial
parameter gives a continuous function. -/
theorem continuousOn_ray_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {θ : ℝ}
    (hd : ∀ r : ℝ, 0 < r → DifferentiableAt ℂ f (r * exp (θ * I))) :
    ContinuousOn (fun r : ℝ => f (r * exp (θ * I))) (Ioi 0) := fun r hr =>
  ((hd r hr).continuousAt.comp (f := fun r : ℝ => (r : ℂ) * exp (θ * I))
    (by fun_prop)).continuousWithinAt

/-- Principal complex powers on the ray of angle `θ ∈ (-π, π]` separate into their radial and
angular factors. -/
theorem ofReal_mul_exp_cpow {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Ioc (-π) π) (β : ℂ) :
    ((r : ℂ) * exp (θ * I)) ^ β = (r : ℂ) ^ β * exp (θ * I * β) := by
  rw [ofReal_mul_cpow hr, TauCeti.exp_cpow (by simpa using hθ.1) (by simpa using hθ.2), mul_comm β]

/-- A point `r e^{iy}` with `r > 0` and `y ∈ (α₁, α₂)` lies in the sector `α₁ < arg t < α₂`, which
is a neighbourhood of it when `-π ≤ α₁` and `α₂ ≤ π`. -/
theorem sector_mem_nhds {α₁ α₂ r y : ℝ} (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π) (hr : 0 < r)
    (hy : y ∈ Ioo α₁ α₂) :
    {t : ℂ | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂} ∈ 𝓝 ((r : ℂ) * exp (y * I)) := by
  have harg : arg ((r : ℂ) * exp (y * I)) = y := by
    rw [arg_ofReal_mul hr, arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hne : (r : ℂ) * exp (y * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have hc := continuousAt_arg (mem_slitPlane_iff_arg.mpr ⟨by linarith [hy.2], hne⟩)
  have hI : Ioo α₁ α₂ ∈ 𝓝 (arg ((r : ℂ) * exp (y * I))) := by
    rw [harg]
    exact Ioo_mem_nhds hy.1 hy.2
  filter_upwards [isOpen_ne.mem_nhds hne, hc.eventually hI] with t ht ht'
  exact ⟨ht, ht'⟩

/-- If `|Im ζ + θ| < π/2` and `|Im ζ + θ'| < π/2`, the real part of `e^{ζ + iu}` for `u`
between `θ` and `θ'` is at least the smaller endpoint value, by concavity of the cosine. -/
theorem min_re_exp_add_mul_I_le {ζ : ℂ} {θ θ' u : ℝ} (hθ : |ζ.im + θ| < π / 2)
    (hθ' : |ζ.im + θ'| < π / 2) (hu : u ∈ [[θ, θ']]) :
    min (exp (ζ + θ * I)).re (exp (ζ + θ' * I)).re ≤ (exp (ζ + u * I)).re := by
  have hmem (v : ℝ) (hv : |ζ.im + v| < π / 2) : ζ.im + v ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(abs_lt.mp hv).1.le, (abs_lt.mp hv).2.le⟩
  have hseg : ζ.im + u ∈ segment ℝ (ζ.im + θ) (ζ.im + θ') := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    rcases Set.mem_uIcc.mp hu with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have h := strictConcaveOn_cos_Icc.concaveOn.min_le_of_mem_segment (hmem θ hθ) (hmem θ' hθ') hseg
  simp only [re_exp_add_mul_I]
  rw [← mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- On the closed strip `|Im ζ + θ| ≤ π/2 - δ` with `δ > -π/2`, `Im (ζ + iθ) ∈ (-π, π]`. -/
theorem eventually_im_add_mul_I_mem_Ioc {θ δ : ℝ} (hδ : -(π / 2) < δ) :
    ∀ᶠ ζ in comap Complex.re atTop ⊓ 𝓟 {ζ : ℂ | |ζ.im + θ| ≤ π / 2 - δ},
      -π < (ζ + θ * I).im ∧ (ζ + θ * I).im ≤ π := by
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have := abs_le.mp (by simpa only [Set.mem_ofPred_eq] using hζ)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one]
  constructor <;> linarith [Real.pi_pos]

/-- The map `ζ ↦ e^{ζ + iθ}` sends `Re ζ → ∞` in the strip `|Im ζ + θ| ≤ π/2 - δ` to `w → ∞` in
the sector `|arg w| ≤ π/2 - δ`. -/
theorem tendsto_exp_add_mul_I (θ δ : ℝ) :
    Tendsto (fun ζ => exp (ζ + θ * I))
      (comap Complex.re atTop ⊓ 𝓟 {ζ : ℂ | |ζ.im + θ| ≤ π / 2 - δ})
      (Bornology.cobounded ℂ ⊓ 𝓟 {w | |arg w| ≤ π / 2 - δ}) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · simpa [norm_exp] using tendsto_comap.mono_left inf_le_left
  rcases le_or_gt δ (-(π / 2)) with hδ | hδ
  · refine Eventually.of_forall fun ζ => ?_
    simp only [Set.mem_ofPred_eq]
    exact (abs_arg_le_pi (exp (ζ + θ * I))).trans (by linarith)
  filter_upwards [eventually_im_add_mul_I_mem_Ioc hδ,
    mem_inf_of_right (mem_principal_self _)] with ζ hζ hζ'
  rw [← log_im, log_exp hζ.1 hζ.2]
  simpa using hζ'

end Complex
