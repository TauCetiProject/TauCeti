/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The elementary boundary layer

For `ε u'' + u' = f` on `[0, 1]`, the outer solution plus the decaying exponential
layer has error at most `ε (M + |A₀ - u₀ 0|)` when `|f'| ≤ M` in the interior.
The convection stability estimate controls the composite error by its residual and endpoint
values; the exponential correction cancels the leading mismatch at the left endpoint.

## References

H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
Differential Equations*, 2nd ed., 2008, Part I, §1.1, Theorem 1.4, pp. 14–15 (case `m = 0`).
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {ε : ℝ} {u : ℝ → ℝ}

/-- The derivative of the decaying exponential layer. -/
private theorem hasDerivAt_exp_neg_div (ε y : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-y / ε)) (-(Real.exp (-y / ε) / ε)) y :=
  ((hasDerivAt_neg y).div_const ε).exp.congr_deriv (by ring)

/-- The derivative of the composite, using continuity only on the closed interval. -/
private theorem hasDerivAt_elementaryComposite {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (ε c A : ℝ)
    (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ A - (∫ s in y..1, f s) + c * Real.exp (-y / ε))
      (f y + c * (-(Real.exp (-y / ε) / ε))) y := by
  have hfc := hf.continuousAt (Icc_mem_nhds hy.1 hy.2)
  have h₁ : HasDerivAt (fun y ↦ ∫ s in y..1, f s) (-f y) y :=
    intervalIntegral.integral_hasDerivAt_left
      (ContinuousOn.intervalIntegrable_of_Icc hy.2.le
        (hf.mono (Icc_subset_Icc hy.1.le le_rfl)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hf.mono Ioo_subset_Icc_self) y hy) hfc
  exact ((h₁.const_sub A).fun_add
    ((hasDerivAt_exp_neg_div ε y).const_mul c)).congr_deriv (by ring)

/-- The residual of the elementary composite; its exponential part is in the kernel. -/
private theorem bvpOperator_elementaryComposite {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hf : ContinuousOn f (Icc 0 1)) (hf' : ContDiffOn ℝ 1 f (Ioo 0 1))
    (c A : ℝ)
    (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    bvpOperator ε (fun _ ↦ 1) (fun _ ↦ 0)
      (fun z ↦ A - (∫ s in z..1, f s) + c * Real.exp (-z / ε)) y = f y + ε * deriv f y := by
  have hd := hasDerivAt_elementaryComposite hf ε c A
  have hd₂ : HasDerivAt (fun z ↦ f z + c * (-(Real.exp (-z / ε) / ε)))
      (deriv f y + c * (Real.exp (-y / ε) / ε / ε)) y :=
    (((hf'.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt.fun_add
      ((((hasDerivAt_exp_neg_div ε y).div_const ε).fun_neg).const_mul c)).congr_deriv (by ring)
  rw [bvpOperator_eq_of_hasDerivAt
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun z hz ↦ hd z hz) hd₂]
  field_simp
  ring

/-- **The elementary layer.** For `ε u'' + u' = f` on `[0, 1]` with `u 0 = A₀`, `u 1 = A₁` and
`|f'| ≤ M`, the composite `u₀ x + (A₀ - u₀ 0) e^{-x/ε}` of the outer solution
`u₀ x = A₁ - ∫ₓ¹ f` and the layer correction is within `ε (M + |A₀ - u₀ 0|)` of `u`, for every
`ε > 0`. -/
theorem abs_sub_elementaryComposite_le {M A₀ A₁ : ℝ} {f : ℝ → ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f (Icc 0 1)) (hf' : ContDiffOn ℝ 1 f (Ioo 0 1))
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv f x| ≤ M)
    (hu : ContinuousOn u (Icc 0 1))
    (hu' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε (fun _ => 1) (fun _ => 0) u x = f x)
    (h0 : u 0 = A₀) (h1 : u 1 = A₁) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      |u x - (A₁ - ∫ s in x..1, f s) - (A₀ - (A₁ - ∫ s in (0 : ℝ)..1, f s)) * Real.exp (-x / ε)| ≤
        ε * (M + |A₀ - (A₁ - ∫ s in (0 : ℝ)..1, f s)|) := by
  set c := A₀ - (A₁ - ∫ s in (0 : ℝ)..1, f s) with hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (1 / 2) (by constructor <;> norm_num))
  have hd := hasDerivAt_elementaryComposite hf ε c A₁
  have hcomp : ContDiffOn ℝ 2 (fun y ↦ A₁ - (∫ s in y..1, f s) + c * Real.exp (-y / ε))
      (Ioo 0 1) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).2
      ⟨fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt, by norm_num, ?_⟩
    apply (contDiffOn_congr (fun y hy ↦ (hd y hy).deriv)).2
    exact hf'.add (by fun_prop)
  have hcont : ContinuousOn (fun y ↦ A₁ - (∫ s in y..1, f s) + c * Real.exp (-y / ε))
      (Icc 0 1) := by
    have hi := intervalIntegral.continuousOn_primitive_interval_left
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
      (by simpa only [uIcc_of_le zero_le_one] using hf.integrableOn_Icc)
    exact (continuousOn_const.sub (by simpa only [uIcc_of_le zero_le_one] using hi)).add
      (by fun_prop)
  have hexp : Real.exp (-1 / ε) ≤ ε := by
    simpa [neg_div] using (exp_neg_le_factorial_div_pow (one_div_pos.mpr hε) 1)
  have hleft : |u 0 - (A₁ - (∫ s in (0 : ℝ)..1, f s) + c * Real.exp (-0 / ε))| = 0 := by
    simp [hc, h0]
  have hright : |u 1 - (A₁ - (∫ s in (1 : ℝ)..1, f s) + c * Real.exp (-1 / ε))| =
      |c| * Real.exp (-1 / ε) := by
    simp [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  intro x hx
  have h := abs_le_of_convection (a := fun _ ↦ 1) (b := fun _ ↦ 0)
    (w := u - fun y ↦ A₁ - (∫ s in y..1, f s) + c * Real.exp (-y / ε)) (α := 1) (R := ε * M)
    hε one_pos (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (hu.sub hcont)
    (fun y hy ↦ (hu' y hy).sub (hcomp.contDiffAt (isOpen_Ioo.mem_nhds hy)))
    (fun y hy ↦ by
      have hres : bvpOperator ε (fun _ ↦ 1) (fun _ ↦ 0)
          (u - fun z ↦ A₁ - (∫ s in z..1, f s) + c * Real.exp (-z / ε)) y =
          -(ε * deriv f y) := by
        rw [bvpOperator_sub (hu' y hy) (hcomp.contDiffAt (isOpen_Ioo.mem_nhds hy)), heq y hy,
          bvpOperator_elementaryComposite hε.ne' hf hf' c A₁ y hy]
        ring
      simpa [hres, abs_mul, abs_of_pos hε] using
        mul_le_mul_of_nonneg_left (hM y hy) hε.le) x hx
  simp only [Pi.sub_apply, hleft, hright,
    max_eq_right (mul_nonneg (abs_nonneg c) (Real.exp_pos _).le), div_one] at h
  rw [← sub_sub] at h
  have h₄ : |c| * Real.exp (-1 / ε) ≤ |c| * ε := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  have h₅ : ε * M * (1 - x) ≤ ε * M := mul_le_of_le_one_right (by positivity) (by linarith [hx.1])
  linarith

end TauCeti
