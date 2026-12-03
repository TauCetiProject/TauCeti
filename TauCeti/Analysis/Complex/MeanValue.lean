/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.MeanValue

/-!
# Cauchy's formula for iterated derivatives as a circle average

Mathlib's `DiffContOnCl.circleAverage_smul_div` writes the value of a holomorphic `f : ℂ → E` at a
point `z` of the disc `ball c ρ` as the circle average of `f` against the kernel
`(w - c) / (w - z)`. This file records the analogue for iterated derivatives:
`f^{(k)}(z)` is `k!` times the circle average of `f` against `(w - c) / (w - z) ^ (k + 1)`
(`DiffContOnCl.iteratedDeriv_eq_factorial_smul_circleAverage`). It is Mathlib's
`DiffContOnCl.circleIntegral_one_div_sub_pow_smul` rewritten with `dw = i (w - c) dθ` on
`sphere c ρ`.

For `k ≥ 1`, the same kernel is orthogonal to conjugates of holomorphic functions: the circle
average of `(w - c) / (w - z) ^ (k + 1)` against `conj (g w)` vanishes for every `g : ℂ → ℂ`
holomorphic on the disc and continuous on its closure
(`DiffContOnCl.circleAverage_div_sub_pow_mul_conj_eq_zero`). Together with the Cauchy formula
this expresses `f^{(k)}(z)` through the real part of `f` alone, which is the starting point of
the derivative form of the Borel–Carathéodory inequality.

The circle average of the Cauchy kernel `z ↦ (z - w)⁻¹` itself is `(c - w)⁻¹` when `w` lies
outside the closed disc (`Complex.circleAverage_sub_inv_of_notMem_closedBall`), by the mean value
property, and `0` when `w` lies inside the open disc (`Complex.circleAverage_sub_inv_of_mem_ball`).
These are the circle-average forms of Mathlib's `circleIntegral.integral_sub_inv_of_mem_ball`; as
averages of a function over a circle, they compute the field of a uniformly charged ring, for
instance the velocity induced by a ring of vorticity in the plane.
-/

public section

open Complex Metric Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {c z : ℂ} {ρ : ℝ}

/-- **Cauchy's integral formula for iterated derivatives as a circle average.** If `f` is
holomorphic on `ball c ρ` and continuous on its closure, then for `z ∈ ball c ρ`, `f^{(k)}(z)` is
`k!` times the circle average of `f` against the kernel `(w - c) / (w - z) ^ (k + 1)`. -/
theorem DiffContOnCl.iteratedDeriv_eq_factorial_smul_circleAverage
    (hf : DiffContOnCl ℂ f (ball c ρ)) (k : ℕ) (hz : z ∈ ball c ρ) :
    iteratedDeriv k f z = (k.factorial : ℂ) •
      Real.circleAverage (fun w ↦ ((w - c) / (w - z) ^ (k + 1)) • f w) c ρ := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [circleAverage_eq_circleIntegral hρ.ne',
    circleIntegral.integral_congr hρ.le (g := fun w ↦ (1 / (w - z) ^ (k + 1)) • f w) ?_,
    hf.circleIntegral_one_div_sub_pow_smul k hz, smul_smul, smul_smul]
  · rw [eq_comm]
    convert one_smul ℂ (iteratedDeriv k f z) using 2
    field_simp
  · intro w hw
    have hu : w - c ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hw hρ.ne')
    simp only [smul_smul]
    congr 1
    field_simp

/-- The Cauchy kernel `(w - c) / (w - z) ^ (k + 1)` of a point `z` of `ball c ρ` is continuous on
the circle `sphere c ρ`. -/
theorem Complex.continuousOn_div_sub_pow_sphere {k : ℕ} (hz : z ∈ ball c ρ) :
    ContinuousOn (fun w ↦ (w - c) / (w - z) ^ (k + 1)) (sphere c |ρ|) := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.mp hz)
  have h₁ : ContinuousOn (fun w : ℂ ↦ w - c) (sphere c ρ) := by fun_prop
  have h₂ : ContinuousOn (fun w : ℂ ↦ (w - z) ^ (k + 1)) (sphere c ρ) := by fun_prop
  rw [abs_of_pos hρ]
  refine h₁.div h₂ fun w hw ↦ pow_ne_zero _ (sub_ne_zero.2 fun hwz ↦ ?_)
  rw [mem_sphere, hwz] at hw
  exact (mem_ball.mp hz).ne hw

/-- The circle average of the Cauchy kernel `(w - c) / (w - z) ^ (k + 1)` against the conjugate of a
holomorphic function vanishes once `k ≥ 1`: on the circle, the conjugate kernel agrees with a
rational function that is holomorphic on the closed disc and vanishes at `c`. -/
theorem DiffContOnCl.circleAverage_div_sub_pow_mul_conj_eq_zero {g : ℂ → ℂ} {k : ℕ}
    (hg : DiffContOnCl ℂ g (ball c ρ)) (hk : 1 ≤ k) (hz : z ∈ ball c ρ) :
    Real.circleAverage (fun w ↦ (w - c) / (w - z) ^ (k + 1) * conj (g w)) c ρ = 0 := by
  have hzc : ‖z - c‖ < ρ := by simpa [dist_eq_norm] using hz
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hzc
  -- On the circle, `conj (w - c) = ρ ^ 2 / (w - c)`, so the conjugate of the kernel is the
  -- rational function `A` below, holomorphic on a neighbourhood of the closed disc.
  have hconjK (w : ℂ) (hw : w ∈ sphere c ρ) : conj ((w - c) / (w - z) ^ (k + 1)) =
      (ρ : ℂ) ^ 2 * (w - c) ^ k / ((ρ : ℂ) ^ 2 - (w - c) * conj (z - c)) ^ (k + 1) := by
    have hwc : ‖w - c‖ = ρ := by simpa [dist_eq_norm] using hw
    have hu : w - c ≠ 0 := norm_ne_zero_iff.mp (hwc.trans_ne hρ.ne')
    have hconj : conj (w - c) = (ρ : ℂ) ^ 2 / (w - c) := by
      rw [eq_div_iff hu, mul_comm, mul_conj, normSq_eq_norm_sq, hwc]; push_cast; ring
    have hsub : conj (w - z) = ((ρ : ℂ) ^ 2 - (w - c) * conj (z - c)) / (w - c) := by
      rw [show w - z = (w - c) - (z - c) by ring, map_sub, hconj]
      field_simp
    rw [map_div₀, map_pow, hconj, hsub, div_pow, pow_succ (w - c)]
    field_simp
  set A : ℂ → ℂ := fun w ↦
    (ρ : ℂ) ^ 2 * (w - c) ^ k / ((ρ : ℂ) ^ 2 - (w - c) * conj (z - c)) ^ (k + 1)
  have hden (w : ℂ) (hw : w ∈ closedBall c ρ) :
      ((ρ : ℂ) ^ 2 - (w - c) * conj (z - c)) ^ (k + 1) ≠ 0 := by
    refine pow_ne_zero _ fun h0 ↦ ?_
    have hwc : ‖w - c‖ ≤ ρ := by simpa [dist_eq_norm] using hw
    have : ‖(w - c) * conj (z - c)‖ = ρ ^ 2 := by
      rw [← sub_eq_zero.mp h0]
      simp [sq, abs_of_pos hρ]
    rw [norm_mul, norm_conj] at this
    nlinarith [norm_nonneg (z - c), norm_nonneg (w - c)]
  have hA : DifferentiableOn ℂ A (closure (ball c ρ)) := by
    have h₁ : DifferentiableOn ℂ (fun w : ℂ ↦ (ρ : ℂ) ^ 2 * (w - c) ^ k) (closedBall c ρ) := by
      fun_prop
    have h₂ : DifferentiableOn ℂ (fun w : ℂ ↦ ((ρ : ℂ) ^ 2 - (w - c) * conj (z - c)) ^ (k + 1))
        (closedBall c ρ) := by
      fun_prop
    rw [closure_ball c hρ.ne']
    exact h₁.div h₂ hden
  have hh : DiffContOnCl ℂ (fun w ↦ A w • g w) (ball c |ρ|) := by
    rw [abs_of_pos hρ]
    exact hA.diffContOnCl.smul hg
  calc Real.circleAverage (fun w ↦ (w - c) / (w - z) ^ (k + 1) * conj (g w)) c ρ
      = Real.circleAverage (conjCLE.toContinuousLinearMap ∘ fun w ↦ A w • g w) c ρ := by
        refine circleAverage_congr_sphere fun w hw ↦ ?_
        rw [abs_of_pos hρ] at hw
        simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
          smul_eq_mul, map_mul, A]
        rw [← hconjK w hw, conj_conj]
    _ = 0 := by
        rw [ContinuousLinearMap.circleAverage_comp_comm _
          (hh.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable',
          hh.circleAverage]
        simp [A, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]

namespace Complex

/-- The circle average of the Cauchy kernel `z ↦ (z - w)⁻¹` over a circle about `c` that does not
enclose `w` is its value `(c - w)⁻¹` at the centre. -/
theorem circleAverage_sub_inv_of_notMem_closedBall {w : ℂ} {R : ℝ} (hw : w ∉ closedBall c |R|) :
    Real.circleAverage (fun z ↦ (z - w)⁻¹) c R = (c - w)⁻¹ := by
  refine DiffContOnCl.circleAverage (DifferentiableOn.diffContOnCl ?_)
  refine DifferentiableOn.mono (fun z hz ↦ ?_) closure_ball_subset_closedBall
  refine (differentiableAt_id.sub (differentiableAt_const w)).inv (sub_ne_zero.2 ?_)
    |>.differentiableWithinAt
  rintro rfl
  exact hw hz

/-- The circle average of the Cauchy kernel `z ↦ (z - w)⁻¹` over a circle about `c` that encloses
`w` vanishes. -/
theorem circleAverage_sub_inv_of_mem_ball {w : ℂ} {R : ℝ} (hw : w ∈ ball c |R|) :
    Real.circleAverage (fun z ↦ (z - w)⁻¹) c R = 0 := by
  have hne {z : ℂ} (hz : z ∈ sphere c |R|) : z - w ≠ 0 := by
    rintro hzw
    rw [sub_eq_zero.1 hzw, mem_sphere] at hz
    exact (mem_ball.1 hw).ne hz
  rcases eq_or_ne w c with rfl | hwc
  · -- On the circle about `w`, `(z - w)⁻¹ = conj (z - w) / R²`, whose average is that of the
    -- holomorphic function `z - w`, conjugated.
    have h0 : Real.circleAverage (fun z ↦ z - w) w R = 0 := by
      rw [DiffContOnCl.circleAverage
        (by fun_prop : Differentiable ℂ fun z : ℂ ↦ z - w).diffContOnCl, sub_self]
    calc Real.circleAverage (fun z ↦ (z - w)⁻¹) w R
        = Real.circleAverage (fun z ↦ ((R ^ 2)⁻¹ : ℝ) • conjCLE (z - w)) w R := by
          refine circleAverage_congr_sphere fun z hz ↦ ?_
          rw [mem_sphere, dist_eq_norm] at hz
          rw [inv_def, normSq_eq_norm_sq, hz, sq_abs, conjCLE_apply, real_smul, mul_comm]
      _ = 0 := by
          rw [circleAverage_fun_smul, ← ContinuousLinearEquiv.coe_coe,
            ← Function.comp_def (conjCLE : ℂ →L[ℝ] ℂ),
            ContinuousLinearMap.circleAverage_comp_comm _ (by fun_prop : Continuous fun z : ℂ ↦
              z - w).continuousOn.circleIntegrable', h0, map_zero, smul_zero]
  · -- The mean value property with the kernel `(z - c) / (z - w) = 1 + (w - c) (z - w)⁻¹`.
    have key := DiffContOnCl.circleAverage_smul_div (f := fun _ : ℂ ↦ (1 : ℂ)) diffContOnCl_const hw
    have hint : CircleIntegrable (fun z ↦ (w - c) • (z - w)⁻¹) c R := by
      refine ContinuousOn.circleIntegrable' fun z hz ↦ ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const (y := w - c)).mul
        ((continuousAt_id.sub continuousAt_const).inv₀ (hne hz))
    have hcongr : Real.circleAverage (fun z ↦ ((z - c) / (z - w)) • (1 : ℂ)) c R =
        Real.circleAverage (fun z ↦ (1 : ℂ) + (w - c) • (z - w)⁻¹) c R := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have h := hne hz
      simp only [smul_eq_mul, mul_one]
      field_simp
      ring
    rw [hcongr, circleAverage_fun_add (f₁ := fun _ ↦ (1 : ℂ)) (circleIntegrable_const _ _ _) hint,
      circleAverage_const, circleAverage_fun_smul, add_eq_left, smul_eq_mul] at key
    exact (mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hwc)

end Complex
