/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Matrix

/-!
# Square roots of real determinants

The square root of the determinant of a real matrix is homogeneous under nonnegative scaling.
We also compute the limit of a normalized scalar multiple of such a determinant factor.
-/

public section

open Filter
open scoped Topology

namespace Matrix

/-- Scaling a real square matrix by a nonnegative scalar multiplies the square root of its
determinant by the corresponding power of the square root of the scalar. -/
theorem sqrt_det_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c • A).det = Real.sqrt c ^ Fintype.card ι * Real.sqrt A.det := by
  have hpow : c ^ Fintype.card ι = (Real.sqrt c ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (Fintype.card ι) 2, pow_mul, Real.sq_sqrt hc]
  rw [Matrix.det_smul, Real.sqrt_mul (pow_nonneg hc _), hpow,
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

end Matrix

/-- A factor of `|s| ^ dim` in a square-root determinant expression cancels in the
normalized limit as `s` tends to zero from above. -/
theorem Filter.Tendsto.div_pow_of_eventuallyEq_abs_pow_mul_sqrt_det
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hA : Tendsto A (𝓝[>] 0) (𝓝 A₀)) {J : ℝ → ℝ}
    (hJ : J =ᶠ[𝓝[>] 0] fun s ↦ |s| ^ Fintype.card ι * Real.sqrt (A s).det) :
    Tendsto (fun s ↦ J s / s ^ Fintype.card ι) (𝓝[>] 0) (𝓝 (Real.sqrt A₀.det)) := by
  have hlim : Tendsto (fun s ↦ Real.sqrt (A s).det) (𝓝[>] 0) (𝓝 (Real.sqrt A₀.det)) :=
    (Real.continuous_sqrt.comp continuous_id.matrix_det).continuousAt.tendsto.comp hA
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hJ] with s hs heq
  have hpos : 0 < s := hs
  rw [heq, abs_of_pos hpos, mul_div_cancel_left₀ _ (pow_ne_zero _ hpos.ne')]
