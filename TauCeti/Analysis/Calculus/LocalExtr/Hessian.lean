/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# The Hessian at a stationary constrained local minimum

At a stationary local minimum of a `C²` function on a set, the diagonal Hessian is nonnegative
along every direction of the positive tangent cone. The set can have a boundary or be nonconvex.
The second-order Taylor expansion `ContDiffAt.isLittleO_sub_taylor_two` applies to the rescaled
increments in Mathlib's `exists_fun_of_mem_tangentConeAt`.
-/

public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : E → ℝ} {x d : E}

/-- At a stationary constrained local minimum of a `C²` function, the Hessian is nonnegative
on the positive tangent cone of the constraint set. -/
theorem IsLocalMinOn.fderiv_fderiv_self_nonneg (hmin : IsLocalMinOn f s x)
    (hf : ContDiffAt ℝ 2 f x) (hstat : fderiv ℝ f x = 0) (hd : d ∈ posTangentConeAt s x) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x d d := by
  obtain ⟨α, l, hne, c, v, hv, hs, hcv⟩ := exists_fun_of_mem_tangentConeAt hd
  have hy : Tendsto (fun n ↦ x + v n) l (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hv
  have hmin' := (tendsto_nhdsWithin_iff.2 ⟨hy, hs⟩).eventually hmin
  let H := fderiv ℝ (fderiv ℝ f) x
  have hH : Tendsto (fun n ↦ H (c n • v n) (c n • v n)) l (𝓝 (H d d)) :=
    (H.continuous₂.tendsto (d, d)).comp (hcv.prodMk_nhds hcv)
  -- Multiply the Taylor lower bound by the square of the tangent-cone scaling, then pass
  -- to the limit with the Taylor error bound held fixed.
  have hbound (ε : ℝ) (hε : 0 < ε) : 0 ≤ (2⁻¹ : ℝ) * H d d + ε * ‖d‖ ^ 2 := by
    refine ge_of_tendsto ((tendsto_const_nhds.mul hH).add
      (tendsto_const_nhds.mul (hcv.norm.pow 2))) ?_
    filter_upwards [hmin', hy.eventually (hf.isLittleO_sub_taylor_two.bound hε)] with n hn hT
    simp only [add_sub_cancel_left, hstat, zero_apply, sub_zero,
      smul_eq_mul, Real.norm_eq_abs, norm_pow, abs_norm] at hT
    have h := (abs_le.1 hT).2
    have hTaylor : 0 ≤ (2⁻¹ : ℝ) * H (v n) (v n) + ε * ‖v n‖ ^ 2 := by
      dsimp only [H]
      linarith
    have hscaled := mul_nonneg (sq_nonneg (c n : ℝ)) hTaylor
    simpa only [NNReal.smul_def, map_smul, smul_apply, smul_eq_mul,
      norm_smul, Real.norm_of_nonneg (c n).coe_nonneg, mul_pow] using
      (by convert hscaled using 1; ring :
        0 ≤ (2⁻¹ : ℝ) * ((c n : ℝ) * ((c n : ℝ) * H (v n) (v n))) +
          ε * ((c n : ℝ) ^ 2 * ‖v n‖ ^ 2))
  have heps : Tendsto (fun ε : ℝ ↦ (2⁻¹ : ℝ) * H d d + ε * ‖d‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((2⁻¹ : ℝ) * H d d)) := by
    simpa using tendsto_const_nhds.add (tendsto_id.mul_const (‖d‖ ^ 2)) |>.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)))
  have hzero := ge_of_tendsto heps (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using hbound ε hε)
  exact nonneg_of_mul_nonneg_right hzero (by norm_num)
