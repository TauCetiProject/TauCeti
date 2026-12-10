/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiability of parametrized families in the Hölder norm

A continuous candidate derivative with values in the operators to bounded Hölder functions is
the Fréchet derivative when it gives the derivative of every point evaluation. The mean value
inequality for evaluations and for differences of evaluations controls both parts of the Hölder
norm of the remainder.
-/

public noncomputable section

open Filter Metric
open scoped NNReal Topology

namespace TauCeti.HolderSpace

variable {α : ℝ≥0} {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Hölder seminorm bounds the difference of two evaluations in operator norm. -/
theorem norm_evalCLM_sub_evalCLM_le (s t : X) :
    ‖evalCLM (α := α) (Y := F) s - evalCLM t‖ ≤ dist s t ^ (α : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  simpa [dist_eq_norm, mul_comm] using f.holderWith_nnnorm.dist_le s t

/-- A continuous operator-valued candidate derivative of a family of bounded Hölder functions
gives its Fréchet derivative whenever it differentiates all point evaluations near the parameter. -/
theorem hasFDerivAt_of_apply {f : E → HolderSpace α X F} {D : E → E →L[ℝ] HolderSpace α X F}
    {a : E} (hf : ∀ᶠ z in 𝓝 a, ∀ t, HasFDerivAt (fun y ↦ f y t) ((evalCLM t).comp (D z)) z)
    (hD : ContinuousAt D a) : HasFDerivAt f (D a) a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (hf.and (hD.eventually (ball_mem_nhds (D a) (half_pos hc))))
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  let R := f z - f a - D a (z - a)
  let ε := c / 2 * ‖z - a‖
  have hε : 0 ≤ ε := mul_nonneg (half_pos hc).le (norm_nonneg _)
  have hrem (T : HolderSpace α X F →L[ℝ] F)
      (hT : ∀ y ∈ ball a δ, HasFDerivAt (fun w ↦ T (f w)) (T.comp (D y)) y) :
      ‖T R‖ ≤ ‖T‖ * ε := by
    have hb (y : E) (hy : y ∈ ball a δ) : ‖T.comp (D y) - T.comp (D a)‖ ≤ ‖T‖ * (c / 2) := by
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [mem_ball, dist_eq_norm] using (hd hy).2.le)
          (norm_nonneg T))
    simpa only [R, ε, map_sub, ContinuousLinearMap.comp_apply, mul_assoc] using
      (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun y hy ↦ (hT y hy).hasFDerivWithinAt) hb (mem_ball_self hδ) hz
  have hval (t : X) : ‖R t‖ ≤ ε := by
    simpa only [evalCLM_apply] using (hrem (evalCLM t) (fun _ hy ↦ by
      simpa only [evalCLM_apply] using (hd hy).1 t)).trans
      ((mul_le_mul_of_nonneg_right (norm_evalCLM_le_one t) hε).trans_eq (one_mul ε))
  have hdiff (s t : X) : ‖R s - R t‖ ≤ ε * dist s t ^ (α : ℝ) := by
    have h := hrem (evalCLM s - evalCLM t) (fun y hy ↦ by
      rw [ContinuousLinearMap.sub_comp]
      convert ((hd hy).1 s).sub ((hd hy).1 t) using 1
      funext w
      simp)
    simpa only [_root_.sub_apply, evalCLM_apply] using h.trans
      ((mul_le_mul_of_nonneg_right (norm_evalCLM_sub_evalCLM_le s t) hε).trans_eq
      (mul_comm _ _))
  exact (norm_le_of_norm_le_of_norm_sub_le hε hε hval hdiff).trans_eq (by dsimp [ε]; ring)

end TauCeti.HolderSpace
