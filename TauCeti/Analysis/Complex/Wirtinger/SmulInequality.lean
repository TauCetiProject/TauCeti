/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Cauchy–Riemann inequalities under multiplication by a nonvanishing factor

The Wirtinger derivative of a product obeys the norm bound
`‖∂(c • g)‖ ≤ ‖c‖ ‖∂g‖ + ‖∂c‖ ‖g‖` (`TauCeti.norm_wirtingerDeriv_smul_le`). So multiplying a
solution `g` of the Cauchy–Riemann inequality `‖∂g‖ ≤ C ‖g‖` by a `C¹` complex factor `c` without
zeros gives a solution of `‖∂(c • g)‖ ≤ K ‖c • g‖` with `K = C + ‖∂c‖ / ‖c‖`, continuous where
`C` is (`TauCeti.exists_continuousOn_norm_wirtingerDeriv_smul_le`).

This is how such an inequality survives a change of trivialization of a line bundle: readings of a
section in two complex-linear trivializations differ by a nowhere-zero smooth factor. It feeds the
zero count for the kernel of the formal adjoint of a real Cauchy–Riemann operator, whose readings
satisfy the inequality in one trivialization and are counted in another.
-/

public section

open Set

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The norm of the Wirtinger derivative of a product**: for a complex-valued factor `c`,
`‖∂(c • g)‖ ≤ ‖c‖ ‖∂g‖ + ‖∂c‖ ‖g‖`. -/
theorem norm_wirtingerDeriv_smul_le {c : V → ℂ} {g : V → W} {x : V}
    (hc : DifferentiableAt ℝ c x) (hg : DifferentiableAt ℝ g x) :
    ‖wirtingerDeriv (fun y ↦ c y • g y) x‖ ≤
      ‖c x‖ * ‖wirtingerDeriv g x‖ + ‖wirtingerDeriv c x‖ * ‖g x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [wirtingerDeriv_smul_apply hc hg v]
  calc ‖c x • wirtingerDeriv g x v + wirtingerDeriv c x v • g x‖
      ≤ ‖c x‖ * (‖wirtingerDeriv g x‖ * ‖v‖) + ‖wirtingerDeriv c x‖ * ‖v‖ * ‖g x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = (‖c x‖ * ‖wirtingerDeriv g x‖ + ‖wirtingerDeriv c x‖ * ‖g x‖) * ‖v‖ := by ring

/-- **A Cauchy–Riemann inequality survives multiplication by a nonvanishing factor.** On an open
set `U`, let `c` be a `C¹` complex function without zeros and `g` a differentiable function with
`‖∂g‖ ≤ C ‖g‖` for some `C` continuous on `U`. Then `c • g` satisfies `‖∂(c • g)‖ ≤ K ‖c • g‖` on
`U` for some `K` continuous on `U`, namely `K = C + ‖∂c‖ / ‖c‖`. -/
theorem exists_continuousOn_norm_wirtingerDeriv_smul_le {U : Set V} (hU : IsOpen U)
    {c : V → ℂ} {g : V → W} {C : V → ℝ} (hc : ContDiffOn ℝ 1 c U) (hc0 : ∀ y ∈ U, c y ≠ 0)
    (hg : DifferentiableOn ℝ g U) (hC : ContinuousOn C U)
    (hgC : ∀ y ∈ U, ‖wirtingerDeriv g y‖ ≤ C y * ‖g y‖) :
    ∃ K : V → ℝ, ContinuousOn K U ∧
      ∀ y ∈ U, ‖wirtingerDeriv (fun y ↦ c y • g y) y‖ ≤ K y * ‖c y • g y‖ := by
  refine ⟨fun y ↦ C y + ‖wirtingerDeriv c y‖ / ‖c y‖, ?_, fun y hy ↦ ?_⟩
  · have hdc : ContinuousOn (fun y ↦ wirtingerDeriv c y) U := by
      simp only [wirtingerDeriv_eq_complexLinearPart,
        ← ContinuousLinearMap.complexLinearPartL_apply]
      exact ContinuousLinearMap.complexLinearPartL.continuous.comp_continuousOn
        (hc.continuousOn_fderiv_of_isOpen hU le_rfl)
    exact hC.add (hdc.norm.div hc.continuousOn.norm fun y hy ↦ norm_ne_zero_iff.2 (hc0 y hy))
  have hcd : DifferentiableAt ℝ c y :=
    (hc.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hcpos : 0 < ‖c y‖ := norm_pos_iff.2 (hc0 y hy)
  rw [norm_smul]
  calc ‖wirtingerDeriv (fun y ↦ c y • g y) y‖
      ≤ ‖c y‖ * (C y * ‖g y‖) + ‖wirtingerDeriv c y‖ * ‖g y‖ :=
        (norm_wirtingerDeriv_smul_le hcd (hg.differentiableAt (hU.mem_nhds hy))).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (hgC y hy) (norm_nonneg _)) _)
    _ = (C y + ‖wirtingerDeriv c y‖ / ‖c y‖) * (‖c y‖ * ‖g y‖) := by
        field_simp

end TauCeti
