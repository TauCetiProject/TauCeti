/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Uniform first-order convergence of cutoff perturbations

The derivative estimate for a fixed cutoff controls the perturbation by the value and
derivative errors on its support. Off the support the perturbation is exactly the identity.

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed compactly supported cutoff preserves convergence to the identity in value and
first derivative, upgrading uniform convergence on its support to uniform convergence everywhere. -/
theorem _root_.ContDiff.tendstoUniformlyOn_cutoff_perturbation {χ : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {ι : Type*} {l : Filter ι} {f : ι → E → E}
    (hs : ∀ᶠ k in l, ∀ x ∈ tsupport χ, DifferentiableAt ℝ (f k) x)
    (h₀ : TendstoUniformlyOn f id l (tsupport χ))
    (h₁ : TendstoUniformlyOn (fun k ↦ fderiv ℝ (f k))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) l (tsupport χ)) :
    let g : ι → E → E := fun k x ↦ x + χ x • (f k x - x)
    TendstoUniformlyOn g id l univ ∧ TendstoUniformlyOn (fun k ↦ fderiv ℝ (g k))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) l univ := by
  let g : ι → E → E := fun k x ↦ x + χ x • (f k x - x)
  have hn₀ : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  obtain ⟨B₀, hB₀⟩ := hχc.isCompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hχc.isCompact.exists_bound_of_continuousOn
    (hχ.continuous_fderiv hn₀).continuousOn
  have hb : 0 < max B₀ 0 + max B₁ 0 + 1 := by positivity
  have hboth (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in l, ∀ x : E,
      ‖g k x - x‖ < ε ∧ ‖fderiv ℝ (g k) x - ContinuousLinearMap.id ℝ E‖ < ε := by
    let δ := ε / (max B₀ 0 + max B₁ 0 + 1)
    have hδ : 0 < δ := div_pos hε hb
    have hsmall : (max B₀ 0 + max B₁ 0) * δ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc, div_lt_iff₀ hb]
      nlinarith only [hε]
    filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp h₀ δ hδ,
      Metric.tendstoUniformlyOn_iff.mp h₁ δ hδ] with k hk hk₀ hk₁ x
    by_cases hx : x ∈ tsupport χ
    · have hval : ‖f k x - x‖ ≤ δ := le_of_lt <| by
        simpa only [id_eq, dist_eq_norm, norm_sub_rev] using hk₀ x hx
      have hder : ‖fderiv ℝ (f k) x - ContinuousLinearMap.id ℝ E‖ ≤ δ := le_of_lt <| by
        simpa only [dist_eq_norm, norm_sub_rev] using hk₁ x hx
      have hχ₀ := (hB₀ x hx).trans (le_max_left B₀ 0)
      have hχ₁ := (hB₁ x hx).trans (le_max_left B₁ 0)
      constructor
      · have hvalcut : ‖g k x - x‖ ≤ max B₀ 0 * δ := by
          simpa only [g, add_sub_cancel_left, norm_smul] using
            mul_le_mul hχ₀ hval (norm_nonneg _) (le_max_right _ _)
        exact hvalcut.trans_lt ((mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (le_max_right B₁ 0)) hδ.le).trans_lt hsmall)
      · have hdercut := DifferentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le_of_bounds
          (hχ.differentiable hn₀ x) (hk x hx) hχ₀ hχ₁ hval hder
        exact hdercut.trans_lt hsmall
    · have hv : g k x = x := by simp [g, image_eq_zero_of_notMem_tsupport hx]
      have hd : fderiv ℝ (g k) x = ContinuousLinearMap.id ℝ E :=
        fderiv_cutoff_perturbation_eq_id_of_notMem_tsupport hx
      simp [hv, hd, hε]
  constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr
  · intro ε hε
    exact (hboth ε hε).mono fun _ hk x _ ↦ by
      simpa only [id_eq, dist_eq_norm, norm_sub_rev] using (hk x).1
  · intro ε hε
    exact (hboth ε hε).mono fun _ hk x _ ↦ by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk x).2

end TauCeti
