/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The weighted spaces at two degenerate ends

The spaces `W_u` and `L_u` of `TauCeti.Analysis.ODE.CenterEquation.WeightedSpace` are the
completions of the test functions on the line in norms built from weight data
`TauCeti.DegenerateEndWeight`: a weight `σ` and a family of operators `P`. The tail weight data
`TauCeti.DegenerateEndWeight.ofVelocity` of a trajectory treats a degenerate end at `+∞`, with a
nondegenerate end at `-∞`. This file treats a trajectory with degenerate ends at both `-∞` and
`+∞`.

The weight data `TauCeti.DegenerateEndWeight.ofVelocityBothEnds` has the weight `‖v‖⁻¹` on the
whole line, which is the weight of each degenerate tail, and the longitudinal projections onto the
lines `ℝ ∙ v s`. The two tails are estimated independently: pointwise
`|(σ^{1/2})'| ≤ (‖v'‖ / ‖v‖) σ^{1/2}` (`TauCeti.abs_deriv_sqrt_inv_norm_le`) and
`σ ‖Π_L'‖ ≤ ((‖v'‖ / ‖v‖) σ^{1/2}) σ^{1/2}` (`TauCeti.inv_norm_mul_norm_deriv_starProjection_le`),
and the fold estimates at each end bound `‖v'‖ / ‖v‖` and `(‖v'‖ / ‖v‖) σ^{1/2}` there
(`TauCeti.isBigO_norm_mul_inv_norm_one`,
`TauCeti.isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one`, and at `-∞`
`TauCeti.isBigO_norm_mul_inv_norm_one_atBot`,
`TauCeti.isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one_atBot`). So under the fold estimates
`s⁻² = O(‖v s‖)`, `v' = O(|s|⁻³)` at both ends the derivative of test functions is bounded from
`W_u` to `L_u`
(`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityBothEnds`).
The linearized operator `∂_s + B : W_u → L_u` is studied in
`TauCeti.Analysis.ODE.CenterEquation.BothEnds.Index`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (degenerate ends at birth–death
  points).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv
open scoped ENNReal ContDiff

namespace TauCeti

/-- **The weighted relative velocity along two degenerate ends.** For a `C¹` velocity that never
vanishes and satisfies the fold estimates at both ends, `(‖v'‖ / ‖v‖) ‖v‖^{-1/2}` is bounded on the
line. -/
theorem exists_forall_norm_deriv_mul_inv_norm_mul_sqrt_inv_norm_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ → F} (hv : ContDiff ℝ 1 v) (hne : ∀ s, v s ≠ 0)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ K, ∀ s, ‖deriv v s‖ * ‖v s‖⁻¹ * √‖v s‖⁻¹ ≤ K := by
  have hinv : Continuous fun s ↦ ‖v s‖⁻¹ :=
    hv.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.2 (hne s)
  have hc : Continuous fun s ↦ ‖deriv v s‖ * ‖v s‖⁻¹ * √‖v s‖⁻¹ :=
    ((hv.continuous_deriv le_rfl).norm.mul hinv).mul hinv.sqrt
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1
    (hc.isBounded_range_iff_isBigO_atTop_atBot.2
      ⟨isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one hfold hfold',
        isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one_atBot hfoldBot hfoldBot'⟩)
  exact ⟨K, fun s ↦ (Real.le_norm_self _).trans (hK _ (Set.mem_range_self s))⟩

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E}

/-- **The weight data of two degenerate ends.** For a trajectory whose velocity `v = u_s` is
smooth and never vanishes, with degenerate ends at both `-∞` and `+∞`: the weight `‖v‖⁻¹` on the
whole line, which is the weight of each degenerate tail, and the longitudinal projections onto
the lines `ℝ ∙ v s`. -/
def ofVelocityBothEnds (v : ℝ → E) (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) :
    DegenerateEndWeight E where
  weight s := ‖v s‖⁻¹
  proj s := (ℝ ∙ v s).starProjection
  weight_pos s := inv_pos.2 (norm_pos_iff.2 (hne s))
  contDiff_sqrt_weight := ((hv.norm ℝ hne).inv fun s ↦ norm_ne_zero_iff.2 (hne s)).sqrt
    fun s ↦ (inv_pos.2 (norm_pos_iff.2 (hne s))).ne'
  contDiff_proj := hv.starProjection_span_singleton hne

/-- The weight of two degenerate ends is `‖v‖⁻¹`. -/
@[simp]
theorem ofVelocityBothEnds_weight (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (s : ℝ) :
    (ofVelocityBothEnds v hv hne).weight s = ‖v s‖⁻¹ :=
  (rfl)

/-- The operators of two degenerate ends are the longitudinal projections. -/
@[simp]
theorem ofVelocityBothEnds_proj (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (s : ℝ) :
    (ofVelocityBothEnds v hv hne).proj s = (ℝ ∙ v s).starProjection :=
  (rfl)

/-- Under the fold estimates at both ends, the weight data of two degenerate ends varies slowly,
uniformly on the line. -/
theorem exists_bound_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ K, (∀ s, |deriv (fun s ↦ √((ofVelocityBothEnds v hv hne).weight s)) s| ≤
        K * √((ofVelocityBothEnds v hv hne).weight s)) ∧
      ∀ s, (ofVelocityBothEnds v hv hne).weight s * ‖deriv (ofVelocityBothEnds v hv hne).proj s‖ ≤
        K * √((ofVelocityBothEnds v hv hne).weight s) := by
  have hd (s : ℝ) : DifferentiableAt ℝ v s := hv.differentiable (by simp) s
  have hc₁ : Continuous fun s ↦ ‖deriv v s‖ * ‖v s‖⁻¹ :=
    (hv.continuous_deriv (by simp)).norm.mul
      (hv.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.2 (hne s))
  obtain ⟨K₁, hK₁⟩ := isBounded_iff_forall_norm_le.1
    (hc₁.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨isBigO_norm_mul_inv_norm_one hfold hfold',
      isBigO_norm_mul_inv_norm_one_atBot hfoldBot hfoldBot'⟩)
  obtain ⟨K₂, hK₂⟩ := exists_forall_norm_deriv_mul_inv_norm_mul_sqrt_inv_norm_le
    (hv.of_le (by simp)) hne hfold hfold' hfoldBot hfoldBot'
  refine ⟨max K₁ K₂, fun s ↦ ?_, fun s ↦ ?_⟩
  · have h := (Real.le_norm_self _).trans (hK₁ _ (Set.mem_range_self s))
    simp only [ofVelocityBothEnds_weight]
    exact (abs_deriv_sqrt_inv_norm_le (hd s) (hne s)).trans
      (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (Real.sqrt_nonneg _))
  · rw [show (ofVelocityBothEnds v hv hne).proj = fun s ↦ (ℝ ∙ v s).starProjection from
      funext (ofVelocityBothEnds_proj hv hne)]
    simp only [ofVelocityBothEnds_weight]
    exact (inv_norm_mul_norm_deriv_starProjection_le (hd s) (hne s)).trans
      (mul_le_mul_of_nonneg_right ((hK₂ s).trans (le_max_right _ _)) (Real.sqrt_nonneg _))

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The derivative is bounded from `W_u` to `L_u` along two degenerate ends.** Let the velocity
`v = u_s` of a trajectory be smooth and never vanish, and satisfy the fold estimates
`s⁻² = O(‖v s‖)` and `v' = O(|s|⁻³)` at both `+∞` and `-∞`; only the lower bound on `‖v‖` is
needed. Then for the weight data
`TauCeti.DegenerateEndWeight.ofVelocityBothEnds`, `‖ξ'‖_{L_u} ≤ C ‖ξ‖_{W_u}` for every test
function `ξ`. -/
theorem exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ C, ∀ ξ, ‖(ofVelocityBothEnds v hv hne).weightedLpEmbedding q (∂_{(1 : ℝ)} ξ)‖ ≤
      C * ‖(ofVelocityBothEnds v hv hne).weightedSobolevEmbedding q ξ‖ := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocityBothEnds hv hne hfold hfold' hfoldBot hfoldBot'
  exact ⟨1 + 2 * K, (ofVelocityBothEnds v hv hne).norm_weightedLpEmbedding_lineDerivOp_le q hρ hP⟩

/-- **The derivative `∂_s : W_u → L_u` on test functions along two degenerate ends.** Under the
hypotheses of
`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityBothEnds`,
the continuous extension `TauCeti.DegenerateEndWeight.derivCLM` is the derivative on test
functions. -/
theorem derivCLM_toWeightedSobolev_ofVelocityBothEnds [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocityBothEnds v hv hne).derivCLM q ((ofVelocityBothEnds v hv hne).toWeightedSobolev q ξ) =
      (ofVelocityBothEnds v hv hne).toWeightedLp q (∂_{(1 : ℝ)} ξ) := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocityBothEnds hv hne hfold hfold' hfoldBot hfoldBot'
  exact (ofVelocityBothEnds v hv hne).derivCLM_toWeightedSobolev q hρ hP ξ

end DegenerateEndWeight

end TauCeti
