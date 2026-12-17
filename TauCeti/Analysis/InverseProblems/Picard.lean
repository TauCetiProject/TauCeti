/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.GeneralizedInverse
public import TauCeti.Analysis.InverseProblems.SingularSystem
public import TauCeti.Analysis.Normed.Operator.Compact.ClosedRange
import TauCeti.Analysis.Normed.Module.AddMonoidHom

/-!
# The Picard series for the generalized inverse

For an operator with a singular system, square summability of the coefficients
`⟪gᵢ, y⟫ / σᵢ` characterizes the domain of the generalized inverse. The component of
`y` orthogonal to the range contributes nothing to these coefficients. Thus, unlike
solvability of `K x = y`, existence of a least-squares solution requires no further
orthogonality condition on the data.

* `TauCeti.IsSingularSystem.mem_generalizedInverseDomain_iff_picard` gives the domain criterion.
* `TauCeti.IsSingularSystem.hasSum_generalizedInverse` expands the minimal-norm solution.
* `IsCompactOperator.exists_norm_lt_lt_norm_generalizedInverse` shows the instability of
  inversion at infinite rank, even for data in the range.

See H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems* (1996),
Proposition 2.7 and Theorem 2.8, pp. 37–38.
-/

public section

open Submodule
open scoped InnerProductSpace

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  {K : X →L[𝕜] Y}

namespace TauCeti.IsSingularSystem

variable {σ : ι → ℝ} {e : ι → X} {g : ι → Y}

/-- **Picard's criterion for the generalized inverse.** A datum belongs to the domain of
`K†` exactly when its coefficients along the left singular vectors, divided by the
corresponding singular values, are square summable. -/
theorem mem_generalizedInverseDomain_iff_picard (h : IsSingularSystem K σ e g) (y : Y) :
    y ∈ generalizedInverseDomain K ↔ Summable fun i ↦ ‖⟪g i, y⟫_𝕜‖ ^ 2 / σ i ^ 2 := by
  have hcoeff (i : ι) :
      ⟪g i, K.range.topologicalClosure.starProjection y⟫_𝕜 = ⟪g i, y⟫_𝕜 := by
    rw [← inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr (le_topologicalClosure _ (h.g_mem_range i))]
  rw [mem_generalizedInverseDomain_iff_starProjection_mem_range, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe, h.exists_eq_image_iff_picard]
  simp only [← K.orthogonal_range, orthogonal_orthogonal_eq_closure, starProjection_apply_mem,
    true_and, hcoeff]

/-- The coefficient of the minimal-norm least-squares solution along `eᵢ` is
`σᵢ⁻¹ ⟪gᵢ, y⟫`, even when the residual is nonzero. -/
theorem inner_e_generalizedInverse (h : IsSingularSystem K σ e g) (i : ι)
    (y : (generalizedInverse K).domain) :
    ⟪e i, generalizedInverse K y⟫_𝕜 = (σ i : 𝕜)⁻¹ * ⟪g i, (y : Y)⟫_𝕜 := by
  have hi := inner_right_of_mem_orthogonal (h.g_mem_range i) (generalizedInverse_apply_mem y).2
  rw [inner_sub_right, sub_eq_zero, h.inner_g_apply] at hi
  rw [hi, inv_mul_cancel_left₀ (h.ofReal_ne_zero i)]

/-- **The Picard series.** For each datum in the domain of `K†`, the series of reciprocal
singular values times the data coefficients converges to the minimal-norm least-squares
solution. -/
theorem hasSum_generalizedInverse (h : IsSingularSystem K σ e g)
    (y : (generalizedInverse K).domain) :
    HasSum (fun i ↦ ((σ i : 𝕜)⁻¹ * ⟪g i, (y : Y)⟫_𝕜) • e i) (generalizedInverse K y) := by
  simp_rw [← h.inner_e_generalizedInverse]
  exact h.hasSum_inner_smul (generalizedInverse_apply_mem y).1

end TauCeti.IsSingularSystem

open TauCeti

/-- For a compact operator of infinite rank, arbitrarily small data in the range have
arbitrarily large minimal-norm solutions. -/
theorem IsCompactOperator.exists_norm_lt_lt_norm_generalizedInverse (hK : IsCompactOperator K)
    (hinf : ¬ FiniteDimensional 𝕜 K.range) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ y : (generalizedInverse K).domain, (y : Y) ∈ K.range ∧ ‖(y : Y)‖ < δ ∧
      M < ‖generalizedInverse K y‖ := by
  have hdisc : ¬ Continuous (generalizedInverse K) :=
    mt ((continuous_generalizedInverse_iff K).trans hK.isClosed_range_iff_finiteDimensional).mp hinf
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨y, hy, hM⟩ := (generalizedInverse K).toFun.toAddMonoidHom
    |>.exists_norm_lt_lt_norm_of_not_continuous hdisc hδ M
  -- Discard the orthogonal residual. The remaining datum lies in the range and has smaller
  -- or equal norm, with the same minimal-norm solution.
  have hx := (generalizedInverse_apply_mem y).1
  refine ⟨⟨_, apply_mem_domain_generalizedInverse hx⟩, K.mem_range_self _, ?_, ?_⟩
  · rw [Subtype.coe_mk, apply_generalizedInverse]
    exact (norm_starProjection_apply_le _ _).trans_lt hy
  · rw [generalizedInverse_apply_apply_of_mem_orthogonal_ker hx]
    exact hM
