/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import TauCeti.NumericalAnalysis.FiniteElement.JumpPoincare
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Lift
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.PressureJump

/-!
# Stability of the Raviart–Thomas divergence

Testing a broken polynomial against divergences of lowest-order fields controls
the jumps of its cell averages. Testing against divergences of bubbles controls
the oscillations within cells. The discrete Poincaré inequality combines these
bounds to control the L² norm without constructing a global divergence lift.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

/-- A bound on the pairing with every Raviart–Thomas divergence controls the L² norm
of a broken polynomial. After scaling by the domain diameter, the constant depends
only on dimension, polynomial degree and the shape bound. -/
theorem exists_norm_le_of_inner_rtDivergenceGraph_le (k : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ {e : Lp ℝ 2 (volume.restrict M.domainOpens)}, e ∈ M.brokenPolyLp 2 k →
      ∀ {R : ℝ}, 0 ≤ R →
      (∀ v q, (v, q) ∈ M.rtDivergenceGraph k → ⟪q, e⟫ ≤ R * ‖v‖) →
      ‖e‖ ≤ C * Metric.diam M.domain * R := by
  obtain ⟨L, hL, hosc⟩ := exists_sum_inv_cellDiam_sq_mul_sub_average_sq_le (d := d) k
  let B := (d : ℝ) * |ρ|
  let C := 2 * (4 * B ^ 2 + B) * (4 * (((d : ℝ) + 1) / d ^ 2)) + L
  have hC : 0 ≤ C := by unfold C B; positivity
  refine ⟨√C, by positivity, fun M hρ e he R hR ht ↦ ?_⟩
  rw [brokenPolyLp_def, Submodule.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  have hj := M.sum_min_mul_sub_setAverage_sq_le (q := M.brokenPolyToLp 2 a) (k := k)
    (R := R) fun v q hv ↦ (real_inner_comm _ _).le.trans (ht v q hv)
  have hav (i) := average_congr (M.coeFn_brokenPolyToLp 2 a i)
  dsimp only at hj
  simp_rw [hav] at hj
  have hest := (M.norm_sq_le_sum_jump_sq_add_sum_oscillation hρ
    (M.coeFn_brokenPolyToLp 2 a)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hj (by positivity))
      (mul_le_mul_of_nonneg_left (hosc M a ha R ht) (sq_nonneg _)))
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hest.trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt hC]
  unfold C B
  ring

end TauCeti.SimplicialMesh
