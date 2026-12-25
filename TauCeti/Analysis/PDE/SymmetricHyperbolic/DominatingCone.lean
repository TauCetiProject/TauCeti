/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous dominating cones of quasilinear symmetric hyperbolic systems

At an admissible state `U`, the symbol `ζ₀ A⁰(U) + Σᵢ ζᵢ Aⁱ(U)` of a quasilinear symmetric
hyperbolic system is positive semidefinite as soon as the time component `ζ₀` is large compared
with the spatial part `ζ′` of the covector. Quantitatively, the trace of `A⁰(U)⁻¹` controls the
squared length of a vector by its `A⁰(U)`-quadratic value, and the Frobenius norms of the `Aⁱ(U)`
control their quadratic forms. Hence the round cone centred at zero with speed

  `1 + tr (A⁰(U)⁻¹) · Σᵢ ‖Aⁱ(U)‖`

dominates the system at `U`. This speed depends continuously on the state in the admissible
region, since inversion is continuous at invertible matrices. So every system has a continuous
dominating cone map, which is the cone field along which causal curves, causal pasts and domains of
dependence of a classical solution are formed. On a compact set of admissible states the speed is
bounded, so a single round cone with any prescribed centre dominates at all of them.

## Main declarations

* `TauCeti.QuasilinearSystem.dominatingSpeed`: the speed `1 + tr (A⁰(U)⁻¹) · Σᵢ ‖Aⁱ(U)‖`.
* `TauCeti.QuasilinearSystem.dominates_dominatingSpeed`: the cone with this speed centred at zero
  dominates at every state.
* `TauCeti.QuasilinearSystem.continuousOn_dominatingSpeed`: the speed is continuous on the
  admissible states.
* `TauCeti.QuasilinearSystem.exists_forall_mul_dotProduct_self_le_of_isCompact`: on a compact set
  of admissible states the time coefficient is bounded below by a positive constant.
* `TauCeti.QuasilinearSystem.exists_continuousOn_dominates`: a continuous dominating cone map
  exists.
* `TauCeti.QuasilinearSystem.exists_forall_dominates_of_isCompact`: maximal speed, a single cone
  with prescribed centre dominates on a compact set of admissible states.

## References

* K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*, Comm. Pure Appl. Math.
  7 (1954), 345–392.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
-/

public section

open Set Matrix ContinuousLinearMap
open scoped Matrix.Norms.Frobenius

namespace TauCeti

namespace QuasilinearSystem

variable {n N : ℕ} (Q : QuasilinearSystem n N)

/-- A speed for which the round cone centred at zero dominates the system at an admissible
state: `1 + tr (A⁰(U)⁻¹) · Σᵢ ‖Aⁱ(U)‖`, with the Frobenius norms of the spatial coefficients. -/
noncomputable def dominatingSpeed (U : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 + (Q.timeCoefficient U)⁻¹.trace * ∑ i, ‖Q.spaceCoefficient i U‖

/-- The dominating speed is `1 + tr (A⁰(U)⁻¹) · Σᵢ ‖Aⁱ(U)‖`, for the Frobenius norm. -/
theorem dominatingSpeed_def (U : EuclideanSpace ℝ (Fin N)) :
    Q.dominatingSpeed U =
      1 + (Q.timeCoefficient U)⁻¹.trace * ∑ i, ‖Q.spaceCoefficient i U‖ := (rfl)

/-- The trace of the inverse time coefficient is nonnegative at every state: it is the trace of
a positive definite matrix at an admissible state, and zero elsewhere. -/
private theorem trace_inv_timeCoefficient_nonneg (U : EuclideanSpace ℝ (Fin N)) :
    0 ≤ (Q.timeCoefficient U)⁻¹.trace := by
  by_cases hU : U ∈ Q.domain
  · exact (Q.posDef_timeCoefficient U hU).inv.posSemidef.trace_nonneg
  · simp [Q.timeCoefficient_of_notMem U hU]

/-- The dominating speed is at least one. -/
theorem one_le_dominatingSpeed (U : EuclideanSpace ℝ (Fin N)) : 1 ≤ Q.dominatingSpeed U :=
  le_add_of_nonneg_right <| mul_nonneg (Q.trace_inv_timeCoefficient_nonneg U) <|
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The dominating speed is positive. -/
theorem dominatingSpeed_pos (U : EuclideanSpace ℝ (Fin N)) : 0 < Q.dominatingSpeed U :=
  zero_lt_one.trans_le (Q.one_le_dominatingSpeed U)

/-- The trace of the inverse time coefficient depends continuously on the state in the admissible
region. -/
theorem continuousOn_trace_inv_timeCoefficient :
    ContinuousOn (fun V ↦ (Q.timeCoefficient V)⁻¹.trace) Q.domain := by
  intro U hU
  have hA : ContinuousAt Q.timeCoefficient U :=
    Q.continuousOn_timeCoefficient.continuousAt (Q.isOpen_domain.mem_nhds hU)
  exact ((continuous_id.matrix_trace.continuousAt).comp
    (hA.matrix_inv (Q.posDef_timeCoefficient U hU).det_pos.ne')).continuousWithinAt

/-- On a compact set of admissible states the time coefficient is bounded below by a positive
constant. -/
theorem exists_forall_mul_dotProduct_self_le_of_isCompact {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKQ : K ⊆ Q.domain) :
    ∃ c, 0 < c ∧ ∀ U ∈ K, ∀ ξ : Fin N → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ Q.timeCoefficient U *ᵥ ξ := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (Q.continuousOn_trace_inv_timeCoefficient.mono hKQ)
  have hB1 : 0 < max B 1 := lt_max_of_lt_right one_pos
  refine ⟨(max B 1)⁻¹, inv_pos.2 hB1, fun U hU ξ ↦ ?_⟩
  have hA := Q.posDef_timeCoefficient U (hKQ hU)
  have hq : 0 ≤ ξ ⬝ᵥ Q.timeCoefficient U *ᵥ ξ := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg ξ
  rw [inv_mul_le_iff₀ hB1, mul_comm]
  exact (hA.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv ξ).trans
    (mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hU)).trans (le_max_left B 1)) hq)

/-- The dominating speed depends continuously on the state in the admissible region. -/
theorem continuousOn_dominatingSpeed : ContinuousOn Q.dominatingSpeed Q.domain := by
  have hspace : ContinuousOn (fun V ↦ ∑ i, ‖Q.spaceCoefficient i V‖) Q.domain :=
    continuousOn_finsetSum _ fun i _ ↦
      continuous_norm.comp_continuousOn (Q.continuousOn_spaceCoefficient i)
  exact continuousOn_const.add (Q.continuousOn_trace_inv_timeCoefficient.mul hspace)

/-- The round cone centred at zero with speed `dominatingSpeed` dominates the system at every
state. Outside the admissible region the symbol vanishes, so domination there is trivial. -/
theorem dominates_dominatingSpeed (U : EuclideanSpace ℝ (Fin N)) :
    Q.Dominates U (Q.dominatingSpeed U) 0 := by
  refine (Q.dominates_iff _ _ _).2 ⟨Q.dominatingSpeed_pos U, fun ζ hζ ↦ ?_⟩
  by_cases hU : U ∈ Q.domain
  swap
  · simpa [symbol_apply, Q.timeCoefficient_of_notMem U hU,
      Q.spaceCoefficient_of_notMem _ U hU] using PosSemidef.zero
  set ζ' := ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  set T := (Q.timeCoefficient U)⁻¹.trace
  set S := ∑ i, ‖Q.spaceCoefficient i U‖
  have hA := Q.posDef_timeCoefficient U hU
  have hζ₀ : (1 + T * S) * ‖ζ'‖ ≤ ζ (1, 0) := by
    simpa only [dominatingSpeed_def] using hζ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact Q.isHermitian_symbol U ζ
  rw [star_trivial, dotProduct_symbol_mulVec]
  have hq : 0 ≤ x ⬝ᵥ Q.timeCoefficient U *ᵥ x := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hs : x ⬝ᵥ x ≤ (x ⬝ᵥ Q.timeCoefficient U *ᵥ x) * T :=
    hA.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv x
  -- Each spatial term is at least `-‖ζ'‖ ‖Aⁱ‖ |x|²`.
  have hterm (i : Fin n) : -(‖ζ'‖ * ‖Q.spaceCoefficient i U‖ * (x ⬝ᵥ x)) ≤
      ζ (0, EuclideanSpace.single i 1) * (x ⬝ᵥ Q.spaceCoefficient i U *ᵥ x) := by
    have hζi : |ζ (0, EuclideanSpace.single i 1)| ≤ ‖ζ'‖ := by
      simpa [ζ', Real.norm_eq_abs] using ζ'.le_opNorm (EuclideanSpace.single i 1)
    refine neg_le_of_abs_le ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hζi (abs_dotProduct_mulVec_le_frobenius_norm_mul _ x) (abs_nonneg _)
      (norm_nonneg _)
  have hsum : -(‖ζ'‖ * S * (x ⬝ᵥ x)) ≤
      ∑ i, ζ (0, EuclideanSpace.single i 1) * (x ⬝ᵥ Q.spaceCoefficient i U *ᵥ x) := by
    simp only [S, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hζ₀ hq, mul_le_mul_of_nonneg_left hs
    (mul_nonneg (norm_nonneg ζ') hS), norm_nonneg ζ', mul_nonneg (norm_nonneg ζ') hq]

/-- Every quasilinear symmetric hyperbolic system has a continuous dominating cone map: a choice
of a round cone that dominates the system at each state and is continuous on the admissible
states. -/
theorem exists_continuousOn_dominates :
    ∃ κ : EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin n),
      ContinuousOn κ Q.domain ∧ ∀ U, Q.Dominates U (κ U).1 (κ U).2 :=
  ⟨fun U ↦ (Q.dominatingSpeed U, 0), Q.continuousOn_dominatingSpeed.prodMk continuousOn_const,
    Q.dominates_dominatingSpeed⟩

/-- **Maximal speed.** On a compact set of admissible states, a single round cone with any
prescribed centre dominates the system at every state. -/
theorem exists_forall_dominates_of_isCompact {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKQ : K ⊆ Q.domain) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ M, 0 < M ∧ ∀ U ∈ K, Q.Dominates U M w := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (Q.continuousOn_dominatingSpeed.mono hKQ)
  refine ⟨max B 1 + ‖w‖, by positivity, fun U hU ↦
    Dominates.mono Q (Q.dominates_dominatingSpeed U) ?_⟩
  rw [sub_zero]
  exact add_le_add_left ((hB (mem_image_of_mem _ hU)).trans (le_max_left B 1)) ‖w‖

end QuasilinearSystem

end TauCeti
