/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.Free
public import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# The derivative of a path normalized to determinant one

Along a differentiable path `Γ` of positive determinant in a finite-dimensional real inner product
space, Jacobi's formula `(det Γ)' = det Γ · tr (Γ' Γ⁻¹)` shows that the normalized path
`G = (det Γ)^(-1/n) Γ` (`ContinuousLinearMap.normalizeDet`) solves the linear equation `G' = Y G`
for the trace-free part `Y = Γ' Γ⁻¹ - (1 / n) tr (Γ' Γ⁻¹) 1` of the logarithmic derivative of `Γ`.

## Main results

* `HasDerivAt.normalizeDet`: the normalized path solves `G' = Y G` for the trace-free part `Y` of
  the logarithmic derivative.
-/

public section

open ContinuousLinearMap TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Normalizing a path to determinant one.** Along a path `Γ` of positive determinant, the
normalized path `(det Γ)^(-1/n) Γ` solves the linear equation `G' = Y G` for the trace-free part
`Y` of the logarithmic derivative `Γ' Γ⁻¹` of `Γ`, by Jacobi's formula. -/
theorem HasDerivAt.normalizeDet {Γ : ℝ → E →L[ℝ] E} {Γ' : E →L[ℝ] E} {t : ℝ}
    (hΓ : HasDerivAt Γ Γ' t) (hpos : 0 < (Γ t).det) :
    HasDerivAt (fun t ↦ normalizeDet (Γ t))
      (traceFreePart ℝ E (Γ' ∘L (Γ t).inverse) * normalizeDet (Γ t)) t := by
  have hinv := isInvertible_iff_det_ne_zero.2 hpos.ne'
  have hAB : Γ t ∘L (Γ t).inverse = 1 := hinv.self_comp_inverse
  have htr := LinearMap.trace_comp_comm' ((Γ t).inverse : E →ₗ[ℝ] E) (Γ' : E →ₗ[ℝ] E)
  have hD : HasDerivAt (fun t ↦ (Γ t).det) ((Γ t).det * traceCLM ℝ E ((Γ t).inverse ∘L Γ')) t := by
    refine ((hasFDerivAt_det_of_comp_eq_one hAB).comp_hasDerivAt t hΓ).congr_deriv ?_
    simp
  simp only [ContinuousLinearMap.normalizeDet_def]
  refine ((hD.rpow_const (Or.inl hpos.ne')).smul hΓ).congr_deriv ?_
  simp only [traceFreePart_apply, traceCLM_apply,
    Real.rpow_sub_one hpos.ne', ContinuousLinearMap.mul_def, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  match_scalars
  · ring
  · field_simp
    rw [htr]
