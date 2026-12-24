/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of rank-one operators

For square-integrable curves `u` and `v` in a Hilbert space the operator-valued Bochner integral
`∫ t, rankOne 𝕜 (u t) (v t) ∂μ` exists (`MeasureTheory.MemLp.integrable_rankOne`). It acts by
`f ↦ ∫ t, ⟪v t, f⟫ • u t ∂μ` (`MeasureTheory.integral_rankOne_apply`), and its matrix coefficients
are `∫ t, ⟪v t, f⟫ * ⟪g, u t⟫ ∂μ` (`MeasureTheory.inner_integral_rankOne_apply`). It is compact,
since every Bochner integral of compact operators is compact
(`ContinuousLinearMap.isCompactOperator_integral`).
-/

public section

open InnerProductSpace MeasureTheory

variable {X 𝕜 E F : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]

namespace ContinuousLinearMap

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]

/-- A Bochner integral of compact operators is a compact operator. No integrability is needed,
since otherwise the integral is `0`. -/
theorem isCompactOperator_integral {T : X → E →L[𝕜] F} (hT : ∀ x, IsCompactOperator (T x)) :
    IsCompactOperator (∫ x, T x ∂μ : E →L[𝕜] F) :=
  integral_mem_of_isClosed (K := compactOperator (RingHom.id 𝕜) E F)
    isClosed_setOfPred_isCompactOperator (.of_forall hT)

end ContinuousLinearMap

namespace MeasureTheory

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] {u : X → E} {v : X → F}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The rank-one operators built from two square-integrable curves are integrable. -/
theorem MemLp.integrable_rankOne (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun t ↦ rankOne 𝕜 (u t) (v t)) μ := by
  rw [← integrable_norm_iff (hu.aestronglyMeasurable.rankOne hv.aestronglyMeasurable)]
  simp only [norm_rankOne]
  exact hu.norm.integrable_mul hv.norm

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The integral of the rank-one operators `u t ⊗ v t` acts by `f ↦ ∫ t, ⟪v t, f⟫ • u t ∂μ`. -/
theorem integral_rankOne_apply (h : Integrable (fun t ↦ rankOne 𝕜 (u t) (v t)) μ) (f : F) :
    (∫ t, rankOne 𝕜 (u t) (v t) ∂μ) f = ∫ t, ⟪v t, f⟫ • u t ∂μ := by
  simp [ContinuousLinearMap.integral_apply h]

/-- The matrix coefficients of the integral of the rank-one operators `u t ⊗ v t`. -/
theorem inner_integral_rankOne_apply [CompleteSpace E]
    (h : Integrable (fun t ↦ rankOne 𝕜 (u t) (v t)) μ) (f : F) (g : E) :
    ⟪g, (∫ t, rankOne 𝕜 (u t) (v t) ∂μ) f⟫ = ∫ t, ⟪v t, f⟫ * ⟪g, u t⟫ ∂μ := by
  rw [ContinuousLinearMap.integral_apply h, ← innerSL_apply_apply 𝕜 g,
    ← (innerSL 𝕜 g).integral_comp_comm (h.apply_continuousLinearMap f)]
  simp

end MeasureTheory
