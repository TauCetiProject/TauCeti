/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Ideal
public import TauCeti.Analysis.CStarAlgebra.ContinuousMap.EvalKer
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Checks: a lower semicontinuous trace that is not semifinite

Let `x₀` be a point of a locally compact regular space `X`, for example of a locally compact
Hausdorff space. The functions in `C₀(X, ℂ)` vanishing at `x₀` form a proper closed ideal
(`ZeroAtInftyContinuousMap.vanishingIdeal`). Extending the zero trace on it by infinity gives the
trace on `C₀(X, ℂ)` that is `0` at the functions vanishing at `x₀` and `∞` at the others. It is
lower semicontinuous, but neither semifinite nor densely defined
(`TauCeti.TraceExamples.pointTrace`).
-/

public section

open ZeroAtInftyContinuousMap
open scoped ENNReal ZeroAtInfty

namespace TauCeti.TraceExamples

variable {X : Type*} [TopologicalSpace X]

/-- The map that is `0` at the functions in `C₀(X, ℂ)` vanishing at `x₀` and `∞` at the others. -/
noncomputable def pointTrace (x₀ : X) : C₀(X, ℂ) → ℝ≥0∞ :=
  Function.extend ((↑) : vanishingIdeal ℂ x₀ → C₀(X, ℂ)) 0 ⊤

/-- `pointTrace x₀` is the extension by infinity of the zero trace on the functions vanishing at
`x₀`. -/
theorem pointTrace_def (x₀ : X) :
    pointTrace x₀ =
      Function.extend ((↑) : vanishingIdeal ℂ x₀ → C₀(X, ℂ))
        (0 : vanishingIdeal ℂ x₀ → ℝ≥0∞) ⊤ := (rfl)

/-- `pointTrace x₀` is `0` at the functions vanishing at `x₀`. -/
@[simp]
theorem pointTrace_of_eq_zero {x₀ : X} {f : C₀(X, ℂ)} (hf : f x₀ = 0) :
    pointTrace x₀ f = 0 :=
  Function.extend_val_apply (mem_vanishingIdeal.2 hf)

/-- `pointTrace x₀` is `∞` at the functions not vanishing at `x₀`. -/
@[simp]
theorem pointTrace_of_ne_zero {x₀ : X} {f : C₀(X, ℂ)} (hf : f x₀ ≠ 0) :
    pointTrace x₀ f = ∞ :=
  Function.extend_val_apply' (mt mem_vanishingIdeal.1 hf)

variable [PartialOrder C₀(X, ℂ)]

/-- `pointTrace x₀` is lower semicontinuous on the positive cone. -/
theorem lowerSemicontinuousOn_pointTrace (x₀ : X) :
    LowerSemicontinuousOn (pointTrace x₀) {f | 0 ≤ f} :=
  (isClosed_vanishingIdeal x₀).isClosedEmbedding_subtypeVal.lowerSemicontinuousOn_extend_top_iff.2
    lowerSemicontinuousOn_const

variable [StarOrderedRing C₀(X, ℂ)]

/-- `pointTrace x₀` is a trace. -/
theorem isTrace_pointTrace (x₀ : X) : IsTrace (pointTrace x₀) :=
  IsTrace.zero.extend_coe_top

/-- `pointTrace x₀` is not semifinite. -/
theorem not_isSemifinite_pointTrace [LocallyCompactSpace X] [RegularSpace X] (x₀ : X) :
    ¬ IsSemifinite (pointTrace x₀) :=
  mt isSemifinite_extend_coe_top_zero_iff.1 (vanishingIdeal_ne_top x₀)

/-- `pointTrace x₀` is not densely defined. -/
theorem not_isDenselyDefined_pointTrace [LocallyCompactSpace X] [RegularSpace X] (x₀ : X) :
    ¬ IsDenselyDefined (pointTrace x₀) :=
  fun h ↦ vanishingIdeal_ne_top x₀ (isDenselyDefined_extend_coe_top_iff.1 h).1

end TauCeti.TraceExamples
