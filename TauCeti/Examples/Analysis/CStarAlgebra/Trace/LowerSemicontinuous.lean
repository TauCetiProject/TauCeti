/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Ideal
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import Mathlib.Topology.UrysohnsLemma

/-!
# Checks: a lower semicontinuous trace that is not semifinite

Let `x₀` be a point of a locally compact Hausdorff space `X`. The functions in `C₀(X, ℂ)` vanishing
at `x₀` form a proper closed ideal. Extending the zero trace on it by infinity gives the trace on
`C₀(X, ℂ)` that is `0` at the functions vanishing at `x₀` and `∞` at the others. It is lower
semicontinuous, but neither semifinite nor densely defined (`TauCeti.TraceExamples.pointTrace`).
-/

public section

open scoped ENNReal ZeroAtInfty

namespace TauCeti.TraceExamples

variable {X : Type*} [TopologicalSpace X]

/-- The ideal of the functions in `C₀(X, ℂ)` vanishing at `x₀`. -/
noncomputable def vanishingIdeal (x₀ : X) : TwoSidedIdeal C₀(X, ℂ) :=
  TwoSidedIdeal.ker (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ ℂ x₀)

/-- Membership in `vanishingIdeal x₀`. -/
@[simp]
theorem mem_vanishingIdeal {x₀ : X} {f : C₀(X, ℂ)} : f ∈ vanishingIdeal x₀ ↔ f x₀ = 0 := by
  simp [vanishingIdeal, TwoSidedIdeal.mem_ker]

/-- `vanishingIdeal x₀` is closed. -/
instance isClosed_vanishingIdeal (x₀ : X) : IsClosed (vanishingIdeal x₀ : Set C₀(X, ℂ)) := by
  have h : (vanishingIdeal x₀ : Set C₀(X, ℂ)) =
      ZeroAtInftyContinuousMap.evalCLM ℂ x₀ ⁻¹' {(0 : ℂ)} := by
    ext f
    simp
  rw [h]
  exact isClosed_singleton.preimage (ZeroAtInftyContinuousMap.evalCLM ℂ x₀).continuous

/-- On a locally compact Hausdorff space, some function in `C₀(X, ℂ)` does not vanish at `x₀`. -/
theorem vanishingIdeal_ne_top [LocallyCompactSpace X] [T2Space X] (x₀ : X) :
    vanishingIdeal x₀ ≠ ⊤ := by
  obtain ⟨φ, hφ, -, hφc, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x₀)) isClosed_empty (Set.disjoint_empty _)
  let f : C₀(X, ℂ) := ⟨⟨fun x ↦ (φ x : ℂ), by fun_prop⟩,
    (hφc.comp_left Complex.ofReal_zero).is_zero_at_infty⟩
  have hf : f x₀ = 1 := by simpa [f] using hφ rfl
  intro h
  have : f ∈ vanishingIdeal x₀ := h ▸ trivial
  simp [hf] at this

/-- The map that is `0` at the functions in `C₀(X, ℂ)` vanishing at `x₀` and `∞` at the others. -/
noncomputable def pointTrace (x₀ : X) : C₀(X, ℂ) → ℝ≥0∞ :=
  Function.extend ((↑) : vanishingIdeal x₀ → C₀(X, ℂ)) 0 ⊤

/-- `pointTrace x₀` is `0` at the functions vanishing at `x₀`. -/
theorem pointTrace_of_eq_zero {x₀ : X} {f : C₀(X, ℂ)} (hf : f x₀ = 0) :
    pointTrace x₀ f = 0 :=
  Function.extend_val_apply (mem_vanishingIdeal.2 hf)

/-- `pointTrace x₀` is `∞` at the functions not vanishing at `x₀`. -/
theorem pointTrace_of_ne_zero {x₀ : X} {f : C₀(X, ℂ)} (hf : f x₀ ≠ 0) :
    pointTrace x₀ f = ∞ :=
  Function.extend_val_apply' (mt mem_vanishingIdeal.1 hf)

variable [PartialOrder C₀(X, ℂ)]

/-- `pointTrace x₀` is lower semicontinuous on the positive cone. -/
theorem lowerSemicontinuousOn_pointTrace (x₀ : X) :
    LowerSemicontinuousOn (pointTrace x₀) {f | 0 ≤ f} :=
  lowerSemicontinuousOn_extend_coe_top_iff.2 lowerSemicontinuousOn_const

variable [StarOrderedRing C₀(X, ℂ)]

/-- `pointTrace x₀` is a trace. -/
theorem isTrace_pointTrace (x₀ : X) : IsTrace (pointTrace x₀) :=
  IsTrace.zero.extend_coe_top

/-- `pointTrace x₀` is not semifinite. -/
theorem not_isSemifinite_pointTrace [LocallyCompactSpace X] [T2Space X] (x₀ : X) :
    ¬ IsSemifinite (pointTrace x₀) :=
  mt isSemifinite_extend_coe_top_zero_iff.1 (vanishingIdeal_ne_top x₀)

/-- `pointTrace x₀` is not densely defined. -/
theorem not_isDenselyDefined_pointTrace [LocallyCompactSpace X] [T2Space X] (x₀ : X) :
    ¬ IsDenselyDefined (pointTrace x₀) :=
  fun h ↦ vanishingIdeal_ne_top x₀ (isDenselyDefined_extend_coe_top_iff.1 h).1

end TauCeti.TraceExamples
