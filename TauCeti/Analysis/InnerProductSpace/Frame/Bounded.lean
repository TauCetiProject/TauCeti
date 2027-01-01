/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# The bounded analysis map of a finite family

The analysis map `x ↦ (⟪vᵢ, x⟫)ᵢ` of a finite family `v` is bounded, without finiteness of the
ambient space. In a Hilbert space its adjoint is the synthesis map `a ↦ ∑ᵢ aᵢ vᵢ`.

## Main definitions and results

* `TauCeti.analysisMapCLM`: the analysis map as a bounded map.
* `TauCeti.adjoint_analysisMapCLM`, `TauCeti.adjoint_toContinuousLinearMap_synthesisMap`: in a
  Hilbert space, the bounded analysis map and the synthesis map are adjoint to each other.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The analysis map `x ↦ (⟪vᵢ, x⟫)ᵢ` of a finite family `v` as a bounded map. The ambient space
need not be finite-dimensional. -/
noncomputable def analysisMapCLM (v : ι → E) : E →L[𝕜] EuclideanSpace 𝕜 ι where
  toLinearMap := analysisMap 𝕜 v
  cont := by
    have h : Continuous fun x ↦ WithLp.toLp 2 fun i ↦ ⟪v i, x⟫_𝕜 := by fun_prop
    exact h.congr fun x ↦ by ext i; simp

omit [Fintype ι] in
/-- The linear map underlying the bounded analysis map is the analysis map. -/
@[simp]
theorem toLinearMap_analysisMapCLM (v : ι → E) :
    (analysisMapCLM 𝕜 v).toLinearMap = analysisMap 𝕜 v :=
  (rfl)

omit [Fintype ι] in
/-- The bounded analysis map and the analysis map are the same function. -/
@[simp]
theorem coe_analysisMapCLM (v : ι → E) : ⇑(analysisMapCLM 𝕜 v) = analysisMap 𝕜 v :=
  (rfl)

/-- In a Hilbert space, the adjoint of the bounded analysis map is the synthesis map. -/
@[simp]
theorem adjoint_analysisMapCLM [CompleteSpace E] (v : ι → E) :
    ContinuousLinearMap.adjoint (analysisMapCLM 𝕜 v) =
      (synthesisMap 𝕜 v).toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun a x ↦ by
    simpa using inner_synthesisMap_left v a x).symm

/-- In a Hilbert space, the adjoint of the synthesis map is the bounded analysis map. -/
@[simp]
theorem adjoint_toContinuousLinearMap_synthesisMap [CompleteSpace E] (v : ι → E) :
    ContinuousLinearMap.adjoint (synthesisMap 𝕜 v).toContinuousLinearMap =
      analysisMapCLM 𝕜 v := by
  rw [← adjoint_analysisMapCLM, ContinuousLinearMap.adjoint_adjoint]

end TauCeti
