/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CovariantDerivative.ValueSpan

/-!
# Examples for actual value spans

Constant functions provide small checks that the actual value span can be proper and can be
preserved by an ambient linear map.
-/

public section

open scoped UpperHalfPlane

namespace TauCeti

section

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- If `w` is not in the span of `v`, the value span of the constant function `v` is proper. -/
example {v w : V} (hw : w ∉ Submodule.span ℂ {v}) :
    valueSpan (fun _ : ℍ ↦ v) ≠ ⊤ := by
  rw [valueSpan_const]
  intro h
  exact hw (h.symm ▸ Submodule.mem_top)

/-- A linear map preserving the span of `v` preserves the value span of the constant function
with value `v`. -/
example (T : V →ₗ[ℂ] V) {v : V} (hv : T v ∈ Submodule.span ℂ {v}) :
    valueSpan (fun _ : ℍ ↦ v) ≤ (valueSpan (fun _ : ℍ ↦ v)).comap T := by
  rw [valueSpan_const]
  exact Submodule.span_le.mpr fun y hy ↦ by simpa [Set.mem_singleton_iff.mp hy] using hv

end

end TauCeti
