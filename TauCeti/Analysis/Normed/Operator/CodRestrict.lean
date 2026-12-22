/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Continuous linear maps with values in a space included in another

Let `ι : Y → Z` be an injective linear map, for example the inclusion of a normed space `Y` of
functions or distributions in the space `Z` of all of them; `Z` needs no topology. A linear map
`f : X → Z` such that every `f x` is `ι y` for some `y` with `‖y‖ ≤ C ‖x‖` factors through a
continuous linear map `X → Y`. It is `LinearMap.mkContinuousCodRestrictOfInjective`, the continuous
version of `LinearMap.codRestrictOfInjective`.
-/

public section

noncomputable section

namespace LinearMap

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [AddCommGroup Z] [Module 𝕜 Z]
  (f : X →ₗ[𝕜] Z) (ι : Y →ₗ[𝕜] Z) (hι : Function.Injective ι)
  (h : ∃ C : ℝ, ∀ x, ∃ y, ι y = f x ∧ ‖y‖ ≤ C * ‖x‖)

/-- The continuous linear map `X → Y` through which a linear map `f : X → Z` factors, when
`ι : Y → Z` is an injective linear map and every `f x` is `ι y` for some `y` with `‖y‖ ≤ C ‖x‖`. -/
def mkContinuousCodRestrictOfInjective : X →L[𝕜] Y :=
  (f.codRestrictOfInjective ι hι fun x ↦
    mem_range.2 ((h.choose_spec x).imp fun _ hy ↦ hy.1)).mkContinuousOfExistsBound <|
      h.imp fun C hC x ↦ by
        obtain ⟨y, hy, hyC⟩ := hC x
        rwa [← hι (hy.trans (codRestrictOfInjective_comp_apply f ι hι _ x).symm)]

@[simp]
theorem apply_mkContinuousCodRestrictOfInjective (x : X) :
    ι (f.mkContinuousCodRestrictOfInjective ι hι h x) = f x := by
  rw [mkContinuousCodRestrictOfInjective, mkContinuousOfExistsBound_apply,
    codRestrictOfInjective_comp_apply]

end LinearMap
