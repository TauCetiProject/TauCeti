/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Banach

/-!
# A priori estimates from regularity

Let `X`, `Y` and `Z` be Banach spaces, and let `i : X → F₁`, `P : Y → F₁`, `j : Y → F` and
`k : Z → F` be continuous linear maps into Hausdorff topological vector spaces, with `k` injective.
Think of `F` and `F₁` as spaces of distributions, of `P` as a differential operator, and of `Z` as a
space of more regular elements of `Y`. A regularity statement says that every `y ∈ Y` with
`P y ∈ X` lies in `Z`. By the closed graph theorem it implies an a priori estimate: the norm of `y`
in `Z` is bounded by a multiple of `‖P y‖_X + ‖y‖_Y`.

The pairs `(x, y)` with `i x = P y` form a closed subspace of `X × Y`, hence a Banach space, and
the estimate is `ContinuousLinearMap.exists_norm_le_of_range_le_range` for the map
`(x, y) ↦ j y` on it and `k`.

## Main results

* `ContinuousLinearMap.exists_norm_le_mul_add_of_forall_exists`: the a priori estimate.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §11
  (elliptic estimates from elliptic regularity).
-/

public section

open Function

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
  {F F₁ : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [T2Space F₁]

/-- **A priori estimates from regularity.** Let `i : X →L[𝕜] F₁`, `P : Y →L[𝕜] F₁`,
`j : Y →L[𝕜] F` and `k : Z →L[𝕜] F` be continuous linear maps from Banach spaces into Hausdorff
topological vector spaces, with `k` injective. If every `y` with `i x = P y` for some `x` satisfies
`j y = k z` for some `z`, then there is a constant `C ≥ 0` with `‖z‖ ≤ C * (‖x‖ + ‖y‖)` whenever
`i x = P y` and `k z = j y`. -/
theorem exists_norm_le_mul_add_of_forall_exists (i : X →L[𝕜] F₁) (P : Y →L[𝕜] F₁) (j : Y →L[𝕜] F)
    (k : Z →L[𝕜] F) (hk : Injective k) (h : ∀ x y, i x = P y → ∃ z, k z = j y) :
    ∃ C ≥ 0, ∀ x y z, i x = P y → k z = j y → ‖z‖ ≤ C * (‖x‖ + ‖y‖) := by
  -- The Banach space of the pairs `(x, y)` with `i x = P y`.
  let Γ : Submodule 𝕜 (X × Y) :=
    LinearMap.eqLocus ((i ∘L fst 𝕜 X Y : X × Y →L[𝕜] F₁) : X × Y →ₗ[𝕜] F₁) (P ∘L snd 𝕜 X Y)
  have : CompleteSpace Γ := (isClosed_eq (i.continuous.comp continuous_fst)
    (P.continuous.comp continuous_snd)).completeSpace_coe
  obtain ⟨C, hC, hle⟩ := (j ∘L snd 𝕜 X Y ∘L Γ.subtypeL).exists_norm_le_of_range_le_range k hk <| by
    rintro _ ⟨q, rfl⟩
    obtain ⟨z, hz⟩ := h q.val.1 q.val.2 q.property
    exact ⟨z, hz⟩
  refine ⟨C, hC, fun x y z hxy hz ↦ (hle ⟨(x, y), hxy⟩ z hz).trans ?_⟩
  gcongr
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

end ContinuousLinearMap
