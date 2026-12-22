/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Invertibility and regularity of time-dependent flows

Let `X` be a jointly `C¹` time-dependent vector field on a Hausdorff manifold `M`, with flow
`φ_{s, t}` from time `s` to time `t`.

* If the suspension is complete, flowing from `s` to `t` and back is the identity
  (`TauCeti.timeDependentFlowOf_symm`), so every time map is injective
  (`TauCeti.timeDependentFlowOf_injective`). These are the complete-suspension forms of
  `TauCeti.timeDependentFlowOf_symm_of_mem`.
* On a boundaryless manifold with complete model space, for a `C^n` field and `C^n` time
  functions `σ`, `τ`, where `1 ≤ n`, moving a map `v` by the flow, `z ↦ φ_{σ z, τ z} (v z)`,
  preserves and reflects `C^n` regularity if each of these trajectories exists
  (`TauCeti.contMDiff_timeDependentFlowOf_comp_iff`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.48 (the fundamental theorem on time-dependent flows).
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M] {X : ℝ → (x : M) → TangentSpace I x}

section Inverse

variable (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hcomplete hX

/-- **Flowing back undoes the flow.** If the suspension is complete, flowing from time `s` to
time `t` and then from `t` back to `s` is the identity. -/
theorem timeDependentFlowOf_symm (s t : ℝ) (x : M) :
    timeDependentFlowOf X t s (timeDependentFlowOf X s t x) = x := by
  rw [timeDependentFlowOf_trans hcomplete hX, timeDependentFlowOf_self]

/-- If the suspension is complete, every time map of the time-dependent flow is injective. -/
theorem timeDependentFlowOf_injective (s t : ℝ) : Injective (timeDependentFlowOf X s t) :=
  LeftInverse.injective (g := timeDependentFlowOf X t s) (timeDependentFlowOf_symm hcomplete hX s t)

end Inverse

/-- **Moving a map by the flow.** Let `X` be jointly `C^n`, with `1 ≤ n`, on a boundaryless
Hausdorff manifold modelled on a complete normed space. If `σ` and `τ` are `C^n` and the flow
from `v z` at time `σ z` exists at time `τ z` for every `z`, the transported map is `C^n` exactly
when `v` is: flowing back from `τ z` to `σ z` recovers `v z`. -/
theorem contMDiff_timeDependentFlowOf_comp_iff [CompleteSpace E] [BoundarylessManifold I M]
    {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M] (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {σ τ : N → ℝ} (hσ : ContMDiff J 𝓘(ℝ, ℝ) n σ) (hτ : ContMDiff J 𝓘(ℝ, ℝ) n τ)
    {v : N → M} (h : ∀ z, ((σ z, τ z), v z) ∈ timeDependentFlowDomain X) :
    ContMDiff J I n (fun z ↦ timeDependentFlowOf X (σ z) (τ z) (v z)) ↔ ContMDiff J I n v := by
  have hback := fun z ↦ timeDependentFlowOf_symm_of_mem (hX.of_le (by exact_mod_cast hn)) (h z)
  refine ⟨fun hw ↦ ContMDiff.congr (f := fun z ↦
    timeDependentFlowOf X (τ z) (σ z) (timeDependentFlowOf X (σ z) (τ z) (v z))) ?_
      (fun z ↦ (hback z).2.symm), fun hv z ↦ ?_⟩
  · exact fun z ↦ contMDiffAt_timeDependentFlowOf_comp hn hX (hτ z) (hσ z) (hw z) (hback z).1
  · exact contMDiffAt_timeDependentFlowOf_comp hn hX (hσ z) (hτ z) (hv z) (h z)

end TauCeti
