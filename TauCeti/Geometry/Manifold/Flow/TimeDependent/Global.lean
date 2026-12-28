/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Time-dependent flows with complete suspension

Let `X` be a jointly `C¹` time-dependent vector field on a Hausdorff manifold `M` whose
suspension is complete, so that its time-dependent flow `φ_{s, t}` is defined at all times. This
file records consequences of the composition law `φ_{s, t} ∘ φ_{r, s} = φ_{r, t}`
(`TauCeti.timeDependentFlowOf_trans`) for the individual time maps and for maps moved by the flow.

* Flowing from `s` to `t` and back is the identity
  (`TauCeti.timeDependentFlowOf_symm`), so every time map is injective
  (`TauCeti.timeDependentFlowOf_injective`). These are the complete-suspension forms of
  `TauCeti.timeDependentFlowOf_symm_of_mem`, valid even on manifolds with boundary.
* Suppose also that `M` is boundaryless and its model space is complete. For a `C^n` field,
  `1 ≤ n`, and a `C^n` time function `τ`, moving a map `v` by the flow,
  `z ↦ φ_{r, τ z} (v z)`, preserves and reflects `C^n` regularity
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
  [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x}
  (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
include hcomplete

section Inverse

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

omit [BoundarylessManifold I M]

/-- **Flowing back undoes the flow.** If the suspension is complete, flowing from time `s` to
time `t` and then from `t` back to `s` is the identity. -/
theorem timeDependentFlowOf_symm (s t : ℝ) (x : M) :
    timeDependentFlowOf X t s (timeDependentFlowOf X s t x) = x := by
  rw [timeDependentFlowOf_trans hcomplete hX, timeDependentFlowOf_self]

/-- If the suspension is complete, every time map of the time-dependent flow is injective. -/
theorem timeDependentFlowOf_injective (s t : ℝ) : Injective (timeDependentFlowOf X s t) :=
  LeftInverse.injective (g := timeDependentFlowOf X t s) (timeDependentFlowOf_symm hcomplete hX s t)

end Inverse

/-- **Moving a map by the flow.** If the suspension of a `C^n` time-dependent field, `1 ≤ n`, on a
boundaryless Banach manifold is complete, and `τ` is a `C^n` time function, then
moving a map `v` by the flow, `z ↦ φ_{r, τ z} (v z)`, preserves and reflects `C^n` regularity:
`v` is recovered by flowing back from `τ z` to `r`. -/
theorem contMDiff_timeDependentFlowOf_comp_iff [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] (r : ℝ)
    {τ : N → ℝ} (hτ : ContMDiff J 𝓘(ℝ, ℝ) n τ) {v : N → M} :
    ContMDiff J I n (fun z ↦ timeDependentFlowOf X r (τ z) (v z)) ↔ ContMDiff J I n v := by
  have hΦ := contMDiff_timeDependentFlowOf hcomplete hn hX
  refine ⟨fun hw ↦ (hΦ.comp ((hτ.prodMk (contMDiff_const (c := r))).prodMk hw)).congr
    fun z ↦ ?_, fun hv ↦ hΦ.comp ((contMDiff_const.prodMk hτ).prodMk hv)⟩
  exact (timeDependentFlowOf_symm hcomplete (hX.of_le (by exact_mod_cast hn)) r (τ z) (v z)).symm

end TauCeti
