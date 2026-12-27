/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded lifts on a finite-dimensional subspace

Let `A : W → X` and `B : V → X` be linear maps over a complete nontrivially normed field, with `V`
and `W` normed, and let `E` be a finite-dimensional subspace of `V` on which every value of `B` is a
value of `A`. The preimages under `A` can then be chosen with norm at most a constant times the norm
of the argument. No topology on `X` and no continuity of `A` or `B` is needed, because the preimages
can be chosen linearly and, the field being complete, a linear map on `E` is bounded.

For a surjective continuous linear map between Banach spaces, Mathlib's
`ContinuousLinearMap.exists_preimage_norm_le` gives such preimages by the open mapping theorem.

## Main results

* `LinearMap.exists_apply_eq_and_norm_le_of_finiteDimensional`: the bounded choice of preimages.
-/

public section

/-- Over a complete nontrivially normed field, if every value of the linear map `B` on a
finite-dimensional subspace `E` of a normed space is a value of the linear map `A`, then for some
constant `C` every `u ∈ E` has a `w` with `A w = B u` and `‖w‖ ≤ C ‖u‖`. -/
theorem LinearMap.exists_apply_eq_and_norm_le_of_finiteDimensional {𝕜 V W X : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [AddCommMonoid X] [Module 𝕜 X]
    (A : W →ₗ[𝕜] X) (B : V →ₗ[𝕜] X) (E : Submodule 𝕜 V) [FiniteDimensional 𝕜 E]
    (h : ∀ u ∈ E, ∃ w, A w = B u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ E, ∃ w, A w = B u ∧ ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨L, hL⟩ := Module.projective_lifting_property A.rangeRestrict
    ((B ∘ₗ E.subtype).codRestrict A.range fun u ↦ h u u.property) A.surjective_rangeRestrict
  let g : E →L[𝕜] W := L.toContinuousLinearMap
  exact ⟨‖g‖, g.opNorm_nonneg, fun u hu ↦
    ⟨g ⟨u, hu⟩, congrArg Subtype.val (LinearMap.congr_fun hL ⟨u, hu⟩), g.le_opNorm ⟨u, hu⟩⟩⟩

end
