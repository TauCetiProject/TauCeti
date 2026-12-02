/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Equivalence of norms on a finite-dimensional subspace

On a finite-dimensional normed space all norms are equivalent, and every linear map out of it is
continuous (`LinearMap.toContinuousLinearMap`). This file records the form of that fact used for
subspaces of spaces that carry no norm of their own, such as spaces of smooth sections: let `S` be
a finite-dimensional subspace of a vector space `X`, and `D : X → Y` a linear map into a normed
space which is injective on `S`, so that `‖D ·‖` is a norm on `S`. Then every linear map
`L : X → Z` into a normed space is bounded on `S` for that norm: `‖L w‖ ≤ C ‖D w‖` for `w ∈ S`
(`LinearMap.exists_norm_le_mul_norm_of_injOn`). For instance a finite-dimensional space of smooth
functions is bounded in any one Sobolev norm by any other.

## Main results

* `LinearMap.exists_norm_le_mul_norm_of_injOn`: on a finite-dimensional subspace, a linear map into
  a normed space that is injective there dominates every other linear map into a normed space.
-/

public section

namespace LinearMap

/-- **Norms on a finite-dimensional subspace are equivalent.** Let `S` be a finite-dimensional
subspace of a vector space `X` and `D : X → Y` a linear map into a normed space which is injective
on `S`. Then `D` dominates every linear map `L : X → Z` into a normed space on `S`: there is `C`
with `‖L w‖ ≤ C ‖D w‖` for every `w ∈ S`. -/
theorem exists_norm_le_mul_norm_of_injOn {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup X] [Module 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (L : X →ₗ[𝕜] Z) {D : X →ₗ[𝕜] Y}
    {S : Submodule 𝕜 X} [FiniteDimensional 𝕜 S] (hD : Set.InjOn D S) :
    ∃ C, ∀ w ∈ S, ‖L w‖ ≤ C * ‖D w‖ := by
  -- `D` identifies `S` with the finite-dimensional normed space `D S`, on which `L ∘ D⁻¹` is
  -- continuous.
  have hinj : Function.Injective (D.domRestrict S) := fun a b h ↦
    Subtype.ext (hD a.property b.property h)
  set e := LinearEquiv.ofInjective _ hinj
  have := e.finiteDimensional
  set g := LinearMap.toContinuousLinearMap (L.domRestrict S ∘ₗ e.symm.toLinearMap)
  refine ⟨‖g‖, fun w hw ↦ ?_⟩
  have he : e ⟨w, hw⟩ = ⟨D w, ⟨w, hw⟩, rfl⟩ := Subtype.ext (LinearEquiv.ofInjective_apply _ _)
  have hg : g ⟨D w, ⟨w, hw⟩, rfl⟩ = L w := by simp [g, ← he]
  rw [← hg]
  exact g.le_opNorm _

end LinearMap
