/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Representing a pairing on a finite-dimensional subspace

A sesquilinear pairing with a test space determines a linear map to any finite-dimensional
subspace of that space by Riesz representation. The map accounts for the pairing on the entire
test space precisely when the pairing vanishes on the orthogonal complement. It is surjective
precisely when every nonzero test vector in the subspace pairs nontrivially with some source vector.

This is the linear-algebra step of representing a diagonal period by a form of fixed level,
as in `New.Data.exists_isFlatRestriction_range_eq_top` in
[`New/Determinant/AuxiliaryForms/FirstPath.lean` of lsernau/grh-lean][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/FirstPath.lean
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] (W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W]

/-- The linear map representing a pairing with the test space `E` on the finite-dimensional
subspace `W`. The pairing is conjugate-linear in its source variable and linear in the test. -/
noncomputable def rieszRestrict (B : F →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) : F →ₗ[𝕜] W := by
  letI : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  exact (toDual 𝕜 W).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (W.subtype.dualMap.comp B))

/-- The Riesz representative recovers the pairing on every test in the subspace. -/
@[simp] theorem inner_rieszRestrict_left (B : F →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (v : F) (w : W) :
    ⟪(W.rieszRestrict B v : E), (w : E)⟫_𝕜 = B v w := by
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  rw [← Submodule.coe_inner]
  simp [rieszRestrict]

/-- A map into `W` is the Riesz restriction exactly when its inner products on `W` agree with
those of the pairing. -/
theorem eq_rieszRestrict_iff (B : F →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (R : F →ₗ[𝕜] W) :
    R = W.rieszRestrict B ↔ ∀ (v : F) (w : W), ⟪(R v : E), (w : E)⟫_𝕜 = B v w := by
  refine ⟨fun h v w ↦ h.symm ▸ W.inner_rieszRestrict_left B v w,
    fun h ↦ LinearMap.ext fun v ↦ ext_inner_right 𝕜 fun w ↦ ?_⟩
  simp only [Submodule.coe_inner, h, inner_rieszRestrict_left]

/-- The same representative works for all ambient tests if and only if the pairing with this
source vector vanishes on the orthogonal complement of `W`. -/
theorem forall_inner_rieszRestrict_left_eq_iff (B : F →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (v : F) :
    (∀ y : E, ⟪(W.rieszRestrict B v : E), y⟫_𝕜 = B v y) ↔ ∀ y ∈ Wᗮ, B v y = 0 := by
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  constructor
  · intro h y hy
    rw [← h]
    exact (W.mem_orthogonal y).mp hy _ (W.rieszRestrict B v).property
  · intro h y
    have hproj := h (y - W.starProjection y) (W.sub_starProjection_mem_orthogonal y)
    rw [map_sub, sub_eq_zero] at hproj
    rw [hproj, ← W.inner_orthogonalProjectionOnto_eq_of_mem_left (W.rieszRestrict B v) y,
      Submodule.coe_inner, inner_rieszRestrict_left, starProjection_apply]

/-- The Riesz restriction is surjective if and only if each vector of `W` pairing to zero with
every source vector is zero. No finite-dimensionality or norm on the source is needed. -/
theorem rieszRestrict_surjective_iff (B : F →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) :
    Function.Surjective (W.rieszRestrict B) ↔ ∀ w : W, (∀ v, B v w = 0) → w = 0 := by
  let R := W.rieszRestrict B
  let : CompleteSpace (LinearMap.range R) := FiniteDimensional.completeSpace 𝕜 _
  rw [← LinearMap.range_eq_top, ← (LinearMap.range R).orthogonal_eq_bot_iff]
  constructor
  · intro h w hw
    have hw' : w ∈ (LinearMap.range R)ᗮ := (Submodule.mem_orthogonal _ _).mpr <| by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.coe_inner, W.inner_rieszRestrict_left, hw]
    rwa [h, Submodule.mem_bot] at hw'
  · intro h
    apply eq_bot_iff.mpr
    intro w hw
    apply (Submodule.mem_bot 𝕜).mpr (h w fun v ↦ ?_)
    rw [← W.inner_rieszRestrict_left B v w, ← Submodule.coe_inner]
    exact (Submodule.mem_orthogonal _ _).mp hw (R v) (LinearMap.mem_range_self R v)

end Submodule
