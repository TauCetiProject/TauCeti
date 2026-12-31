/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic

/-!
# The infinite adelic points as a product over the infinite places

For an affine monoid or group `G = Spec H` over a field `K`, the points of `G` over the infinite
adele ring `K_∞ = ∏_{w | ∞} K_w` are the families of points over the completions `K_w`. This file
records the isomorphism `G(K_∞) ≃ₜ* ∏_w G(K_w)` of topological monoids, whose components are the
projections `TauCeti.AdelicPoints.infiniteLocalProjection`. It lets structures on the groups
`G(K_w)`, such as Lie group structures, be assembled on `G(K_∞)`.

## Main definitions

* `TauCeti.AdelicPoints.infinitePointsContinuousMulEquiv`: `G(K_∞) ≃ₜ* ∏_w G(K_w)`.
-/

public section

open NumberField

namespace TauCeti.AdelicPoints

open TauCeti.PointTopology

variable (K H : Type*) [Field K] [Semiring H] [Bialgebra K H]

/-- The points over the infinite adeles are the families of points over the completions at the
infinite places, as topological monoids. -/
noncomputable def infinitePointsContinuousMulEquiv :
    InfinitePoints K H ≃ₜ* ∀ w, InfiniteLocalPoints K H w :=
  -- `InfiniteAdeleRing K` is by definition the product of the completions, with the algebra
  -- structure and topology of the product, so the isomorphism for products applies after unfolding
  -- this type synonym
  piContinuousMulEquiv K H fun w : InfinitePlace K ↦ w.Completion

variable {K H}

/-- The component at `w` of the isomorphism `G(K_∞) ≃ ∏_w G(K_w)` is the projection to `G(K_w)`. -/
@[simp]
theorem infinitePointsContinuousMulEquiv_apply (x : InfinitePoints K H) (w : InfinitePlace K) :
    infinitePointsContinuousMulEquiv K H x w = infiniteLocalProjection K H w x := by
  rw [infinitePointsContinuousMulEquiv, infiniteLocalProjection_def]
  -- the lemma is about points with values in the literal product, and `InfiniteAdeleRing K` is a
  -- type synonym of it, so `exact` is needed to unfold the synonym
  exact piContinuousMulEquiv_apply_eq_mapValue_evalAlgHom _ x w

/-- The infinite point assembled from local points `x w` has component `x w` at `w`. -/
@[simp]
theorem infiniteLocalProjection_infinitePointsContinuousMulEquiv_symm
    (x : ∀ w, InfiniteLocalPoints K H w) (w : InfinitePlace K) :
    infiniteLocalProjection K H w ((infinitePointsContinuousMulEquiv K H).symm x) = x w := by
  rw [← infinitePointsContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The projection `G(K_∞) → G(K_w)` is surjective. -/
theorem infiniteLocalProjection_surjective (w : InfinitePlace K) :
    Function.Surjective (infiniteLocalProjection K H w) := by
  simpa [Function.comp_def] using
    (Function.surjective_eval w).comp (infinitePointsContinuousMulEquiv K H).surjective

/-- The infinite point assembled from local points `x w` has value `x w h` at `h ∈ H` and `w`. -/
@[simp]
theorem infinitePointsContinuousMulEquiv_symm_apply_apply (x : ∀ w, InfiniteLocalPoints K H w)
    (h : H) (w : InfinitePlace K) :
    (infinitePointsContinuousMulEquiv K H).symm x h w = x w h := by
  rw [← infiniteLocalProjection_apply_apply,
    infiniteLocalProjection_infinitePointsContinuousMulEquiv_symm]

end TauCeti.AdelicPoints
