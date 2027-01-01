/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Properties of the differential that depend only on the germ

If `f` and `g` agree near `x`, their differentials at `x` agree up to the identification of the
tangent spaces at the equal points `f x` and `g x` (Mathlib's `Filter.EventuallyEq.mfderiv_eq`).
This file records two properties of the differential in a form without that identification:
injectivity, and transversality to a given family of subspaces of the tangent spaces of the target,
for instance the tangent spaces of the orbits of a group action.

## Main results

* `Filter.EventuallyEq.injective_mfderiv_iff`: injectivity of `df_x` depends only on the germ of `f`
  at `x`.
* `Filter.EventuallyEq.isCompl_range_mfderiv_iff`: so does the property that the image of `df_x` is
  a complement of a given subspace of the tangent space at `f x`.
-/

public section

open scoped Manifold Topology

namespace Filter.EventuallyEq

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {x : M}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f g : M → N}

/-- Injectivity of the differential at `x` depends only on the germ of the map at `x`. -/
theorem injective_mfderiv_iff (h : f =ᶠ[𝓝 x] g) :
    Function.Injective (mfderiv I J f x) ↔ Function.Injective (mfderiv I J g x) := by
  rw [h.mfderiv_eq, ContinuousLinearMap.coe_comp]
  exact (tangentSpaceCast J (g x) (f x)).injective.of_comp_iff _

/-- Let `T y` be a subspace of the tangent space at each `y`. Whether the image of the differential
of `f` at `x` is a complement of `T (f x)` depends only on the germ of `f` at `x`. -/
theorem isCompl_range_mfderiv_iff (h : f =ᶠ[𝓝 x] g)
    {T : ∀ y : N, Submodule 𝕜 (TangentSpace J y)} :
    IsCompl (T (f x)) (LinearMap.range (mfderiv I J f x).toLinearMap) ↔
      IsCompl (T (g x)) (LinearMap.range (mfderiv I J g x).toLinearMap) := by
  rw [h.mfderiv_eq, h.eq_of_nhds,
    show (tangentSpaceCast J (g x) (g x)).toContinuousLinearMap.comp (mfderiv I J g x) =
      mfderiv I J g x from ContinuousLinearMap.ext fun v ↦ TauCeti.tangentSpaceCast_self _]

end Filter.EventuallyEq
