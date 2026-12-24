/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pointwise convergence of linear maps out of a finite-dimensional space

Continuous linear maps out of a finite-dimensional normed space over a complete field converge in
operator norm, along any filter, exactly when they converge at every vector. This is the version
for filters of Mathlib's `continuousAt_clm_apply`.
-/

public section

open Filter
open scoped Topology

namespace ContinuousLinearMap

/-- Continuous linear maps out of a finite-dimensional space converge in operator norm if and only
if they converge at every vector. -/
theorem tendsto_iff_forall_apply {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {l : Filter ι} {f : ι → E →L[𝕜] F} {f₀ : E →L[𝕜] F} :
    Tendsto f l (𝓝 f₀) ↔ ∀ v, Tendsto (fun i ↦ f i v) l (𝓝 (f₀ v)) := by
  refine ⟨fun h v ↦ ((apply 𝕜 F v).continuous.tendsto f₀).comp h, fun h ↦ ?_⟩
  -- A linear map is the continuous function `∑ j, coord j ⊗ f (b j)` of its values on a basis.
  let b := Module.finBasis 𝕜 E
  have hsum (g : E →L[𝕜] F) :
      g = ∑ j, (LinearMap.toContinuousLinearMap (b.coord j)).smulRight (g (b j)) := by
    refine coe_injective (b.ext fun k ↦ ?_)
    simp [Finsupp.single_apply, ite_smul]
  rw [hsum f₀, funext fun i ↦ hsum (f i)]
  let L j : F →L[𝕜] E →L[𝕜] F :=
    StrongDual.smulRightL 𝕜 E F (LinearMap.toContinuousLinearMap (b.coord j))
  exact tendsto_finsetSum _ fun j _ ↦ ((L j).continuous.tendsto _).comp (h (b j))

end ContinuousLinearMap
