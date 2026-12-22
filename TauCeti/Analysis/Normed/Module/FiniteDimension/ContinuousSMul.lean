/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuity of linear actions on finite-dimensional normed spaces

Let `G` act on a finite-dimensional normed space `M` over a complete nontrivially normed field
`𝕜`, by additive maps commuting with the scalars. Each `g` then acts by a continuous linear
operator `T g`, and on a finite-dimensional space a family of operators is continuous in the
operator norm as soon as each of its applications is (Mathlib's `continuous_clm_apply`). So if every
orbit map `g ↦ g • v` is continuous, `g ↦ T g` is continuous, and the action `(g, v) ↦ T g v` is
jointly continuous.

## Main results

* `TauCeti.continuousSMul_of_continuous_smul_apply`: a linear action on a finite-dimensional
  normed space with continuous orbit maps is jointly continuous.
-/

public section

namespace TauCeti

/-- **A linear action on a finite-dimensional normed space with continuous orbit maps is jointly
continuous**: if `g ↦ g • v` is continuous for every `v`, then so is `(g, v) ↦ g • v`. -/
theorem continuousSMul_of_continuous_smul_apply (𝕜 : Type*) {G M : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace G] [NormedAddCommGroup M]
    [NormedSpace 𝕜 M] [FiniteDimensional 𝕜 M] [DistribSMul G M] [SMulCommClass G 𝕜 M]
    (h : ∀ v : M, Continuous fun g : G ↦ g • v) : ContinuousSMul G M := by
  -- The action is `(g, v) ↦ T g v` for the operators `T g`, continuous in `g`.
  let T : G → M →L[𝕜] M := fun g ↦
    LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap 𝕜 M g)
  have hT : Continuous T := continuous_clm_apply.mpr fun v ↦ by
    simpa only [T, LinearMap.coe_toContinuousLinearMap', DistribSMul.toLinearMap_apply] using h v
  refine ⟨((hT.comp continuous_fst).clm_apply continuous_snd).congr fun _ ↦ ?_⟩
  simp only [T, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    DistribSMul.toLinearMap_apply]

end TauCeti
