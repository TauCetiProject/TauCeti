/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Analysis.Normed.Operator.Completeness
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Continuity in operator norm, tested on a dense set of vectors

Let `L` be a linear map from a complete metrizable topological vector space `A`, for instance a
Fréchet space, to the bounded operators `X → Y` from a normed space to a Banach space. If
`a ↦ L a x` is continuous for every `x` in a set with dense range, then `L` is continuous for the
operator norm (`LinearMap.continuous_clm_of_denseRange`). No bound on the norms `‖L a‖` is assumed.

A bounded operator is determined by its values on a dense set, so the evaluations at the vectors of
that set form an injective continuous map on the bounded operators, and the closed graph theorem
applies.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.15 (the closed graph theorem).
-/

public section

open scoped Topology

/-- **Operator-norm continuity from continuity on a dense set of vectors.** Let `L` be a linear map
from a complete metrizable topological vector space `A` to the bounded operators from a normed space
`X` to a Banach space `Y`, and let `x : ι → X` have dense range. If `a ↦ L a (x i)` is continuous
for every `i`, then `L` is continuous for the operator norm. -/
theorem LinearMap.continuous_clm_of_denseRange {𝕜 A X Y ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
    [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (L : A →ₗ[𝕜] X →L[𝕜] Y) {x : ι → X} (hx : DenseRange x)
    (hL : ∀ i, Continuous fun a ↦ L a (x i)) : Continuous L :=
  L.continuous_of_injective_comp_eq (g := fun T i ↦ T (x i)) (continuous_pi hL)
    (continuous_pi fun i ↦ by fun_prop)
    (fun S T h ↦ ContinuousLinearMap.coeFn_injective
      (hx.equalizer S.continuous T.continuous h)) fun _ ↦ rfl
