/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.LocallyConvex.WeakDual
public import TauCeti.Topology.Algebra.Module.IsWeak
import TauCeti.Topology.Algebra.Module.IsCompatibleDual

/-!
# Weakly continuous linear maps

A linear map `u : E → G` between spaces in duality with `F` and `H` through pairings
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` and `C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜` is continuous for the weak topologies
`σ(E, F)` and `σ(G, H)` exactly when it has an algebraic transpose: each functional
`x ↦ C (u x) h` is of the form `x ↦ B x y` (`LinearMap.continuous_weakTopology_iff`).

The analogue for topological modules with their continuous duals, in terms of `WeakSpace`, is
`LinearMap.continuous_weakSpace_iff` in `TauCeti.Topology.Algebra.Module.WeakSpace.Basic`.

## Main statements

* `LinearMap.continuous_weakTopology_iff`: weak continuity is the existence of an algebraic
  transpose.

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999, Ch. IV, §2.
* N. Bourbaki, *Topological Vector Spaces*, Ch. IV, §1.
-/

public section

open Topology

namespace LinearMap

/-- A linear map `u : E → G` is continuous for the weak topologies `σ(E, F)` and `σ(G, H)` of two
pairings if and only if it has an algebraic transpose: for every `h : H`, the functional
`x ↦ C (u x) h` on `E` is of the form `x ↦ B x y` for some `y : F`. -/
theorem continuous_weakTopology_iff {𝕜 E F G H : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T0Space 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup H] [Module 𝕜 H]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜} (u : E →ₗ[𝕜] G) :
    Continuous[weakTopology B, weakTopology C] u ↔ ∀ h, C.flip h ∘ₗ u ∈ B.flip.range := by
  let _ : TopologicalSpace E := weakTopology B
  let _ : TopologicalSpace G := weakTopology C
  have := isWeak_weakTopology B
  have := isWeak_weakTopology C
  rw [IsWeak.continuous_iff C]
  refine forall_congr' fun h ↦ ?_
  simpa [Function.comp_def] using (isCompatibleDual_iff_forall_continuous_iff
    (t := weakTopology B)).1 (IsWeak.isCompatibleDual B) (C.flip h ∘ₗ u)

end LinearMap
