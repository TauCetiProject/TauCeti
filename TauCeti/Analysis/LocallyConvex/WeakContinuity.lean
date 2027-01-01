/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Topology.Algebra.Module.IsWeak
import TauCeti.Topology.Algebra.Module.IsCompatibleDual

/-!
# Weakly continuous linear maps

A linear map `u : E → G` between spaces in duality with `F` and `H` through pairings
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` and `C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜` is continuous for the weak topologies
`σ(E, F)` and `σ(G, H)` exactly when it has an algebraic transpose: each functional
`x ↦ C (u x) h` is of the form `x ↦ B x y` (`LinearMap.continuous_weakTopology_iff`).

For topological modules `E` and `F` with their continuous duals, a linear map `u : E →ₗ[𝕜] F` is
continuous from `WeakSpace 𝕜 E` to `WeakSpace 𝕜 F` exactly when `f ∘ u` is continuous for every
continuous linear functional `f` on `F` (`LinearMap.continuous_weakSpace_iff`). A continuous linear
map is weakly continuous by Mathlib's `WeakSpace.map`.

## Main statements

* `LinearMap.continuous_weakTopology_iff`: weak continuity is the existence of an algebraic
  transpose.
* `LinearMap.continuous_weakSpace_iff`: weak continuity between topological modules.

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

/-- A linear map `u : E → F` between topological modules is continuous from `WeakSpace 𝕜 E` to
`WeakSpace 𝕜 F` if and only if `f ∘ u` is continuous for every continuous linear functional `f` on
`F`. -/
theorem continuous_weakSpace_iff {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] (u : E →ₗ[𝕜] F) :
    Continuous (fun x : WeakSpace 𝕜 E ↦ toWeakSpace 𝕜 F (u ((toWeakSpace 𝕜 E).symm x))) ↔
      ∀ f : StrongDual 𝕜 F, Continuous (f ∘ u) := by
  refine ⟨fun hu f ↦ ?_, fun hu ↦ WeakSpace.continuous_of_continuous_eval fun f ↦ ?_⟩
  · have := IsWeak.continuous_eval (WeakSpace.pairing 𝕜 F) f
    simpa [Function.comp_def] using (this.comp hu).comp WeakSpace.continuous_toWeakSpace
  · simpa [← WeakSpace.pairing_apply_apply] using
      IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) ⟨f ∘ₗ u, hu f⟩

end LinearMap
