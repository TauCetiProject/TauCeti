/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.HomotopyGroup.HSpace
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.AbelianSpace
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The James map and integral homology

Let `(X, x₀)` be a pointed path-connected space. Its James reduced product `J X`
(`TauCeti.JamesReducedProduct`) is an abelian space: the fundamental group acts trivially on all
positive-dimensional homotopy groups. The multiplication of `J X` need not be jointly continuous,
but it is continuous on families of cubes, which is enough
(`TauCeti.IsAbelianSpace.of_forall_continuous_map₂`).

The Moore loop space of the reduced suspension `ΣX` is a topological monoid, so it is an abelian
space as soon as it is path-connected. By Whitehead's theorem for abelian spaces the James map
`J X → Ωᴹ(ΣX)` is therefore a weak homotopy equivalence exactly when it induces isomorphisms on
integral singular homology
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_iff`). This reduces James's
theorem, that `J X → ΩΣX` is a weak homotopy equivalence for a connected CW complex `X`, to a
statement about homology.

## Main results

* `TauCeti.JamesReducedProduct.instIsAbelianSpace`: the James reduced product of a path-connected
  space is an abelian space.
* `TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_iff`: the James map is a weak
  homotopy equivalence exactly when it is an integral homology isomorphism.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.J.
-/

public section

open CategoryTheory AlgebraicTopology
open scoped NNReal

universe u

namespace TauCeti.JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X} [PathConnectedSpace X]

/-- **The James reduced product of a path-connected space is an abelian space.** -/
instance instIsAbelianSpace : IsAbelianSpace (JamesReducedProduct X x₀) :=
  .of_forall_continuous_map₂ mul_one one_mul fun _ f g ↦
    JamesReducedProduct.continuous_mul f.continuous g.continuous

/-- **The James map is a weak homotopy equivalence exactly when it is an integral homology
isomorphism**, for a path-connected space `X`. The integers are read through a ring `k ≃+* ℤ` in the
universe of `X`. -/
theorem isWeakHomotopyEquivalence_jamesMap_iff {k : Type u} [Ring k] (e : k ≃+* ℤ)
    (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀) :
    (jamesMap u hu).toContinuousMap.IsWeakHomotopyEquivalence ↔
      ∀ m, IsIso (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (ModuleCat.of k k)).map
        (TopCat.ofHom (jamesMap u hu).toContinuousMap)) := by
  refine ⟨fun h m ↦ h.isIso_singularHomologyMap _ m, fun h ↦ ?_⟩
  -- The isomorphism on zeroth homology makes the Moore loop space path-connected.
  have := h 0
  have := e.toEquiv.nontrivial
  have : PathConnectedSpace (MooreLoopSpace (ReducedSuspension X x₀) ReducedSuspension.basepoint) :=
    (pathConnectedSpace_iff_of_isIso_singularHomologyMap_zero k
      (TopCat.ofHom (jamesMap u hu).toContinuousMap)).1
        (inferInstanceAs (PathConnectedSpace (JamesReducedProduct X x₀)))
  exact (ContinuousMap.isWeakHomotopyEquivalence_iff_isIso_singularHomologyMap e).2 h

end TauCeti.JamesReducedProduct
