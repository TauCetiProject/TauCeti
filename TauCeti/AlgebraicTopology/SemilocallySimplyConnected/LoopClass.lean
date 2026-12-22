/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.On
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The homology class of a continuous family of loops is locally constant

Let `γ y` be a loop at `a y` in a locally path-connected space `X`, depending continuously on a
parameter `y`. If `X` is semilocally simply connected along `γ y₀`, then a loop `γ y` near `γ y₀`
lies in a common tube with it, so the two loops are conjugate by a short path between their base
points (`TauCeti.eventually_exists_path_trans_homotopic_trans_of_semilocallySimplyConnectedOn`).
Conjugate loops have the same class in the first singular homology `H₁(X; R)`, so the class of
`γ y` is that of `γ y₀` for all `y` near `y₀`
(`TauCeti.eventually_loopClass_eq_of_semilocallySimplyConnectedOn`). In a semilocally simply
connected, locally path-connected space, such as a manifold, the class of a continuous family of
loops is therefore locally constant in the parameter (`TauCeti.isLocallyConstant_loopClass`).

The base points may move, so this is a statement about free homotopy. For example, the classes in
`H₁` of the closed orbits of a family of flows are constant along a continuous family of periodic
points, even when the fixed set carrying the family is not locally connected.

## Main results

* `TauCeti.eventually_loopClass_eq_of_semilocallySimplyConnectedOn`: near a loop along which the
  space is semilocally simply connected, the class of a continuous family of loops is constant.
* `TauCeti.isLocallyConstant_loopClass`: in a semilocally simply connected, locally path-connected
  space, the class of a continuous family of loops is locally constant.

## References

* A. Hatcher, *Algebraic Topology*, Section 1.1 and Theorem 2A.1.
-/

public section

open Set Filter Topology TauCeti.HurewiczOne

namespace TauCeti

universe u

variable (R : Type u) [Ring R] {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {Y : Type*} [TopologicalSpace Y] {a : Y → X}

/-- In a locally path-connected space, let `γ y` be a loop at `a y` depending continuously on a
parameter `y`, and suppose the space is semilocally simply connected along `γ y₀`. Then for `y`
near `y₀` the loop `γ y` has the same class as `γ y₀` in the first singular homology. -/
theorem eventually_loopClass_eq_of_semilocallySimplyConnectedOn (γ : ∀ y, Path (a y) (a y))
    (hγ : Continuous ↿γ) {y₀ : Y} (hslsc : SemilocallySimplyConnectedOn (range (γ y₀))) :
    ∀ᶠ y in 𝓝 y₀, loopClass R (X := TopCat.of X) (γ y) = loopClass R (X := TopCat.of X) (γ y₀) := by
  filter_upwards [eventually_exists_path_trans_homotopic_trans_of_semilocallySimplyConnectedOn γ
    hγ hslsc] with y ⟨ρ, hρ⟩
  -- The loops `γ y₀ · ρ` and `ρ · γ y` are homotopic, so their chains differ by a boundary.
  have h := pathChain_sub_mem_boundaries₁_of_homotopy R (X := TopCat.of X) hρ.some
  have h₀ := pathChain_add_sub_trans_mem_boundaries₁ R (X := TopCat.of X) (γ y₀) ρ
  have h₁ := pathChain_add_sub_trans_mem_boundaries₁ R (X := TopCat.of X) ρ (γ y)
  refine (loopClass_eq_iff _ _).2 ?_
  convert sub_mem (add_mem (neg_mem h) h₁) h₀ using 1
  abel

/-- **The class of a continuous family of loops is locally constant.** In a semilocally simply
connected, locally path-connected space, let `γ y` be a loop at `a y` depending continuously on a
parameter `y`. Then its class in the first singular homology is locally constant in `y`. -/
theorem isLocallyConstant_loopClass [SemilocallySimplyConnectedSpace X]
    (γ : ∀ y, Path (a y) (a y)) (hγ : Continuous ↿γ) :
    IsLocallyConstant fun y ↦ loopClass R (X := TopCat.of X) (γ y) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun _ ↦
    eventually_loopClass_eq_of_semilocallySimplyConnectedOn R γ hγ
      (.of_semilocallySimplyConnectedSpace _)

end TauCeti
