/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Homotopy.Lift
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.Homotopy

/-!
# Pairings with values in homotopy pullbacks, and maps over the base

Let `p : E → B` be a map with fibre `F'_b` of its Moore-path replacement `E' → B`. For a map
`θ : D → B`, chains `c x` of the pulled-back based path fibration `θ^* P_b B` which solve the
cocycle equation of a twisting cocycle `m` over the chains on the Moore loops at `b` give a
comparison from the twisted complex of `m` with coefficients in `C_*(F'_b)` to the chains on the
homotopy pullback `D ×_B E'`: the pairing `TauCeti.coefficientPairingCochainMap` along appending
paths (`TauCeti.MooreReplacementPullback.appendFromMap`).

This file proves that these comparisons are natural in maps `θ₀ → θ₁` over `B` up to Moore paths. If
a continuation cocycle covers up to homotopy the push-forward of the chains `c` for `θ₀` to the
chains `c'` for `θ₁`, it induces in homology the map of homotopy pullbacks
(`TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift.homologyMap_continuationHom_appendFromMap`).

## Main results

* `TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift.homologyMap_continuationHom_appendFromMap`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 7.
-/

public section

open CategoryTheory HomologicalComplex

namespace TauCeti.RowFiniteContinuationCocycle

universe u

variable {B E D D' : Type u} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]
  [TopologicalSpace D'] {b : B} {θ₀ : C(D, B)} {θ₁ : C(D', B)} {K : Type*} {R : Type u} [CommRing R]
  {P Q : Type u} {ind : P → ℤ} {ind' : Q → ℤ}
  {m : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra (MooreLoopSpace B b) R)
    (cubicalChainGrading (MooreLoopSpace B b) R)
    (cubicalChainDifferential (MooreLoopSpace B b) R) P ind}
  {m' : RowFiniteTwistingCocycle (R := R)
    (A := normalizedCubicalChainAlgebra (MooreLoopSpace B b) R)
    (cubicalChainGrading (MooreLoopSpace B b) R)
    (cubicalChainDifferential (MooreLoopSpace B b) R) Q ind'}

/-- **Homotopy lifts induce maps of homotopy pullbacks.** Let `c` and `c'` be families of chains on
the pulled-back based path fibrations of `θ₀` and `θ₁`, solving the cocycle equations of `m` and
`m'`, let `f` be a map over `B` from `θ₀` to `θ₁`, and `ν` a continuation cocycle from `m` to `m'`
which is a homotopy lift of the push-forward of `c` along `f`. For a map `p : E → B`, the
continuation map of `ν` with coefficients in the chains on the fibre of `p`, followed by the pairing
with `c'`, induces the same map in homology as the pairing with `c`, followed by the map of homotopy
pullbacks of `f`. -/
theorem IsHomotopyLift.homologyMap_continuationHom_appendFromMap
    {ν : RowFiniteContinuationCocycle m m'} {f : MooreOverMap θ₀ θ₁}
    {c : P → cubicalChainModule (MoorePathPullback θ₀ b) K R}
    {c' : Q → cubicalChainModule (MoorePathPullback θ₁ b) K R}
    (h : ν.IsHomotopyLift (cubicalChainModuleGrading (MoorePathPullback θ₁ b) K R)
      (cubicalChainModuleDifferential (MoorePathPullback θ₁ b) K R)
      (cubicalChainModuleLinearMap R (f.pathMap b) ∘ c) c')
    (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading (MoorePathPullback θ₀ b) K R (-ind x))
    (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace B b) R) c
      (m.m x) = cubicalChainModuleDifferential (MoorePathPullback θ₀ b) K R (c x))
    (hdeg' : ∀ x, c' x ∈ cubicalChainModuleGrading (MoorePathPullback θ₁ b) K R (-ind' x))
    (hc' : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace B b) R) c'
      (m'.m x) = cubicalChainModuleDifferential (MoorePathPullback θ₁ b) K R (c' x))
    (p : C(E, B)) (i : ℤ) :
    homologyMap (ν.continuationHom (cubicalChainModule_isDGRightModule
          (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R) ≫
        coefficientPairingCochainMap m' hdeg' hc'
          (MooreReplacementPullback.appendFromMap_op_smul (p := p))) i =
      homologyMap (coefficientPairingCochainMap m hdeg hc
          (MooreReplacementPullback.appendFromMap_op_smul (p := p)) ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (f.pullbackMap p)))
          ComplexShape.embeddingDownNat) i := by
  obtain ⟨k, hk_mem, hk⟩ := isHomotopyLift_iff.1 h
  -- The pushed-forward chains solve the cocycle equation of `m`.
  have hd (x) : Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace B b) R)
      (cubicalChainModuleLinearMap (G' := K) R (f.pathMap b) ∘ c) (m.m x) =
      cubicalChainModuleDifferential (MoorePathPullback θ₁ b) K R
        ((cubicalChainModuleLinearMap (G' := K) R (f.pathMap b) ∘ c) x) := by
    rw [Function.comp_apply, cubicalChainModuleDifferential_linearMap, ← hc x,
      cubicalChainModuleLinearMap_linearCombination _ f.pathMap_smul]
  rw [homologyMap_continuationHom_comp_coefficientPairingCochainMap_eq ν
    (fun x ↦ cubicalChainModuleLinearMap_mem _ (hdeg x)) hd hdeg' hc' hk_mem hk
    MooreReplacementPullback.appendFromMap_op_smul i,
    -- Pairing with the pushed-forward chains is pairing with `c`, followed by the map of `f`.
    coefficientPairingCochainMap_cubicalChainModuleLinearMap_comp m hdeg hc (f.pathMap b) hd
      MooreReplacementPullback.appendFromMap_op_smul
      (fun a x y ↦ congrArg (f.pullbackMap p)
        (MooreReplacementPullback.appendFromMap_op_smul a x y))
      (f.pullbackMap_comp_appendFromMap p b).symm,
    coefficientPairingCochainMap_comp_extendMap]

end TauCeti.RowFiniteContinuationCocycle
