/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ConnectedSum.Prime
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.ConnectedSum.FundamentalGroup
import TauCeti.Geometry.Manifold.Topology

/-!
# Simple connectedness of connected sums

In dimension at least three, a connected sum of connected manifolds is simply
connected exactly when both summands are simply connected. The free product
description of its fundamental group gives this criterion, which also applies to
the finite connected-sum presentations used to reconstruct a closed manifold
from surgery components.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 15.3.
* The [FrenzyMath Poincaré formalization](https://github.com/frenzymath/PoincareConjecture)
  extracts simple connectedness of each surgery factor from a finite connected-sum
  presentation. The [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
  package a snapshot of the same development.
-/

public section

open Metric
open scoped Manifold ContDiff

namespace TauCeti

section Decomposition

variable {E H M A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace A] [T1Space A] [ChartedSpace H A] [ConnectedSpace A]
  [TopologicalSpace B] [T1Space B] [ChartedSpace H B] [ConnectedSpace B]
  {k : ℕ∞}

/-- In dimension at least three, a manifold presented as a connected sum of two connected
manifolds is simply connected exactly when both summands are simply connected. -/
theorem IsConnectedSumOf.simplyConnectedSpace_iff
    (hs : IsConnectedSumOf I k M A B) (h : 2 < Module.rank ℝ E) :
    SimplyConnectedSpace M ↔ SimplyConnectedSpace A ∧ SimplyConnectedSpace B := by
  obtain ⟨e₁, e₂, h₁, h₂, _, _, hφ⟩ := isConnectedSumOf_iff.mp hs
  let := ConnectedSum.chartedSpace (H := H) h₁ h₂
  have := I.locallyPathConnectedSpace_of_chartedSpace A
  have := I.locallyPathConnectedSpace_of_chartedSpace B
  obtain ⟨φ⟩ := hφ
  exact φ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.symm.trans
    (ConnectedSum.simplyConnectedSpace_iff h h₁ h₂)

end Decomposition

section Iterated

universe u

open scoped EuclideanSpace

variable {n : ℕ} {j : ℕ} {P : Fin j → Type u}
  [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
  [∀ i, ConnectedSpace (P i)]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A finite connected-sum presentation in dimension at least three is simply
connected exactly when all its connected factors are simply connected. -/
theorem IsIteratedConnectedSum.simplyConnectedSpace_iff (hs : IsIteratedConnectedSum n P M)
    (hn : 3 ≤ n) :
    SimplyConnectedSpace M ↔ ∀ i, SimplyConnectedSpace (P i) := by
  induction j generalizing M with
  | zero =>
    obtain ⟨φ⟩ := (isIteratedConnectedSum_zero_iff P).mp hs
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦
      φ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace (by omega)⟩
  | succ j ih =>
    obtain ⟨N, _, _, _, _, _, hsN, hsum⟩ := (isIteratedConnectedSum_succ_iff P).mp hs
    have : ConnectedSpace N := hsN.connectedSpace (by omega)
    have hRank : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Module.lt_rank_of_lt_finrank (n := 2) (by rw [finrank_euclideanSpace_fin]; omega)
    rw [hsum.simplyConnectedSpace_iff hRank, ih hsN]
    exact (Fin.forall_fin_succ (P := fun i ↦ SimplyConnectedSpace (P i))).symm

end Iterated

end TauCeti
