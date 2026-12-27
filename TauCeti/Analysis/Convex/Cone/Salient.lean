/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closed salient cones

A closed salient cone in a real topological vector space of dimension at least two misses some line
through the origin except at the origin: there is a vector `v` such that neither `v` nor `-v` lies
in the cone. The theorem `PointedCone.rank_le_one_of_forall_mem_or_neg_mem` states the
contrapositive. Closedness is needed: the lexicographic order on `ℝ²` has a salient cone of
nonnegative elements which contains `v` or `-v` for every `v`.
-/

public section

open Set
open scoped Pointwise

/-- If a closed salient cone in a real topological vector space contains `v` or `-v` for every
vector `v`, then the space has dimension at most one. -/
theorem PointedCone.rank_le_one_of_forall_mem_or_neg_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : PointedCone ℝ E}
    (hC : IsClosed (C : Set E)) (hs : (C : ConvexCone ℝ E).Salient)
    (h : ∀ v, v ∈ C ∨ -v ∈ C) : Module.rank ℝ E ≤ 1 := by
  by_contra! hr
  -- the complement of the origin is connected and covered by the closed sets `C` and `-C`
  have hconn := (isConnected_compl_singleton_of_one_lt_rank hr (0 : E)).isPreconnected
  obtain ⟨v, hv⟩ := (isConnected_compl_singleton_of_one_lt_rank hr (0 : E)).nonempty
  have hv' : -v ∈ ({0}ᶜ : Set E) := by simpa using hv
  have hmem : (({0}ᶜ : Set E) ∩ C).Nonempty ∧ (({0}ᶜ : Set E) ∩ -C).Nonempty := by
    rcases h v with hvC | hvC
    · exact ⟨⟨v, hv, hvC⟩, ⟨-v, hv', by simpa using hvC⟩⟩
    · exact ⟨⟨-v, hv', hvC⟩, ⟨v, hv, by simpa using hvC⟩⟩
  obtain ⟨w, hw, hwC, hnw⟩ := isPreconnected_closed_iff.1 hconn C (-C) hC hC.neg
    (fun w _ ↦ h w) hmem.1 hmem.2
  exact hs w hwC hw hnw
