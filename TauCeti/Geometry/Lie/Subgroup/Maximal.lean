/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import Mathlib.Order.Minimal

/-!
# Maximal members of families of closed connected subgroups

Suppose the ambient group embeds as a closed subgroup of the units of a
finite-dimensional real normed algebra. Strict inclusion of closed connected
subgroups then gives strict inclusion of their tangent spaces.
This gives maximal members without a condition on unions of chains.
-/

public section

open Topology

/-- Suppose `ρ` embeds `G` as a closed subgroup of the units of a finite-dimensional
real normed algebra. In any family `P` of closed connected subgroups, each member `H`
lies in a member that is maximal in `P` for subgroup inclusion. -/
theorem Topology.IsClosedEmbedding.exists_maximal_subgroup_of_isClosed_connected
    {G A : Type*} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {ρ : G →* Aˣ} (hρ : IsClosedEmbedding ρ) (P : Subgroup G → Prop)
    {H : Subgroup G} (hH : P H) (hP : ∀ K, P K → IsClosed (K : Set G) ∧ ConnectedSpace K) :
    ∃ J, H ≤ J ∧ Maximal P J := by
  obtain ⟨J, ⟨hHJ, hJ⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun K : Subgroup G ↦ H ≤ K ∧ P K) (Subgroup.linearTangent ρ) ⟨H, le_rfl, hH⟩
  refine ⟨J, hHJ, hJ, ?_⟩
  intro K hK hJK
  have he := hmax (j := K) ⟨hHJ.trans hJK, hK⟩ (Subgroup.linearTangent_mono ρ hJK)
  have hc := hP K hK
  have := hc.2
  exact hρ.le_of_linearTangent_le hc.1 he
