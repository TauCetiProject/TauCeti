/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Convex.Cone.Basic
import TauCeti.Topology.Algebra.Module.Conic

/-!
# Closed salient cones

A closed salient cone in a real topological vector space of dimension at least two misses some line
through the origin except at the origin: there is a vector `v` such that neither `v` nor `-v` lies
in the cone. The theorem `PointedCone.rank_le_one_of_forall_mem_or_neg_mem` states the
contrapositive. Closedness is needed: the lexicographic order on `ℝ²` has a salient cone of
nonnegative elements which contains `v` or `-v` for every `v`.

In finite dimension, a closed salient cone lies strictly on one side of a hyperplane: some
continuous linear functional is positive at all its nonzero vectors
(`ConvexCone.Salient.exists_strongDual_forall_pos`). Here too closedness is needed, by the same
example. The vectors of norm one in the cone form a compact set, whose convex hull is compact and
misses the origin because the cone without its origin is convex; the functional separates the
two.

The origin is not an interior point of a salient cone, closed or not, unless the space is trivial
(`ConvexCone.Salient.zero_notMem_interior`).
-/

public section

open Set
open scoped Pointwise

/-- In a nontrivial space, the origin is not an interior point of a salient cone. -/
theorem ConvexCone.Salient.zero_notMem_interior {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] [Nontrivial E] {K : ConvexCone 𝕜 E}
    (hs : K.Salient) : (0 : E) ∉ interior (K : Set E) := by
  rw [K.isConic.zero_mem_interior_iff]
  intro hK
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hmem (x : E) : x ∈ K := SetLike.mem_coe.1 (hK ▸ mem_univ x)
  exact hs v (hmem v) hv (hmem (-v))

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

/-- The normed case of `ConvexCone.Salient.exists_strongDual_forall_pos`. -/
private theorem ConvexCone.Salient.exists_strongDual_forall_pos_of_normed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexCone ℝ E}
    (hs : K.Salient) (hcl : IsClosed (K : Set E)) :
    ∃ f : StrongDual ℝ E, ∀ x ∈ K, x ≠ 0 → 0 < f x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- the convex hull of the unit vectors of `K` is compact and misses the origin
  have hcomp : IsCompact (convexHull ℝ (Metric.sphere (0 : E) 1 ∩ K)) :=
    ((isCompact_sphere 0 1).inter_right hcl).convexHull
  have hsub : convexHull ℝ (Metric.sphere (0 : E) 1 ∩ K) ⊆ (K : Set E) \ {0} :=
    convexHull_min (fun x hx ↦ ⟨hx.2, Metric.ne_of_mem_sphere hx.1 one_ne_zero⟩)
      hs.convex_sdiff_singleton_zero
  obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    hcomp.isClosed fun h ↦ (hsub h).2 rfl
  rw [map_zero] at hf0
  refine ⟨f, fun x hx hx0 ↦ ?_⟩
  have hpos : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx0)
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 ∩ K :=
    ⟨by simp [norm_smul, hx0], K.smul_mem hpos hx⟩
  have := hf0.trans (hfu _ (subset_convexHull ℝ _ hmem))
  rw [map_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right this hpos.le

/-- **A closed salient cone in finite dimension lies strictly on one side of a hyperplane:** some
continuous linear functional is positive at every nonzero vector of the cone. -/
theorem ConvexCone.Salient.exists_strongDual_forall_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] {K : ConvexCone ℝ E} (hs : K.Salient) (hcl : IsClosed (K : Set E)) :
    ∃ f : StrongDual ℝ E, ∀ x ∈ K, x ≠ 0 → 0 < f x := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  have hsal := hs.map (g := e.toLinearEquiv.toLinearMap) e.injective
  obtain ⟨f, hf⟩ := hsal.exists_strongDual_forall_pos_of_normed <| by
    rw [ConvexCone.coe_map]
    exact e.toHomeomorph.isClosedMap _ hcl
  exact ⟨f.comp (e : E →L[ℝ] _), fun x hx hx0 ↦ hf _ ⟨x, hx, rfl⟩ (by simpa using hx0)⟩
