/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Basic
public import TauCeti.LinearAlgebra.Dimension.SubspaceRank
public import TauCeti.Topology.Algebra.Module.SolidComplemented
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Analysis.Convex.Cone.Salient
import TauCeti.Topology.Algebra.Module.Conic

/-!
# The cone of rank one of a closed salient convex cone

Let `K` be a closed salient convex cone. Two points `x` and `y` are comparable for the order that
`K` defines exactly when `x - y ∈ K ∪ -K`, and the double cone `K ∪ -K`, unlike `K`, is invariant
under multiplication by all real numbers. This file shows that `K ∪ -K` is a cone of rank `1`: it
contains lines but no plane. Classical monotone dynamics, where a flow preserves the order of `K`,
is in this way the rank `1` case of the theory of flows monotone with respect to a cone of rank
`k` of Sánchez and of Feng, Wang and Wu, and the file translates the hypotheses of that theory into
statements about `K`.

Salience and closedness are what make the rank one: a half-plane, and the nonnegative cone of
the lexicographic order on `ℝ²`, both have `K ∪ -K = ℝ²`, of rank two.

## Main results

* `ConvexCone.isInvariantBlock_union_neg`: for a closed convex cone `K`, the set `K ∪ -K`
  is invariant under all scalars.
* `ConvexCone.Salient.subspaceRank_union_neg`: for a closed salient cone `K` with a nonzero vector,
  `K ∪ -K` has rank `1`.
* `ConvexCone.Salient.interior_union_neg_sdiff`: away from the origin, the interior of `K ∪ -K` is
  the union of the interiors of `K` and `-K`. The origin has to be excluded: on the real line,
  `[0, ∞) ∪ (-∞, 0]` is everything.
* `ConvexCone.Salient.isSolidOfRank_union_neg_iff`: `K ∪ -K` is `1`-solid exactly when `K` has
  nonempty interior.
* `ConvexCone.Salient.isComplementedOfRank_union_neg`: in finite dimension, `K ∪ -K` is
  complemented of rank `1`, the complement being the kernel of a linear functional positive at the
  nonzero vectors of `K`.

A flow that preserves the order of `K` is monotone with respect to `K ∪ -K` by
`Flow.IsMonotoneWrt.union_neg`.

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, §2.
-/

public section

open Module Set Submodule TauCeti Topology
open scoped Pointwise

namespace ConvexCone

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  {K : ConvexCone 𝕜 E}

/-- For a closed convex cone `K`, the set `K ∪ -K` is invariant under all scalars. -/
theorem isInvariantBlock_union_neg (hcl : IsClosed (K : Set E)) :
    MulAction.IsInvariantBlock 𝕜 ((K : Set E) ∪ -(K : Set E)) :=
  K.isConic.isInvariantBlock_union_neg (K.isConic.zero_mem hcl)

/-- Negation is a homeomorphism, so it commutes with taking the interior. -/
private theorem interior_neg_eq [IsTopologicalAddGroup E] (s : Set E) :
    interior (-s) = -interior s :=
  ((Homeomorph.neg E).preimage_interior s).symm

namespace Salient

/-- In a nontrivial space, the origin is not an interior point of a salient cone. -/
theorem zero_notMem_interior [Nontrivial E] (hs : K.Salient) : (0 : E) ∉ interior (K : Set E) := by
  rw [K.isConic.zero_mem_interior_iff]
  intro hK
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hmem (x : E) : x ∈ K := SetLike.mem_coe.1 (hK ▸ mem_univ x)
  exact hs v (hmem v) hv (hmem (-v))

variable [IsTopologicalAddGroup E]

omit [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [ContinuousSMul 𝕜 E] in
/-- A nonzero interior point of `K ∪ -K` that lies in the closed salient cone `K` is an interior
point of `K`: it is not in the closed set `-K`, so near it `K ∪ -K` and `K` agree. -/
private theorem mem_interior_of_mem (hs : K.Salient) (hcl : IsClosed (K : Set E)) {x : E}
    (hx : x ∈ interior ((K : Set E) ∪ -(K : Set E))) (hxK : x ∈ K) (hx0 : x ≠ 0) :
    x ∈ interior (K : Set E) :=
  interior_maximal (s := K) (t := (-(K : Set E))ᶜ ∩ interior ((K : Set E) ∪ -(K : Set E)))
    (fun _ hy ↦ (interior_subset hy.2).resolve_right hy.1)
    (hcl.neg.isOpen_compl.inter isOpen_interior) ⟨hs x hxK hx0, hx⟩

/-- Away from the origin, the interior of `K ∪ -K` is the union of the interiors of `K` and
`-K`. -/
theorem interior_union_neg_sdiff [Nontrivial E] (hs : K.Salient) (hcl : IsClosed (K : Set E)) :
    interior ((K : Set E) ∪ -(K : Set E)) \ {0} =
      interior (K : Set E) ∪ -interior (K : Set E) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hx0⟩
    rcases interior_subset hx with hxK | hxK
    · exact .inl (hs.mem_interior_of_mem hcl hx hxK hx0)
    · refine .inr (hs.mem_interior_of_mem hcl ?_ hxK (neg_ne_zero.2 hx0))
      rwa [← Set.mem_neg, ← interior_neg_eq, union_neg, neg_neg, union_comm]
  · rw [← interior_neg_eq]
    refine fun x hx ↦ ⟨union_subset (interior_mono subset_union_left)
      (interior_mono subset_union_right) hx, ?_⟩
    rintro rfl
    refine hs.zero_notMem_interior (hx.elim id fun h ↦ ?_)
    rwa [interior_neg_eq, Set.mem_neg, neg_zero] at h

/-- For a closed salient cone `K` in a nontrivial space, `K ∪ -K` is `1`-solid exactly when `K`
has nonempty interior. -/
theorem isSolidOfRank_union_neg_iff [Nontrivial E] (hs : K.Salient) (hcl : IsClosed (K : Set E)) :
    IsSolidOfRank 𝕜 ((K : Set E) ∪ -(K : Set E)) 1 ↔ (interior (K : Set E)).Nonempty := by
  constructor
  · intro h
    obtain ⟨W, hW, hWK⟩ := isSolidOfRank_iff.1 h
    have hWbot : W ≠ ⊥ := by
      rintro rfl
      simp at hW
    obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 hWbot
    have hmem : v ∈ interior (K : Set E) ∪ -interior (K : Set E) :=
      hs.interior_union_neg_sdiff hcl ▸ ⟨hWK ⟨hv, hv0⟩, hv0⟩
    exact hmem.elim (fun h ↦ ⟨v, h⟩) fun h ↦ ⟨-v, h⟩
  · rintro ⟨v, hv⟩
    have hv0 : v ≠ 0 := fun h ↦ hs.zero_notMem_interior (h ▸ hv)
    refine isSolidOfRank_iff_finrank.2 ⟨𝕜 ∙ v, inferInstance, finrank_span_singleton hv0, ?_⟩
    rintro _ ⟨hx, hx0⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx
    have hc : c ≠ 0 := fun h ↦ hx0 (by simp [h])
    refine (hs.interior_union_neg_sdiff hcl ▸ ?_ :
      c • v ∈ interior ((K : Set E) ∪ -(K : Set E)) \ {0}).1
    rcases hc.lt_or_gt with hc | hc
    · refine .inr ?_
      rw [Set.mem_neg, ← neg_smul]
      exact K.isConic.interior.smul_mem (neg_pos.2 hc) hv
    · exact .inl (K.isConic.interior.smul_mem hc hv)

end Salient

end LinearOrderedField

namespace Salient

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {K : ConvexCone ℝ E}

/-- For a closed salient cone `K`, the set `K ∪ -K` contains no plane. -/
theorem subspaceRank_union_neg_le (hs : K.Salient) (hcl : IsClosed (K : Set E)) :
    subspaceRank ℝ ((K : Set E) ∪ -(K : Set E)) ≤ 1 := by
  refine subspaceRank_le_iff.2 fun V hV ↦ ?_
  have h0 : (0 : E) ∈ K := by simpa using hV V.zero_mem
  -- in the topological vector space `V`, the cone `K ∩ V` contains `v` or `-v` for every `v`
  refine PointedCone.rank_le_one_of_forall_mem_or_neg_mem
    (C := (K.toPointedCone h0).comap V.subtype) (hcl.preimage continuous_subtypeVal)
    (fun v hv hv0 hnv ↦ hs v hv (by simpa using hv0) hnv) fun v ↦ hV v.property

/-- **The double cone of a closed salient cone has rank one.** If `K` is a closed salient convex
cone with a nonzero vector, then `K ∪ -K` contains a line but no plane. -/
theorem subspaceRank_union_neg (hs : K.Salient) (hcl : IsClosed (K : Set E))
    (hne : ∃ v ∈ K, v ≠ 0) : subspaceRank ℝ ((K : Set E) ∪ -(K : Set E)) = 1 := by
  refine (hs.subspaceRank_union_neg_le hcl).antisymm ?_
  obtain ⟨v, hv, hv0⟩ := hne
  rw [← Nat.cast_one, ← finrank_span_singleton (K := ℝ) hv0, finrank_eq_rank]
  refine rank_le_subspaceRank fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx
  exact isInvariantBlock_union_neg hcl c (smul_mem_smul_set (.inl hv))

/-- In a finite-dimensional nontrivial space, the double cone `K ∪ -K` of a closed salient cone
`K` is complemented of rank `1`: it meets the kernel of a linear functional positive at the
nonzero vectors of `K` only at the origin. -/
theorem isComplementedOfRank_union_neg [T2Space E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : K.Salient) (hcl : IsClosed (K : Set E)) :
    IsComplementedOfRank ℝ ((K : Set E) ∪ -(K : Set E)) 1 := by
  by_cases hne : ∃ v ∈ K, v ≠ 0
  · obtain ⟨f, hf⟩ := hs.exists_strongDual_forall_pos hcl
    obtain ⟨v, hv, hv0⟩ := hne
    refine (isComplementedOfRank_iff_exists_continuousLinearMap (finrank_self ℝ)).2
      ⟨f, (LinearMap.surjective_iff_ne_zero (f := (f : E →ₗ[ℝ] ℝ))).2 fun h ↦
        (hf v hv hv0).ne' (LinearMap.congr_fun h v), fun x hx hfx ↦ ?_⟩
    by_contra hx0
    rcases hx with hx | hx
    · exact (hf x hx hx0).ne' hfx
    · exact (hf (-x) hx (neg_ne_zero.2 hx0)).ne' (by rw [map_neg, hfx, neg_zero])
  · push Not at hne
    refine (isComplementedOfRank_zero_iff.2 ?_).of_le zero_le_one finrank_pos
    rintro x (hx | hx)
    · exact hne x hx
    · exact neg_eq_zero.1 (hne (-x) hx)

end Salient

end ConvexCone
