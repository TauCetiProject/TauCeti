/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Hull

/-!
# Segments in affine spaces

Two sides of a nondegenerate triangle meet only at their common vertex. This is the affine-space
form of Mathlib's `segment_inter_eq_endpoint_of_linearIndependent_sub`, with affine independence
of the three vertices in place of linear independence of the two edge vectors.

Over an ordered domain acting on a torsion-free module, if the segments from `z` to `a` and to `b`
meet only at `z`, then the nonzero directions `a -ᵥ z` and `b -ᵥ z` do not lie on a common ray
from the origin: `0 ∉ [-(a -ᵥ z), b -ᵥ z]`. This is the form in which a separating functional can be
found for the two directions (`TauCeti.exists_strongDual_neg_pos_ne_zero`).

## Main results

* `TauCeti.affineSegment_subset_of_mem`: the segment between two points of an affine segment lies
  in that segment.
* `TauCeti.pos_iff_pos_of_disjoint_affineSegment`: when two affine segments are disjoint, two
  parallel height vectors `h₀ • d = x -ᵥ x'` and `h₁ • d = y -ᵥ y'` between their endpoints have
  `0 < h₀ ↔ 0 < h₁`.
* `TauCeti.affineSegment_eq_union_of_mem_affineSegment` and
  `TauCeti.segment_eq_union_of_mem_segment`: a point of a segment splits it into two subsegments.

* `AffineIndependent.affineSegment_inter_eq_endpoint`: two sides of a nondegenerate triangle meet
  only at their common vertex.
* `TauCeti.zero_notMem_segment_of_affineSegment_inter_eq`: two segments from `z` meeting only at
  `z` point in directions not on a common ray.
* `Set.EqOn.image_Icc_eq_segment`: a map of the line that is affine on `[a, b]` sends it onto the
  segment between the images of the endpoints.
-/

public section

namespace TauCeti

/-- The convex hull of a pair of vertices written as a tuple is their segment. -/
theorem convexHull_range_pair (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {V : Type*} [AddCommMonoid V] [Module R V] (x y : V) :
    convexHull R (Set.range ![x, y]) = segment R x y := by
  rw [Matrix.range_cons_cons_empty, convexHull_pair]

end TauCeti

variable {R V P : Type*} [Ring R] [PartialOrder R] [ZeroLEOneClass R]
  [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- Two sides of a nondegenerate triangle meet only at their common vertex. -/
theorem AffineIndependent.affineSegment_inter_eq_endpoint {a b c : P}
    (h : AffineIndependent R ![a, b, c]) : affineSegment R a b ∩ affineSegment R b c = {b} := by
  have hli : LinearIndependent R ![a -ᵥ b, c -ᵥ b] := by
    convert ((affineIndependent_iff_linearIndependent_vsub R _ 1).1 h).comp
      ![⟨0, by decide⟩, ⟨2, by decide⟩] (by decide) using 1
    ext i
    fin_cases i <;> simp
  -- Mathlib's `segment_inter_eq_endpoint_of_linearIndependent_sub` would need `AddRightMono R` to
  -- identify `segment` with `affineSegment`, so we argue with the line-map parameters directly.
  refine Set.Subset.antisymm ?_ <| Set.singleton_subset_iff.2
    ⟨⟨1, ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one a b⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero b c⟩⟩
  rintro x ⟨⟨s, -, rfl⟩, ⟨t, -, ht⟩⟩
  -- Measured from `b`, the point is `(1 - s) • (a -ᵥ b) = t • (c -ᵥ b)`, so `t = 0`.
  have hst := congrArg (· -ᵥ b) ht
  simp only [AffineMap.lineMap_vsub_right, AffineMap.lineMap_vsub_left] at hst
  obtain ⟨-, h0⟩ := LinearIndependent.pair_iff.1 hli (1 - s) (-t) (by
    rw [neg_smul, ← sub_eq_add_neg, hst, sub_self])
  rw [Set.mem_singleton_iff, ← ht, neg_eq_zero.1 h0, AffineMap.lineMap_apply_zero]

namespace TauCeti

section OrderedRing

variable {k : Type*} [Ring k] [PartialOrder k] [IsOrderedRing k] [Module k V]

/-- The affine segment between two points of an affine segment lies in that segment. -/
theorem affineSegment_subset_of_mem {x y p₁ p₂ : P}
    (hx : x ∈ affineSegment k p₁ p₂) (hy : y ∈ affineSegment k p₁ p₂) :
    affineSegment k x y ⊆ affineSegment k p₁ p₂ := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨AffineMap.lineMap a b μ, (convex_Icc (0 : k) 1).lineMap_mem ha hb hμ,
    (AffineMap.lineMap p₁ p₂ : k →ᵃ[k] P).apply_lineMap a b μ⟩

end OrderedRing

section DivisionRing

variable {k : Type*} [DivisionRing k] [LinearOrder k] [IsOrderedRing k] [Module k V]

/-- **Heights between disjoint affine segments keep their sign.** Let `affineSegment k x y` and
`affineSegment k x' y'` be disjoint affine segments, with `h₀ • d = x -ᵥ x'` and
`h₁ • d = y -ᵥ y'`. Then `0 < h₀ ↔ 0 < h₁`: if `h₀` and `h₁` did not have the same sign, the
linearly interpolated points at parameter `h₀ / (h₀ - h₁) ∈ [0, 1]` would coincide. -/
theorem pos_iff_pos_of_disjoint_affineSegment {x y x' y' : P} {d : V}
    (hdisj : Disjoint (affineSegment k x y) (affineSegment k x' y'))
    {h₀ h₁ : k} (h₀d : h₀ • d = x -ᵥ x') (h₁d : h₁ • d = y -ᵥ y') :
    0 < h₀ ↔ 0 < h₁ := by
  have aux {a b a' b' : P} {r₀ r₁ : k}
      (hd : Disjoint (affineSegment k a b) (affineSegment k a' b'))
      (hr₀ : r₀ • d = a -ᵥ a') (hr₁ : r₁ • d = b -ᵥ b') (hpos : 0 < r₀) : 0 < r₁ := by
    by_contra! hle
    have hsub : 0 < r₀ - r₁ := sub_pos.2 (hle.trans_lt hpos)
    set μ : k := r₀ / (r₀ - r₁)
    have hμ : μ ∈ Set.Icc (0 : k) 1 :=
      ⟨div_nonneg hpos.le hsub.le, by
        dsimp only [μ]
        rw [div_eq_mul_inv, ← mul_inv_cancel₀ hsub.ne']
        exact mul_le_mul_of_nonneg_right (by simpa using sub_le_sub_left hle r₀)
          (inv_nonneg.2 hsub.le)⟩
    have heq : AffineMap.lineMap a b μ = AffineMap.lineMap a' b' μ := by
      rw [← vsub_eq_zero_iff_eq, AffineMap.lineMap_vsub_lineMap, ← hr₀, ← hr₁,
        AffineMap.lineMap_apply_module, smul_smul, smul_smul, ← add_smul]
      have h0 : (1 - μ) * r₀ + μ * r₁ = 0 := by
        rw [sub_mul, one_mul, sub_add, ← mul_sub, div_mul_cancel₀ _ hsub.ne', sub_self]
      rw [h0, zero_smul]
    exact Set.disjoint_left.1 hd ⟨μ, hμ, rfl⟩ ⟨μ, hμ, heq.symm⟩
  exact ⟨aux hdisj h₀d h₁d,
    aux (by rwa [affineSegment_comm k y x, affineSegment_comm k y' x']) h₁d h₀d⟩

end DivisionRing

section IsTorsionFree

variable {k : Type*} [Ring k] [PartialOrder k] [IsOrderedRing k] [IsDomain k] [Module k V]
  [Module.IsTorsionFree k V]

/-- If the segments from `z` to `a` and to `b` meet only at `z`, then `a -ᵥ z` and `b -ᵥ z` are
nonzero and do not lie on a common ray from `0`: `0 ∉ [-(a -ᵥ z), b -ᵥ z]`. -/
theorem zero_notMem_segment_of_affineSegment_inter_eq {a b z : P} (ha : a ≠ z) (hb : b ≠ z)
    (hab : affineSegment k z a ∩ affineSegment k z b = {z}) :
    (0 : V) ∉ segment k (-(a -ᵥ z)) (b -ᵥ z) := by
  rintro ⟨s, t, hs, ht, hst, he⟩
  rw [smul_neg, neg_add_eq_zero] at he
  have hm : t • (b -ᵥ z) +ᵥ z ∈ affineSegment k z a ∩ affineSegment k z b :=
    ⟨⟨s, ⟨hs, hst ▸ le_add_of_nonneg_right ht⟩, by rw [AffineMap.lineMap_apply, he]⟩,
      ⟨t, ⟨ht, hst ▸ le_add_of_nonneg_left hs⟩, by rw [AffineMap.lineMap_apply]⟩⟩
  rw [hab, Set.mem_singleton_iff, ← vsub_eq_zero_iff_eq, vadd_vsub, smul_eq_zero] at hm
  rcases hm with rfl | hm
  · rw [zero_smul, smul_eq_zero] at he
    rcases he with rfl | he
    · simp at hst
    · exact ha (vsub_eq_zero_iff_eq.1 he)
  · exact hb (vsub_eq_zero_iff_eq.1 hm)

end IsTorsionFree

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [Module k V]

/-- A closed affine segment is the union of its two subsegments at any point on it. -/
theorem affineSegment_eq_union_of_mem_affineSegment {x y z : P}
    (hz : z ∈ affineSegment k x y) :
    affineSegment k x y = affineSegment k x z ∪ affineSegment k z y := by
  obtain ⟨s, hs, rfl⟩ := hz
  let f : k →ᵃ[k] P := AffineMap.lineMap x y
  have hseg (t u : k) (htu : t ≤ u) :
      affineSegment k (f t) (f u) = f '' Set.Icc t u := by
    rw [← affineSegment_image, affineSegment_eq_segment, segment_eq_Icc htu]
  have hleft : affineSegment k x (f s) = f '' Set.Icc 0 s := by
    simpa only [f, AffineMap.lineMap_apply_zero] using hseg 0 s hs.1
  have hright : affineSegment k (f s) y = f '' Set.Icc s 1 := by
    simpa only [f, AffineMap.lineMap_apply_one] using hseg s 1 hs.2
  rw [hleft, hright, ← Set.image_union, Set.Icc_union_Icc_eq_Icc hs.1 hs.2]
  rfl

/-- A closed segment in a module is the union of the two subsegments at a point on it. -/
theorem segment_eq_union_of_mem_segment {x y z : V} (hz : z ∈ segment k x y) :
    segment k x y = segment k x z ∪ segment k z y := by
  simpa only [affineSegment_eq_segment] using
    (affineSegment_eq_union_of_mem_affineSegment (k := k) (x := x) (y := y) (z := z)
      (by rwa [affineSegment_eq_segment]))

/-- A map of the line that agrees with an affine map on `[a, b]` sends `[a, b]` onto the segment
between the images of its endpoints. -/
theorem _root_.Set.EqOn.image_Icc_eq_segment {g : k → V} {A : k →ᵃ[k] V} {a b : k}
    (hA : Set.EqOn g A (Set.Icc a b)) (hab : a ≤ b) :
    g '' Set.Icc a b = segment k (g a) (g b) := by
  rw [hA.image_eq, ← segment_eq_Icc hab, hA ⟨le_rfl, hab⟩, hA ⟨hab, le_rfl⟩]
  exact image_segment k A _ _

end TauCeti
