/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import TauCeti.Analysis.Convex.Extreme

/-!
# Exposed sets, relative interiors and continuous affine equivalences

An exposed subset of a set `P` which meets the intrinsic interior of `P` is all of `P`
(`IsExposed.eq_of_mem_intrinsicInterior`), by extreme-subset rigidity.
A nonempty exposed subset with the same finite affine dimension as `P` is also all of `P`
(`IsExposed.eq_of_finrank_vectorSpan_eq`). Subtracting a multiple of a functional constant
on `P` preserves the maximizers on `P` (`ContinuousLinearMap.toExposed_sub_smul_of_eq`).
Continuous affine equivalences carry exposed subsets to
exposed subsets (`IsExposed.image_continuousAffineEquiv`): composing an exposing functional with
the inverse linear part preserves all comparisons, since the inverse translation contributes the
same additive constant at every point. The part of an exposed subset in a subset of the ambient
set is exposed in that subset (`IsExposed.inter_of_subset`).

A nonempty exposed subset of a set containing the origin, which does not itself contain the
origin, is the level set of an exposing functional at a positive level
(`IsExposed.eq_setOf_apply_eq_of_zero_notMem`); this is how the faces of a polytope containing the
origin are tested away from it. An endpoint of a segment is exposed once a continuous functional
separates the two endpoints (`ContinuousLinearMap.isExposed_segment_singleton_right`).

An exposing functional is constant on its exposed set and strictly smaller on the
other points of the parent set. It annihilates the direction of the exposed set.
These facts allow an exposing functional to serve as an outward conormal.

Adapted from `Mei/Analysis/Convex/Exposed.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0).
The intersection lemma (copyright 2026 Mei contributors, author Codex) is adapted
from the same file at Mei commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
The exposed-direction, equal-dimension, constant-height and supporting-facet lemmas are adapted
from the same file at Mei commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The common-facet lemma is adapted from `Mei/Geometry/Convex/Polyhedron/Face/Ridge.lean`
at that commit.
The first segment parameter lemma is adapted from
`Mei/Geometry/Convex/PolyhedralCochain/Stokes/Endpoint.lean` at that commit.
Original author: Codex. Original copyright: Mei contributors.
-/

public section

namespace ContinuousAffineMap

variable {𝕜 V : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [PartialOrder 𝕜]
  [IsOrderedAddMonoid 𝕜] [ContinuousAdd 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] {P : Set V}

/-- A supporting level of a continuous affine functional is exposed in any set on which the
functional is bounded above by that level. -/
theorem isExposed_setOf_eq_of_le (g : V →ᴬ[𝕜] 𝕜) {c : 𝕜} (hg : ∀ x ∈ P, g x ≤ c) :
    IsExposed 𝕜 P {x ∈ P | g x = c} := by
  rintro ⟨p, hp, hpc⟩
  have hlin : (g.toAffineMap.linear : V → 𝕜) = fun x => g x + -g 0 := by
    ext x
    simpa only [ContinuousAffineMap.coe_toAffineMap, Pi.sub_apply, sub_eq_add_neg] using
      congrFun g.toAffineMap.decomp' x
  let l : StrongDual 𝕜 V := ⟨g.toAffineMap.linear, by
    rw [LinearMap.toFun_eq_coe, hlin]
    exact g.continuous.add continuous_const⟩
  have hl : (l : V → 𝕜) = g.toAffineMap.linear := ContinuousLinearMap.coe_mk' _ _
  have hval (x : V) : g x = l x + g 0 := by
    rw [congrFun hl, congrFun hlin, add_assoc, neg_add_cancel, add_zero]
  have hcmp (a b : V) : l a ≤ l b ↔ g a ≤ g b := by
    rw [hval a, hval b, add_le_add_iff_right]
  refine ⟨l, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨hx, fun y hy => (hcmp y x).mpr ((hg y hy).trans_eq hxc.symm)⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, le_antisymm (hg x hx) (by simpa only [hpc] using (hcmp p x).mp (hmax p hp))⟩

end ContinuousAffineMap

/-- A function preserving and reflecting comparisons with a linear functional cuts out
its exposed set at any attained upper bound. -/
theorem ContinuousLinearMap.toExposed_eq_levelSet {𝕜 E α : Type*} [TopologicalSpace 𝕜]
    [Ring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]
    [PartialOrder α] (l : E →L[𝕜] 𝕜) {A : Set E} {g : E → α} {c : α} {w : E}
    (hw : w ∈ A) (he : g w = c) (hb : ∀ x ∈ A, g x ≤ c)
    (hcmp : ∀ x y, l x ≤ l y ↔ g x ≤ g y) :
    l.toExposed A = {x ∈ A | g x = c} := by
  refine Set.Subset.antisymm (fun x hx => ⟨hx.1, (hb x hx.1).antisymm ?_⟩) ?_
  · exact he ▸ (hcmp w x).mp (hx.2 w hw)
  · exact fun x hx => ⟨hx.1, fun y hy => (hcmp y x).mpr ((hb y hy).trans_eq hx.2.symm)⟩

namespace IsExposed



section Restrict

variable {𝕜 E : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
  [TopologicalSpace E] [Module 𝕜 E] {A F Q : Set E}

/-- Shrinking the ambient set of an exposed subset: the part of `F` in a subset `Q` of `A` is
exposed in `Q`. -/
theorem inter_of_subset (hF : IsExposed 𝕜 A F) (hQA : Q ⊆ A) : IsExposed 𝕜 Q (F ∩ Q) := by
  rintro ⟨x, hxF, hxQ⟩
  obtain ⟨l, rfl⟩ := hF ⟨x, hxF⟩
  exact ⟨l, Set.Subset.antisymm (fun z hz => ⟨hz.2, fun y hy => hz.1.2 y (hQA hy)⟩)
    fun z hz => ⟨⟨hQA hz.1, fun y hy => (hxF.2 y hy).trans (hz.2 x hxQ)⟩, hz.1⟩⟩

end Restrict

section PositiveLevel

variable {𝕜 E : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
  [TopologicalSpace E] [Module 𝕜 E] {A B : Set E}

/-- A nonempty exposed subset `B` of a set `A` containing the origin, with `0 ∉ B`, is the level
set `{x ∈ A | l x = c}` of a continuous linear functional `l` at a positive level `c` which bounds
`l` on `A`. -/
theorem eq_setOf_apply_eq_of_zero_notMem (hAB : IsExposed 𝕜 A B) (hB : B.Nonempty)
    (h0A : 0 ∈ A) (h0B : 0 ∉ B) :
    ∃ (l : StrongDual 𝕜 E) (c : 𝕜), 0 < c ∧ (∀ x ∈ A, l x ≤ c) ∧ B = {x ∈ A | l x = c} := by
  obtain ⟨l, rfl⟩ := hAB hB
  obtain ⟨w, hwA, hw⟩ := hB
  refine ⟨l, l w, lt_of_le_of_ne (by simpa using hw 0 h0A) fun h ↦ h0B ⟨h0A, ?_⟩, hw,
    l.toExposed_eq_levelSet hwA rfl hw (fun _ _ => Iff.rfl)⟩
  simpa [← h] using hw

end PositiveLevel

section Intersections

variable {R V : Type*} [TopologicalSpace R] [Ring R] [PartialOrder R] [IsOrderedRing R]
  [ContinuousAdd R] [AddCommMonoid V] [TopologicalSpace V] [Module R V] {P Q F G : Set V}

/-- Intersections of exposed subsets are exposed in the intersection of their
ambient sets. This includes empty intersections and requires no convexity. -/
theorem inter_inter (hF : IsExposed R P F) (hG : IsExposed R Q G) :
    IsExposed R (P ∩ Q) (F ∩ G) := by
  have hf := hF.inter_of_subset (Set.inter_subset_left : P ∩ Q ⊆ P)
  have hg := hG.inter_of_subset (Set.inter_subset_right : P ∩ Q ⊆ Q)
  have heq : (F ∩ (P ∩ Q)) ∩ (G ∩ (P ∩ Q)) = F ∩ G := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2.1⟩, fun hx =>
      ⟨⟨hx.1, hF.subset hx.1, hG.subset hx.2⟩,
        ⟨hx.2, hF.subset hx.1, hG.subset hx.2⟩⟩⟩
  exact heq ▸ hf.inter hg

end Intersections

section AffineDimension

variable {𝕜 V : Type*} [Field 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {P F : Set V}

/-- A nonempty exposed subset of full relative dimension is the whole ambient set.
Only the affine direction of the ambient set needs to be finite dimensional. -/
theorem eq_of_finrank_vectorSpan_eq [FiniteDimensional 𝕜 (vectorSpan 𝕜 P)]
    (hF : IsExposed 𝕜 P F) (hne : F.Nonempty)
    (hdim : Module.finrank 𝕜 (vectorSpan 𝕜 F) = Module.finrank 𝕜 (vectorSpan 𝕜 P)) :
    F = P := by
  have hspan := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono 𝕜 hF.subset) hdim
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨z, hz⟩ := hne
  have hconst : Set.EqOn l (fun _ => l z) (l.toExposed P) :=
    fun x hx => le_antisymm (hz.2 x hx.1) (hx.2 z hz.1)
  have hlin := AffineMap.linear_eqOn_vectorSpan
    (f := l.toLinearMap.toAffineMap) (g := AffineMap.const 𝕜 V (l z)) hconst
  refine hF.subset.antisymm fun x hx => ⟨hx, fun y hy => ?_⟩
  have hv := vsub_mem_vectorSpan 𝕜 hx hz.1
  rw [← hspan] at hv
  have he : l x = l z := by
    exact sub_eq_zero.mp (by simpa using hlin hv)
  exact (hz.2 y hy).trans_eq he.symm

open Set Module in
/-- Two distinct exposed faces of equal dimension intersect in a given nonempty facet of
the first whenever the second contains that facet. -/
theorem inter_eq_of_common_facet {G Q : Set V} [FiniteDimensional 𝕜 (vectorSpan 𝕜 P)]
    (hF : IsExposed 𝕜 P F) (hG : IsExposed 𝕜 P G) (hQ : IsExposed 𝕜 F Q)
    (hne : Q.Nonempty) (hQG : Q ⊆ G) (hFG : F ≠ G)
    (hfd : finrank 𝕜 (vectorSpan 𝕜 F) = finrank 𝕜 (vectorSpan 𝕜 G))
    (hqd : finrank 𝕜 (vectorSpan 𝕜 Q) + 1 = finrank 𝕜 (vectorSpan 𝕜 F)) :
    F ∩ G = Q := by
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 F) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 hF.subset)
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 G) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 hG.subset)
  have hsub := subset_inter hQ.subset hQG
  have hne' := hne.mono hsub
  have hI : IsExposed 𝕜 F (F ∩ G) := inter_comm G F ▸ hG.inter_of_subset hF.subset
  -- If the intersection had full dimension in the first face, the two faces would agree.
  have hlt : finrank 𝕜 (vectorSpan 𝕜 (F ∩ G)) < finrank 𝕜 (vectorSpan 𝕜 F) := by
    refine lt_of_le_of_ne (Submodule.finrank_mono (vectorSpan_mono 𝕜 inter_subset_left))
      fun he => hFG ?_
    have hIF := hI.eq_of_finrank_vectorSpan_eq hne' he
    have hFGsub : F ⊆ G := hIF ▸ inter_subset_right
    exact (hF.mono hG.subset hFGsub).eq_of_finrank_vectorSpan_eq (hne.mono hQ.subset) hfd
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 (F ∩ G)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 (inter_subset_left : F ∩ G ⊆ F))
  have hle := Submodule.finrank_mono (vectorSpan_mono 𝕜 hsub)
  exact ((hQ.mono inter_subset_left hsub).eq_of_finrank_vectorSpan_eq hne (by omega)).symm

open Module in
/-- An exposed facet is maximal among proper exposed subsets of its parent.

Adapted from `Mei/Analysis/Convex/Exposed.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex. -/
theorem eq_of_subset_of_finrank_add_one {G : Set V} (hF : IsExposed 𝕜 P F)
    (hne : F.Nonempty)
    (hdim : Module.finrank 𝕜 (vectorSpan 𝕜 F) + 1 = Module.finrank 𝕜 (vectorSpan 𝕜 P))
    (hG : IsExposed 𝕜 P G) (hFG : F ⊆ G) (hproper : G ≠ P) : F = G := by
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 P) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 G) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 hG.subset)
  have hle := Submodule.finrank_mono (vectorSpan_mono 𝕜 hG.subset)
  have hlt : Module.finrank 𝕜 (vectorSpan 𝕜 G) < Module.finrank 𝕜 (vectorSpan 𝕜 P) := by
    have hneG : G.Nonempty := hne.mono hFG
    have hneq : Module.finrank 𝕜 (vectorSpan 𝕜 G) ≠ Module.finrank 𝕜 (vectorSpan 𝕜 P) :=
      fun he => hproper (hG.eq_of_finrank_vectorSpan_eq hneG he)
    omega
  have hlow := Submodule.finrank_mono (vectorSpan_mono 𝕜 hFG)
  exact (hF.mono hG.subset hFG).eq_of_finrank_vectorSpan_eq hne (by omega)

end AffineDimension

section Facet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {P F : Set V} [FiniteDimensional ℝ (vectorSpan ℝ P)]

/-- If a supporting affine functional vanishes at a relative interior point of an exposed
facet and is nonconstant along the ambient set, its zero level cuts out that facet. -/
theorem eq_setOf_eq_zero_of_finrank_add_one (hF : IsExposed ℝ P F) {g : V →ᵃ[ℝ] ℝ}
    (hd : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P))
    {p : V} (hp : p ∈ intrinsicInterior ℝ F) (hp₀ : g p = 0) (hg : ∀ x ∈ P, g x ≤ 0)
    (hne : ¬ vectorSpan ℝ P ≤ g.linear.ker) : F = {x ∈ P | g x = 0} := by
  let G := {x ∈ P | g x = 0}
  have hsub : F ⊆ G := by
    intro x hx
    have hz := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -g)
      (fun y hy => by simpa using hg y (hF.subset hy)) hp (by simp [hp₀]) hx
    exact ⟨hF.subset hx, by simpa using hz⟩
  have hGP : G ⊆ P := fun _ hx => hx.1
  have hFG : IsExposed ℝ G F := by
    simpa only [Set.inter_eq_left.mpr hsub] using hF.inter_of_subset hGP
  have hker : vectorSpan ℝ G ≤ g.linear.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    simpa using (AffineMap.linear_eqOn_vectorSpan (g := AffineMap.const ℝ V 0)
      (s := G) (fun _ hx => hx.2)) hv
  have hspan := vectorSpan_mono ℝ hGP
  have hlt : vectorSpan ℝ G < vectorSpan ℝ P :=
    lt_of_le_of_ne hspan fun he => hne (he ▸ hker)
  have : FiniteDimensional ℝ (vectorSpan ℝ G) :=
    Submodule.finiteDimensional_of_le hspan
  have hle := Submodule.finrank_lt_finrank_of_lt hlt
  have hge := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  exact hFG.eq_of_finrank_vectorSpan_eq ⟨p, intrinsicInterior_subset hp⟩ (by omega)

end Facet

section IntrinsicInterior

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {P F : Set V}

/-- An exposed subset meeting the intrinsic interior of its ambient set is the whole set.
Neither convexity nor finite dimensionality is required. -/
theorem eq_of_mem_intrinsicInterior (hF : IsExposed ℝ P F) {x : V} (hxF : x ∈ F)
    (hx : x ∈ intrinsicInterior ℝ P) : F = P := by
  exact hF.isExtreme.eq_of_mem_intrinsicInterior hxF hx

/-- Every proper exposed subset lies in the relative frontier of its ambient set. -/
theorem subset_intrinsicFrontier (hF : IsExposed ℝ P F) (hne : F ≠ P) :
    F ⊆ intrinsicFrontier ℝ P := by
  exact hF.isExtreme.subset_intrinsicFrontier hne

end IntrinsicInterior

section ContinuousAffineEquiv

variable {V W : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℝ V]
  [AddCommGroup W] [TopologicalSpace W] [Module ℝ W] [IsTopologicalAddGroup W]
  {P F : Set V}

/-- Continuous affine equivalences preserve exposed subsets. -/
theorem image_continuousAffineEquiv (hF : IsExposed ℝ P F) (e : V ≃ᴬ[ℝ] W) :
    IsExposed ℝ (e '' P) (e '' F) := by
  intro hne
  obtain ⟨l, hl⟩ := hF hne.of_image
  set g := e.symm.toContinuousAffineMap
  have hval (y : W) : l (e.symm y) = l (g.contLinear y) + l (e.symm 0) := by
    rw [← map_add]
    congr 1
    have := g.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    exact this
  refine ⟨l.comp g.contLinear, ?_⟩
  ext y
  have hcmp (a b : W) : l.comp g.contLinear a ≤ l.comp g.contLinear b ↔
      l (e.symm a) ≤ l (e.symm b) := by
    simp only [hval a, hval b, add_le_add_iff_right, ContinuousLinearMap.comp_apply]
  simp only [hl, Set.mem_image, Set.mem_ofPred_eq, hcmp]
  constructor
  · rintro ⟨x, ⟨hxP, hxmax⟩, rfl⟩
    refine ⟨⟨x, hxP, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa using hxmax z hz
  · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
    exact ⟨x, ⟨hxP, fun z hz => by simpa using hmax (e z) ⟨z, hz, rfl⟩⟩, rfl⟩

end ContinuousAffineEquiv

end IsExposed

namespace ContinuousLinearMap

section Direction

variable {𝕜 V : Type*} [Ring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {P : Set V}

/-- Given one maximizer, the exposed set consists of the points with the same functional value. -/
theorem mem_toExposed_iff_of_mem (l : V →L[𝕜] 𝕜) {x y : V} (hy : y ∈ l.toExposed P) :
    x ∈ l.toExposed P ↔ x ∈ P ∧ l x = l y := by
  constructor
  · intro hx
    exact ⟨hx.1, le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, fun z hz => hxy ▸ hy.2 z hz⟩

/-- The functional is strictly smaller away from the exposed set. -/
theorem apply_lt_of_notMem_toExposed (l : V →L[𝕜] 𝕜) {x y : V} (hx : x ∈ P)
    (hxF : x ∉ l.toExposed P) (hy : y ∈ l.toExposed P) : l x < l y :=
  lt_of_le_of_ne (hy.2 x hx) fun hxy => hxF ((l.mem_toExposed_iff_of_mem hy).mpr ⟨hx, hxy⟩)

/-- The functional is positive on the displacement from a non-maximizing point of the
parent set to a maximizer. -/
theorem apply_sub_pos_of_notMem_toExposed [AddRightStrictMono 𝕜] (l : V →L[𝕜] 𝕜) {x y : V}
    (hx : x ∈ P) (hxF : x ∉ l.toExposed P) (hy : y ∈ l.toExposed P) : 0 < l (y - x) := by
  rw [map_sub, sub_pos]
  exact l.apply_lt_of_notMem_toExposed hx hxF hy

/-- A functional exposing a nonempty proper subset is nonzero on some direction
of the parent set. -/
theorem exists_apply_ne_zero_of_eq_toExposed (l : V →L[𝕜] 𝕜) {F : Set V}
    (hl : F = l.toExposed P) (hne : F.Nonempty) (hP : ¬ P ⊆ F) :
    ∃ v ∈ (affineSpan 𝕜 P).direction, l v ≠ 0 := by
  rw [hl] at hne hP
  obtain ⟨x, hx, hxF⟩ := Set.not_subset.mp hP
  obtain ⟨y, hy⟩ := hne
  refine ⟨y - x, AffineSubspace.vsub_mem_direction
    (subset_affineSpan 𝕜 P hy.1) (subset_affineSpan 𝕜 P hx), ?_⟩
  rw [map_sub]
  exact sub_ne_zero.mpr (l.apply_lt_of_notMem_toExposed hx hxF hy).ne'

/-- An exposing functional annihilates the direction of its exposed set. -/
theorem direction_affineSpan_le_ker_of_eq_toExposed (l : V →L[𝕜] 𝕜) {F : Set V}
    (hl : F = l.toExposed P) : (affineSpan 𝕜 F).direction ≤ l.toLinearMap.ker := by
  rw [hl, direction_affineSpan, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact LinearMap.mem_ker.mpr (by
    simp only [ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub]
    exact sub_eq_zero.mpr ((l.mem_toExposed_iff_of_mem hy).mp hx).2)

/-- A vector with nonzero functional value lies outside the direction of the exposed set. -/
theorem notMem_direction_affineSpan_of_eq_toExposed (l : V →L[𝕜] 𝕜) {F : Set V}
    (hl : F = l.toExposed P) {v : V} (hv : l v ≠ 0) : v ∉ (affineSpan 𝕜 F).direction :=
  fun h => hv (LinearMap.mem_ker.mp (l.direction_affineSpan_le_ker_of_eq_toExposed hl h))

end Direction

/-- If a segment meets an exposed set while the exposing functional is decreasing along the
segment, the point of contact is at the least parameter where the segment meets the parent set. -/
theorem isLeast_of_lineMap_mem_toExposed {𝕜 V : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (l : V →L[𝕜] 𝕜) {P : Set V} {x y : V} {t : 𝕜}
    (ht : t ∈ Set.Icc 0 1) (hp : AffineMap.lineMap x y t ∈ l.toExposed P)
    (hslope : l (y - x) < 0) :
    IsLeast (Set.Icc (0 : 𝕜) 1 ∩ AffineMap.lineMap x y ⁻¹' P) t := by
  refine ⟨⟨ht, hp.1⟩, fun s hs => ?_⟩
  have hle := hp.2 _ hs.2
  simp only [AffineMap.lineMap_apply_module', map_add, map_smul, smul_eq_mul] at hle
  exact le_of_not_gt fun hst => (mul_lt_mul_of_neg_right hst hslope).not_ge
    (le_of_add_le_add_right hle)

section Segment

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [ContinuousMul 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- An endpoint `y` of a segment `[x, y]` is an exposed point of it as soon as some continuous
linear functional separates `x` from `y`. -/
theorem isExposed_segment_singleton_right {x y : E} (l : StrongDual 𝕜 E) (h : l x ≠ l y) :
    IsExposed 𝕜 (segment 𝕜 x y) {y} := by
  have hpos : 0 < (l y - l x) ^ 2 := by positivity [sub_ne_zero.2 h.symm]
  rintro -
  refine ⟨(l y - l x) • l, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ rfl
    refine ⟨right_mem_segment 𝕜 x _, ?_⟩
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [FunLike.coe_smul, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_nonneg ha hpos.le]
  · rintro _ ⟨⟨a, b, ha, hb, hab, rfl⟩, hmax⟩
    obtain rfl : b = 1 - a := by linarith
    have hy := hmax y (right_mem_segment 𝕜 x y)
    simp only [FunLike.coe_smul, Pi.smul_apply, map_add, map_smul,
      smul_eq_mul] at hy
    obtain rfl : a = 0 := by nlinarith [mul_nonneg ha hpos.le]
    simp

end Segment

/-- Subtracting a multiple of a height constant on `P` preserves the maximizers on `P`. -/
theorem toExposed_sub_smul_of_eq {𝕜 V : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    (l f : StrongDual 𝕜 V) (P : Set V) (a : 𝕜) {c : 𝕜} (hf : ∀ x ∈ P, f x = c) :
    (l - a • f).toExposed P = l.toExposed P := by
  ext x
  by_cases hx : x ∈ P
  · simp only [toExposed, Set.mem_ofPred_eq, hx, true_and, sub_apply, smul_apply]
    exact forall₂_congr fun y hy => by rw [hf x hx, hf y hy, sub_le_sub_iff_right]
  · simp [toExposed, hx]

end ContinuousLinearMap
