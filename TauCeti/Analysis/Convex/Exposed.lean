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
public import TauCeti.Order.Filter.Extr

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Exposed sets, relative interiors and continuous affine equivalences

An exposed subset of a set `P` which meets the intrinsic interior of `P` is all of `P`
(`IsExposed.eq_of_mem_intrinsicInterior`), by extreme-subset rigidity.
A nonempty exposed subset with the same finite affine dimension as `P` is also all of `P`
(`IsExposed.eq_of_finrank_vectorSpan_eq`). Subtracting a multiple of a functional constant
on `P` preserves the maximizers on `P` (`ContinuousLinearMap.toExposed_sub_smul_of_eq`).
The maximizers of a continuous affine functional form an exposed subset
(`ContinuousAffineMap.isExposed_setOf_forall_le`), so in particular every supporting level is
exposed (`ContinuousAffineMap.isExposed_setOf_eq_of_le`) and continuous affine equivalences carry
exposed subsets to exposed subsets (`IsExposed.image_continuousAffineEquiv`). The part of an
exposed subset in a subset of the ambient set is exposed in that subset
(`IsExposed.inter_of_subset`). An exposed subset is the intersection of its ambient set with
its affine hull (`IsExposed.eq_inter_affineSpan`).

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
The statement of the intersection lemma (copyright 2026 Mei contributors, author Codex)
is adapted from the same file at Mei commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
The exposed-direction, equal-dimension, constant-height and supporting-facet lemmas are adapted
from the same file at Mei commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The common-facet lemma is adapted from `Mei/Geometry/Convex/Polyhedron/Face/Ridge.lean`
at that commit.
The first segment parameter lemma is adapted from
`Mei/Geometry/Convex/PolyhedralCochain/Stokes/Endpoint.lean` at that commit.
Original author: Codex. Original copyright: Mei contributors.

The proof of `IsExposed.inter_inter` adapts `IsExposed.inter` from
`Mathlib/Analysis/Convex/Exposed.lean` (copyright 2021 Yaël Dillies and Bhavik Mehta,
Apache 2.0).
-/

public section

/-- A function preserving and reflecting comparisons with a linear functional cuts out
its exposed set at any attained upper bound. -/
theorem ContinuousLinearMap.toExposed_eq_levelSet {𝕜 E α : Type*} [TopologicalSpace 𝕜]
    [Ring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]
    [PartialOrder α] (l : E →L[𝕜] 𝕜) {A : Set E} {g : E → α} {c : α} {w : E}
    (hw : w ∈ A) (he : g w = c) (hb : ∀ x ∈ A, g x ≤ c)
    (hcmp : ∀ x ∈ A, ∀ y ∈ A, l x ≤ l y ↔ g x ≤ g y) :
    l.toExposed A = {x ∈ A | g x = c} := by
  rw [toExposed, ← TauCeti.maximizers_eq_levelSet hb ⟨w, hw, he⟩]
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hx => forall₂_congr fun y hy => hcmp y hy x hx

namespace ContinuousAffineMap

variable {𝕜 V : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [ContinuousConstVAdd 𝕜 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]

/-- The maximizers of a continuous affine functional on a set form an exposed subset. -/
theorem isExposed_setOf_forall_le [Preorder 𝕜] [IsOrderedAddMonoid 𝕜]
    (g : V →ᴬ[𝕜] 𝕜) (P : Set V) : IsExposed 𝕜 P {x ∈ P | ∀ y ∈ P, g y ≤ g x} := by
  rintro -
  have hlin : (g.toAffineMap.linear : V → 𝕜) = fun x => (-g 0) +ᵥ g x := by
    ext x
    simpa only [ContinuousAffineMap.coe_toAffineMap, Pi.sub_apply, sub_eq_neg_add,
      vadd_eq_add] using congrFun g.toAffineMap.decomp' x
  let l : StrongDual 𝕜 V := ⟨g.toAffineMap.linear, by
    rw [LinearMap.toFun_eq_coe, hlin]
    exact g.continuous.const_vadd (-g 0)⟩
  have hl : (l : V → 𝕜) = g.toAffineMap.linear := ContinuousLinearMap.coe_mk' _ _
  have hval (x : V) : g x = l x + g 0 := by
    simpa only [hl, ContinuousAffineMap.coe_toAffineMap, Pi.add_apply] using
      congrFun g.toAffineMap.decomp x
  refine ⟨l, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall₂_congr fun y _ => ?_
  rw [hval y, hval x, add_le_add_iff_right]

/-- A supporting level of a continuous affine functional is exposed in any set on which the
functional is bounded above by that level. -/
theorem isExposed_setOf_eq_of_le [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    {P : Set V} (g : V →ᴬ[𝕜] 𝕜) {c : 𝕜} (hg : ∀ x ∈ P, g x ≤ c) :
    IsExposed 𝕜 P {x ∈ P | g x = c} := by
  intro hne
  have heq := TauCeti.maximizers_eq_levelSet hg hne
  rw [← heq] at hne ⊢
  exact g.isExposed_setOf_forall_le P hne

end ContinuousAffineMap

namespace IsExposed

section Restrict

variable {𝕜 E : Type*} [TopologicalSpace 𝕜] [Semiring 𝕜] [Preorder 𝕜] [AddCommMonoid E]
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

variable {𝕜 E : Type*} [TopologicalSpace 𝕜] [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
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
    TauCeti.maximizers_eq_levelSet (f := l) hw ⟨w, hwA, rfl⟩⟩
  simpa [← h] using hw

end PositiveLevel

section Intersections

variable {𝕜 V : Type*} [TopologicalSpace 𝕜] [Semiring 𝕜] [Preorder 𝕜] [IsOrderedCancelAddMonoid 𝕜]
  [ContinuousAdd 𝕜] [AddCommMonoid V] [TopologicalSpace V] [Module 𝕜 V] {P Q F G : Set V}

/-- Intersections of exposed subsets are exposed in the intersection of their
ambient sets. This includes empty intersections and requires no convexity. -/
theorem inter_inter (hF : IsExposed 𝕜 P F) (hG : IsExposed 𝕜 Q G) :
    IsExposed 𝕜 (P ∩ Q) (F ∩ G) := by
  rintro ⟨w, hwF, hwG⟩
  obtain ⟨l₁, rfl⟩ := hF ⟨w, hwF⟩
  obtain ⟨l₂, rfl⟩ := hG ⟨w, hwG⟩
  refine ⟨l₁ + l₂, ?_⟩
  simp only [add_apply]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨⟨hxP, hxF⟩, ⟨hxQ, hxG⟩⟩
    exact ⟨⟨hxP, hxQ⟩, fun z hz => add_le_add (hxF z hz.1) (hxG z hz.2)⟩
  · rintro x ⟨⟨hxP, hxQ⟩, hx⟩
    refine ⟨⟨hxP, fun y hy => ?_⟩, hxQ, fun y hy => ?_⟩
    · exact le_of_add_le_add_right
        ((add_le_add (hwF.2 y hy) (hwG.2 x hxQ)).trans (hx w ⟨hwF.1, hwG.1⟩))
    · exact le_of_add_le_add_left
        ((add_le_add (hwF.2 x hxP) (hwG.2 y hy)).trans (hx w ⟨hwF.1, hwG.1⟩))

end Intersections

section AffineDimension

variable {𝕜 V : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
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

open Module in
/-- An exposed facet is maximal among proper exposed subsets of its parent.

Adapted from `Mei/Analysis/Convex/Exposed.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex. -/
theorem eq_of_subset_of_finrank_add_one {G : Set V} (hF : IsExposed 𝕜 P F)
    (hne : F.Nonempty)
    (hdim : finrank 𝕜 (vectorSpan 𝕜 F) + 1 = finrank 𝕜 (vectorSpan 𝕜 P))
    (hG : IsExposed 𝕜 P G) (hFG : F ⊆ G) (hproper : G ≠ P) : F = G := by
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 P) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 G) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 hG.subset)
  have hlt : finrank 𝕜 (vectorSpan 𝕜 G) < finrank 𝕜 (vectorSpan 𝕜 P) :=
    lt_of_le_of_ne (Submodule.finrank_mono (vectorSpan_mono 𝕜 hG.subset)) fun he =>
      hproper (hG.eq_of_finrank_vectorSpan_eq (hne.mono hFG) he)
  have hlow := Submodule.finrank_mono (vectorSpan_mono 𝕜 hFG)
  have hdimFG : finrank 𝕜 (vectorSpan 𝕜 F) = finrank 𝕜 (vectorSpan 𝕜 G) := by omega
  exact (hF.mono hG.subset hFG).eq_of_finrank_vectorSpan_eq hne hdimFG

open Set Module in
/-- Two distinct exposed faces of equal dimension intersect in a given nonempty facet of
the first whenever the second contains that facet. -/
theorem inter_eq_of_common_facet {G Q : Set V}
    (hF : IsExposed 𝕜 P F) (hG : IsExposed 𝕜 P G) (hQ : IsExposed 𝕜 F Q)
    (hne : Q.Nonempty) (hQG : Q ⊆ G) (hFG : F ≠ G)
    (hfd : finrank 𝕜 (vectorSpan 𝕜 F) = finrank 𝕜 (vectorSpan 𝕜 G))
    (hqd : finrank 𝕜 (vectorSpan 𝕜 Q) + 1 = finrank 𝕜 (vectorSpan 𝕜 F)) :
    F ∩ G = Q := by
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 G) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hI : IsExposed 𝕜 F (F ∩ G) := by
    rw [inter_comm]
    exact hG.inter_of_subset hF.subset
  have hproper : F ∩ G ≠ F := by
    intro he
    exact hFG ((hF.mono hG.subset (inter_eq_left.mp he)).eq_of_finrank_vectorSpan_eq
      (hne.mono hQ.subset) hfd)
  exact (hQ.eq_of_subset_of_finrank_add_one hne hqd hI (subset_inter hQ.subset hQG) hproper).symm

end AffineDimension

section IntrinsicInterior

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul 𝕜 V] {P F : Set V}

/-- If a supporting affine functional vanishes at a relative interior point of an exposed
facet and is nonconstant along the ambient set, its zero level cuts out that facet. -/
theorem eq_setOf_eq_zero_of_finrank_add_one (hF : IsExposed 𝕜 P F) {g : V →ᵃ[𝕜] 𝕜}
    (hd : Module.finrank 𝕜 (vectorSpan 𝕜 F) + 1 = Module.finrank 𝕜 (vectorSpan 𝕜 P))
    {p : V} (hp : p ∈ intrinsicInterior 𝕜 F) (hp₀ : g p = 0) (hg : ∀ x ∈ P, g x ≤ 0)
    (hne : ¬ vectorSpan 𝕜 P ≤ g.linear.ker) : F = {x ∈ P | g x = 0} := by
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 P) :=
    FiniteDimensional.of_finrank_pos (by omega)
  let G := {x ∈ P | g x = 0}
  have hsub : F ⊆ G := by
    intro x hx
    have hz := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -g)
      (fun y hy => by simpa using hg y (hF.subset hy)) hp (by simp [hp₀]) hx
    exact ⟨hF.subset hx, by simpa using hz⟩
  have hGP : G ⊆ P := fun _ hx => hx.1
  have hFG : IsExposed 𝕜 G F := by
    simpa only [Set.inter_eq_left.mpr hsub] using hF.inter_of_subset hGP
  have hker : vectorSpan 𝕜 G ≤ g.linear.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    simpa using (AffineMap.linear_eqOn_vectorSpan (g := AffineMap.const 𝕜 V 0)
      (s := G) (fun _ hx => hx.2)) hv
  have hspan := vectorSpan_mono 𝕜 hGP
  have hlt : vectorSpan 𝕜 G < vectorSpan 𝕜 P :=
    lt_of_le_of_ne hspan fun he => hne (he ▸ hker)
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 G) :=
    Submodule.finiteDimensional_of_le hspan
  have hle := Submodule.finrank_lt_finrank_of_lt hlt
  have hge := Submodule.finrank_mono (vectorSpan_mono 𝕜 hsub)
  exact hFG.eq_of_finrank_vectorSpan_eq ⟨p, intrinsicInterior_subset hp⟩ (by omega)

/-- An exposed subset meeting the intrinsic interior of its ambient set is the whole set.
Neither convexity nor finite dimensionality is required. -/
theorem eq_of_mem_intrinsicInterior (hF : IsExposed 𝕜 P F) {x : V} (hxF : x ∈ F)
    (hx : x ∈ intrinsicInterior 𝕜 P) : F = P := by
  exact hF.isExtreme.eq_of_mem_intrinsicInterior hxF hx

/-- Every proper exposed subset lies in the relative frontier of its ambient set. -/
theorem subset_intrinsicFrontier (hF : IsExposed 𝕜 P F) (hne : F ≠ P) :
    F ⊆ intrinsicFrontier 𝕜 P := by
  exact hF.isExtreme.subset_intrinsicFrontier hne

end IntrinsicInterior

section ContinuousAffineEquiv

variable {𝕜 V W : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [Preorder 𝕜] [IsOrderedAddMonoid 𝕜]
  [ContinuousConstVAdd 𝕜 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] {P F : Set V}

/-- Continuous affine equivalences preserve exposed subsets. -/
theorem image_continuousAffineEquiv (hF : IsExposed 𝕜 P F) (e : V ≃ᴬ[𝕜] W) :
    IsExposed 𝕜 (e '' P) (e '' F) := by
  intro hne
  obtain ⟨l, hl⟩ := hF hne.of_image
  let g : W →ᴬ[𝕜] 𝕜 := l.toContinuousAffineMap.comp e.symm.toContinuousAffineMap
  have heq : e '' F = {y ∈ e '' P | ∀ z ∈ e '' P, g z ≤ g y} := by
    ext y
    simp only [hl, g, Set.mem_image, Set.mem_ofPred_eq, ContinuousAffineMap.comp_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousAffineEquiv.coe_toContinuousAffineMap]
    constructor
    · rintro ⟨x, ⟨hxP, hxmax⟩, rfl⟩
      exact ⟨⟨x, hxP, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; simpa using hxmax z hz⟩
    · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
      exact ⟨x, ⟨hxP, fun z hz => by simpa using hmax (e z) ⟨z, hz, rfl⟩⟩, rfl⟩
  rw [heq] at hne ⊢
  exact g.isExposed_setOf_forall_le (e '' P) hne

end ContinuousAffineEquiv

section Projection

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
  [TopologicalSpace E] [Module 𝕜 E]

variable [TopologicalSpace 𝕜] [Preorder 𝕜]

/-- A function `f` with a continuous linear left inverse `g` on `K`
maps exposed subsets `F` of `K` to exposed subsets of its image. -/
theorem image_of_leftInvOn {W : Type*} [AddCommMonoid W] [TopologicalSpace W] [Module 𝕜 W]
    {K F : Set E} (hF : IsExposed 𝕜 K F) {f : E → W} {g : W →L[𝕜] E}
    (hgf : Set.LeftInvOn g f K) : IsExposed 𝕜 (f '' K) (f '' F) := by
  intro hne
  obtain ⟨l, hl⟩ := hF hne.of_image
  refine ⟨l.comp g, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxK, hxmax⟩ := hl ▸ hx
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hgf hz, hgf hxK]
    exact hxmax z hz
  · rintro ⟨⟨x, hxK, rfl⟩, hmax⟩
    refine ⟨x, ?_, rfl⟩
    rw [hl]
    refine ⟨hxK, fun z hz => ?_⟩
    simpa only [hgf hz, hgf hxK] using hmax (f z) ⟨z, hz, rfl⟩

/-- A continuous linear map `P` onto a submodule `S` containing `K` maps exposed subsets
of `K` to exposed subsets of its image when `P` fixes every point of `S`. -/
theorem image_of_proj {S : Submodule 𝕜 E} {P : E →L[𝕜] S} {K F : Set E}
    (hF : IsExposed 𝕜 K F)
    (hP : Function.LeftInverse P ((↑) : S → E)) (hKS : K ⊆ S) :
    IsExposed 𝕜 (P '' K) (P '' F) := by
  have hInv : Set.LeftInvOn S.subtypeL P (S : Set E) :=
    (Subtype.range_val (s := (S : Set E))) ▸ hP.rightInvOn_range
  exact hF.image_of_leftInvOn (g := S.subtypeL) (hInv.mono hKS)

/-- If the continuous linear map `P` fixes the points of the submodule `S` containing `K`,
the inclusion of `S` maps exposed subsets `G` of `P '' K` to exposed subsets of `K`. -/
theorem coe_image_of_proj {S : Submodule 𝕜 E} {P : E →L[𝕜] S} {K : Set E}
    {G : Set S} (hG : IsExposed 𝕜 (P '' K) G)
    (hP : Function.LeftInverse P ((↑) : S → E)) (hKS : K ⊆ S) :
    IsExposed 𝕜 K ((↑) '' G : Set E) := by
  have hInv : Set.LeftInvOn S.subtypeL P (S : Set E) :=
    (Subtype.range_val (s := (S : Set E))) ▸ hP.rightInvOn_range
  have himage := hG.image_of_leftInvOn (f := S.subtypeL) (g := P) (hP.leftInvOn _)
  rw [(hInv.mono hKS).image_image' (fun _ hx => hx)] at himage
  exact himage

end Projection

section Compact

variable {𝕜 E : Type*} [Semiring 𝕜] [Preorder 𝕜] [TopologicalSpace 𝕜]
  [ClosedIciTopology 𝕜] [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]

/-- An exposed subset `F` of a compact set `K` is compact when principal upper sets in the
scalar space are closed. -/
theorem isCompact_of_isCompact {K F : Set E} (hF : IsExposed 𝕜 K F) (hK : IsCompact K) :
    IsCompact F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact isCompact_empty
  obtain ⟨l, hl⟩ := hF hne
  have hc : IsClosed (⋂ z : K, l ⁻¹' Set.Ici (l z)) :=
    isClosed_iInter fun _ => isClosed_Ici.preimage l.continuous
  have heq : F = K ∩ ⋂ z : K, l ⁻¹' Set.Ici (l z) := by
    rw [hl]
    ext y
    simp
  rw [heq]
  exact hK.inter_right hc

end Compact

end IsExposed

namespace ContinuousLinearMap

section ExposedSet

variable {𝕜 V : Type*} [Ring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V] {P : Set V}

/-- Given one maximizer, the exposed set consists of the points with the same functional value. -/
theorem mem_toExposed_iff_of_mem (l : V →L[𝕜] 𝕜) {x y : V} (hy : y ∈ l.toExposed P) :
    x ∈ l.toExposed P ↔ x ∈ P ∧ l x = l y := by
  rw [toExposed, TauCeti.maximizers_eq_levelSet (f := l) hy.2 ⟨y, hy.1, rfl⟩,
    Set.mem_ofPred_eq]

/-- The functional is strictly smaller away from the exposed set. -/
theorem apply_lt_of_notMem_toExposed (l : V →L[𝕜] 𝕜) {x y : V} (hx : x ∈ P)
    (hxF : x ∉ l.toExposed P) (hy : y ∈ l.toExposed P) : l x < l y :=
  lt_of_le_of_ne (hy.2 x hx) fun hxy => hxF ((l.mem_toExposed_iff_of_mem hy).mpr ⟨hx, hxy⟩)

end ExposedSet

section Direction

variable {𝕜 V : Type*} [Ring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {P : Set V}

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

/-- Along a line on which the exposing functional decreases, contact with the exposed
set occurs at the least parameter where the line meets the parent set. -/
theorem isLeast_of_lineMap_mem_toExposed {𝕜 V : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (l : V →L[𝕜] 𝕜) {P : Set V} {x y : V} {t : 𝕜}
    (hp : AffineMap.lineMap x y t ∈ l.toExposed P)
    (hslope : l (y - x) < 0) :
    IsLeast (AffineMap.lineMap x y ⁻¹' P) t := by
  refine ⟨hp.1, fun s hs => ?_⟩
  have hle := hp.2 _ hs
  simp only [AffineMap.lineMap_apply_module', map_add, map_smul, smul_eq_mul] at hle
  exact le_of_not_gt fun hst => (mul_lt_mul_of_neg_right hst hslope).not_ge
    (le_of_add_le_add_right hle)

section Segment

variable {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [ContinuousNeg 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- An endpoint `y` of a segment `[x, y]` is an exposed point of it as soon as some continuous
linear functional separates `x` from `y`. -/
theorem isExposed_segment_singleton_right {x y : E} (l : StrongDual 𝕜 E) (h : l x ≠ l y) :
    IsExposed 𝕜 (segment 𝕜 x y) {y} := by
  have hof_lt (m : StrongDual 𝕜 E) (hm : m x < m y) : IsExposed 𝕜 (segment 𝕜 x y) {y} := by
    rintro -
    refine ⟨m, Set.Subset.antisymm (Set.singleton_subset_iff.2 ⟨right_mem_segment 𝕜 x y, ?_⟩) ?_⟩
    · rintro _ ⟨a, b, ha, _, hab, rfl⟩
      calc m (a • x + b • y) = a * m x + b * m y := by simp
        _ ≤ a * m y + b * m y := by gcongr
        _ = m y := by rw [← add_mul, hab, one_mul]
    · rintro _ ⟨⟨a, b, ha, _, hab, rfl⟩, hmax⟩
      have ha0 : a = 0 := by
        by_contra ha0
        have hlt : m (a • x + b • y) < m y := calc
          m (a • x + b • y) = a * m x + b * m y := by simp
          _ < a * m y + b * m y :=
            add_lt_add_left (mul_lt_mul_of_pos_left hm (ha.lt_of_ne' ha0)) _
          _ = m y := by rw [← add_mul, hab, one_mul]
        exact hlt.not_ge (hmax y (right_mem_segment 𝕜 x y))
      rw [ha0, zero_add] at hab
      simp [ha0, hab]
  rcases h.lt_or_gt with hlt | hgt
  · exact hof_lt l hlt
  · -- The strong dual’s `Neg` instance assumes `IsTopologicalAddGroup 𝕜`.
    refine hof_lt ⟨-l.toLinearMap, ?_⟩ ?_
    · rw [LinearMap.toFun_eq_coe, LinearMap.coe_neg, ContinuousLinearMap.coe_coe]
      exact l.continuous.neg
    · simpa only [ContinuousLinearMap.coe_mk', LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
        neg_lt_neg_iff] using hgt

end Segment

/-- Subtracting a multiple of a height constant on `P` preserves the maximizers on `P`. -/
theorem toExposed_sub_smul_of_eq {𝕜 V : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] (l f : StrongDual 𝕜 V) (P : Set V) (a : 𝕜) {c : 𝕜}
    (hf : ∀ x ∈ P, f x = c) : (l - a • f).toExposed P = l.toExposed P := by
  ext x
  by_cases hx : x ∈ P
  · simp only [toExposed, Set.mem_ofPred_eq, hx, true_and, sub_apply, smul_apply]
    exact forall₂_congr fun y hy => by rw [hf x hx, hf y hy, sub_le_sub_iff_right]
  · simp [toExposed, hx]

end ContinuousLinearMap

namespace IsExposed

section AffineSpan

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {A F : Set E}

/-- An exposed subset is the intersection of the ambient set with its affine hull. -/
theorem eq_inter_affineSpan (hF : IsExposed 𝕜 A F) : F = A ∩ affineSpan 𝕜 F := by
  refine Set.Subset.antisymm (fun x hx => ⟨hF.subset hx, subset_affineSpan 𝕜 F hx⟩) ?_
  intro x hx
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [AffineSubspace.span_empty, AffineSubspace.bot_coe] at hx
  obtain ⟨l, hFl⟩ := hF hne
  obtain ⟨y, hy⟩ := hne
  have hly : l (x -ᵥ y) = 0 :=
    l.direction_affineSpan_le_ker_of_eq_toExposed hFl
      (AffineSubspace.vsub_mem_direction hx.2 (subset_affineSpan 𝕜 F hy))
  have hxy : l x = l y := sub_eq_zero.mp (by simpa [vsub_eq_sub] using hly)
  rw [hFl] at hy ⊢
  exact (l.mem_toExposed_iff_of_mem hy).2 ⟨hx.1, hxy⟩

end AffineSpan

end IsExposed
