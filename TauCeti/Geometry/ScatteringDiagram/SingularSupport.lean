/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Singular support of wall families

The singular support of a family of walls in a real normed space is the union of the relative
boundaries of the walls and of the pairwise intersections of walls whose affine spans have
different directions. The walls containing a point off the singular support share a common affine
span and contain the point in their relative interiors.

For a finite family of codimension-one polyhedra the singular support is covered by finitely many
affine subspaces of codimension at least two, which is what lets a generic path avoid it. Unbounded
walls, lineality and coincident or parallel supporting hyperplanes are allowed. Finitely many
closed walls in finite dimension have closed singular support. Continuous affine equivalences
transport singular support, together with a bijection of wall indices.

## Main definitions

* `TauCeti.singularSupport`: the singular support of a family of walls.

## Main results

* `TauCeti.isClosed_singularSupport`: finitely many closed walls have closed singular support.
* `TauCeti.exists_finite_singularSupport_cover`: the singular support of finitely many
  codimension-one polyhedra is covered by finitely many affine subspaces of codimension at
  least two.
* `ContinuousAffineEquiv.singularSupport_image`: singular support is transported by continuous
  affine equivalences.

## Attribution

Adapted from `Mei/Geometry/Convex/Polyhedron/SingularSupport.lean` in Mei at commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca`. Original copyright and author credit are retained.

Source: https://github.com/yuma-mizuno-lean/Mei/blob/3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca/Mei/Geometry/Convex/Polyhedron/SingularSupport.lean
-/

public section

open Set

namespace TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The singular support of a family of walls: the union of their relative boundaries and of the
intersections of members whose affine spans have different directions. -/
def singularSupport (W : ι → Set V) : Set V :=
  (⋃ i, intrinsicFrontier ℝ (W i)) ∪
    ⋃ i, ⋃ j ∈ {j | (affineSpan ℝ (W i)).direction ≠ (affineSpan ℝ (W j)).direction},
      W i ∩ W j

/-- Singular points lie on a relative boundary or on two members with
different affine supporting directions. -/
@[simp]
theorem mem_singularSupport {W : ι → Set V} {x : V} :
    x ∈ singularSupport W ↔ (∃ i, x ∈ intrinsicFrontier ℝ (W i)) ∨
      ∃ i j, (affineSpan ℝ (W i)).direction ≠ (affineSpan ℝ (W j)).direction ∧
        x ∈ W i ∧ x ∈ W j := by
  simp only [singularSupport, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_inter_iff, exists_prop]

section Closure

variable [FiniteDimensional ℝ V]

/-- Taking the closure of a set preserves its affine span in finite dimension. -/
theorem affineSpan_closure (s : Set V) : affineSpan ℝ (closure s) = affineSpan ℝ s := by
  rw [← intrinsicClosure_eq_closure ℝ s, affineSpan_intrinsicClosure]

/-- Away from singular support, closing a wall does not change membership. -/
theorem mem_closure_iff_of_notMem_singularSupport {W : ι → Set V} {z : V}
    (hz : z ∉ singularSupport W) (i : ι) : z ∈ closure (W i) ↔ z ∈ W i := by
  refine ⟨fun h => ?_, fun h => subset_closure h⟩
  have hfr : z ∉ intrinsicFrontier ℝ (W i) :=
    fun hf => hz (mem_singularSupport.mpr (Or.inl ⟨i, hf⟩))
  rw [← closure_sdiff_intrinsicInterior] at hfr
  exact intrinsicInterior_subset (𝕜 := ℝ) (by_contra fun hi => hfr ⟨h, hi⟩)

/-- Closing all walls does not enlarge the singular support. -/
theorem singularSupport_closure_subset (W : ι → Set V) :
    singularSupport (fun i => closure (W i)) ⊆ singularSupport W := by
  intro z hs
  by_contra hz
  have hmem := mem_closure_iff_of_notMem_singularSupport hz
  rcases mem_singularSupport.mp hs with ⟨i, hfr⟩ | ⟨i, j, hdir, hi, hj⟩
  · rw [← closure_sdiff_intrinsicInterior, closure_closure] at hfr
    apply hz
    refine mem_singularSupport.mpr (Or.inl ⟨i, ?_⟩)
    rw [← closure_sdiff_intrinsicInterior]
    exact ⟨hfr.1, fun hi => hfr.2 (intrinsicInterior_mono_of_affineSpan_eq subset_closure
      (affineSpan_closure (W i)).symm hi)⟩
  · rw [affineSpan_closure, affineSpan_closure] at hdir
    exact hz (mem_singularSupport.mpr
      (Or.inr ⟨i, j, hdir, (hmem i).mp hi, (hmem j).mp hj⟩))

end Closure

/-- Members through a point outside singular support have the same affine span. -/
theorem affineSpan_eq_of_notMem_singularSupport {W : ι → Set V} {i j : ι} {x : V}
    (hx : x ∉ singularSupport W) (hi : x ∈ W i) (hj : x ∈ W j) :
    affineSpan ℝ (W i) = affineSpan ℝ (W j) := by
  apply AffineSubspace.ext_of_direction_eq _
    ⟨x, subset_affineSpan ℝ _ hi, subset_affineSpan ℝ _ hj⟩
  by_contra hne
  exact hx (mem_singularSupport.mpr (Or.inr ⟨i, j, hne, hi, hj⟩))

/-- A point of a family member outside singular support lies in its relative interior. -/
theorem mem_intrinsicInterior_of_notMem_singularSupport {W : ι → Set V} {i : ι} {x : V}
    (hxi : x ∈ W i) (hx : x ∉ singularSupport W) :
    x ∈ intrinsicInterior ℝ (W i) := by
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  exact ⟨subset_intrinsicClosure hxi, fun hf => hx (mem_singularSupport.mpr (Or.inl ⟨i, hf⟩))⟩

/-- For closed walls, singular support is contained in their union.
Thus points off all walls are outside the singular support. -/
theorem singularSupport_subset_iUnion (W : ι → Set V) (hclosed : ∀ i, IsClosed (W i)) :
    singularSupport W ⊆ ⋃ i, W i := by
  intro x hx
  rcases mem_singularSupport.mp hx with ⟨i, hxi⟩ | ⟨i, j, _, hxi, _⟩
  · exact Set.mem_iUnion.mpr ⟨i, intrinsicFrontier_subset (hclosed i) hxi⟩
  · exact Set.mem_iUnion.mpr ⟨i, hxi⟩

/-- A point off every member of a closed wall family avoids its singular support. -/
theorem notMem_singularSupport_of_forall_notMem {W : ι → Set V} {x : V}
    (hclosed : ∀ i, IsClosed (W i)) (hx : ∀ i, x ∉ W i) : x ∉ singularSupport W := by
  intro hs
  obtain ⟨i, hi⟩ := mem_iUnion.mp (singularSupport_subset_iUnion W hclosed hs)
  exact hx i hi

/-- Restricting or reindexing a wall family introduces no new singular points. -/
theorem singularSupport_comp_subset {κ : Type*} (W : ι → Set V) (f : κ → ι) :
    singularSupport (W ∘ f) ⊆ singularSupport W := by
  intro x hx
  rcases mem_singularSupport.mp hx with ⟨j, hj⟩ | ⟨j, k, hne, hj, hk⟩
  · exact mem_singularSupport.mpr (Or.inl ⟨f j, hj⟩)
  · exact mem_singularSupport.mpr (Or.inr ⟨f j, f k, hne, hj, hk⟩)

variable {κ : Type*} {W : ι → Set V} {W' : κ → Set V} in
/-- Covering each closed wall by pieces of the same affine span can only enlarge the
singular support.

Adapted from `Mei/Geometry/Convex/Polyhedron/SingularSupport.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0, Mei contributors). -/
theorem singularSupport_subset_of_wall_cover
    (hclosed : ∀ j, IsClosed (W j))
    (hcover : ∀ j x, x ∈ W j → ∃ a, x ∈ W' a ∧ W' a ⊆ W j ∧
      affineSpan ℝ (W' a) = affineSpan ℝ (W j)) :
    singularSupport W ⊆ singularSupport W' := by
  intro x hx
  by_contra hregular
  rcases mem_singularSupport.mp hx with ⟨j, hxj⟩ | ⟨j, l, hne, hxj, hxl⟩
  · obtain ⟨a, hxa, hsub, hspan⟩ := hcover j x (intrinsicFrontier_subset (hclosed j) hxj)
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxj
    exact hxj.2 (intrinsicInterior_mono_of_affineSpan_eq hsub hspan
      (mem_intrinsicInterior_of_notMem_singularSupport hxa hregular))
  · obtain ⟨a, hxa, -, hspan⟩ := hcover j x hxj
    obtain ⟨b, hxb, -, hspan'⟩ := hcover l x hxl
    exact hregular (mem_singularSupport.mpr (Or.inr ⟨a, b, by rwa [hspan, hspan'], hxa, hxb⟩))

/-- Inside a region, the singular support is determined by the closed walls that meet it. -/
theorem sdiff_singularSupport_subtype (W : ι → Set V) (U : Set V)
    (hclosed : ∀ i, IsClosed (W i)) :
    U \ singularSupport (fun i : {i | (W i ∩ U).Nonempty} => W i) =
      U \ singularSupport W := by
  have hindex {x : V} (hx : x ∈ U) (i : ι) (hxi : x ∈ W i) :
      i ∈ {j | (W j ∩ U).Nonempty} := ⟨x, hxi, hx⟩
  ext x
  refine ⟨fun ⟨hx, hreg⟩ => ⟨hx, ?_⟩, fun ⟨hx, hreg⟩ => ⟨hx, fun hs =>
    hreg (singularSupport_comp_subset W Subtype.val hs)⟩⟩
  intro hs
  apply hreg
  rw [mem_singularSupport] at hs ⊢
  rcases hs with ⟨i, hi⟩ | ⟨i, j, hne, hi, hj⟩
  · exact Or.inl ⟨⟨i, hindex hx i (intrinsicFrontier_subset (hclosed i) hi)⟩, hi⟩
  · exact Or.inr ⟨⟨i, hindex hx i hi⟩, ⟨j, hindex hx j hj⟩, hne, hi, hj⟩

/-- The singular support of finitely many closed walls is closed in finite
dimension. No polyhedral or codimension hypothesis is needed. -/
theorem isClosed_singularSupport [FiniteDimensional ℝ V] [Finite ι]
    (W : ι → Set V) (hclosed : ∀ i, IsClosed (W i)) :
    IsClosed (singularSupport W) := by
  unfold singularSupport
  exact (isClosed_iUnion_of_finite fun i =>
    isClosed_intrinsicFrontier (affineSpan ℝ (W i)).isClosed_of_finiteDimensional).union
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => (hclosed i).inter (hclosed j))

/-- A regular point has a ball disjoint from the singular support and every wall
that does not contain the point. -/
theorem exists_ball_subset_compl_singularSupport_and_walls [FiniteDimensional ℝ V] [Finite ι]
    {W : ι → Set V} (hclosed : ∀ i, IsClosed (W i)) {p : V} (hp : p ∉ singularSupport W) :
    ∃ r > 0, Metric.ball p r ⊆ (singularSupport W)ᶜ ∧
      ∀ i, p ∉ W i → Metric.ball p r ⊆ (W i)ᶜ := by
  have hregular := (isClosed_singularSupport W hclosed).isOpen_compl.mem_nhds hp
  have hwalls := (locallyFinite_of_finite W).iInter_compl_mem_nhds hclosed p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hregular hwalls)
  refine ⟨r, hr, fun _ hx => (hball hx).1, ?_⟩
  intro i hi x hx
  exact Set.mem_iInter₂.mp (hball hx).2 i hi

/-- The singular support of finitely many codimension-one polyhedra has a
finite affine cover of codimension at least two. The cover is obtained from
their boundary covers and intersections of their supporting affine subspaces. -/
theorem exists_finite_singularSupport_cover [FiniteDimensional ℝ V] [Finite ι]
    (W : ι → Set V) (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    ∃ S : Finset (AffineSubspace ℝ V),
      singularSupport W ⊆ ⋃ A ∈ S, (A : Set V) ∧
      ∀ A ∈ S, Module.finrank ℝ A.direction + 1 < Module.finrank ℝ V := by
  classical
  let := Fintype.ofFinite ι
  choose S hcover hS using
    fun i => (hpoly i).exists_finite_intrinsicFrontier_cover_codim_two (hdim i)
  let B := Finset.univ.biUnion S
  let pairs := (Finset.univ : Finset (ι × ι)).filter (fun p =>
    (affineSpan ℝ (W p.1)).direction ≠ (affineSpan ℝ (W p.2)).direction)
  let T := pairs.image (fun p => affineSpan ℝ (W p.1) ⊓ affineSpan ℝ (W p.2))
  refine ⟨B ∪ T, ?_, ?_⟩
  · intro x hx
    rcases mem_singularSupport.mp hx with ⟨i, hxi⟩ | ⟨i, j, hne, hxi, hxj⟩
    · obtain ⟨A, hAi, hxA⟩ := Set.mem_iUnion₂.mp (hcover i hxi)
      apply Set.mem_iUnion₂.mpr
      refine ⟨A, Finset.mem_union_left _ ?_, hxA⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hAi⟩
    · apply Set.mem_iUnion₂.mpr
      refine ⟨affineSpan ℝ (W i) ⊓ affineSpan ℝ (W j), Finset.mem_union_right _ ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
      · exact ⟨subset_affineSpan ℝ (W i) hxi, subset_affineSpan ℝ (W j) hxj⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨i, _, hAi⟩ := Finset.mem_biUnion.mp hA
      exact hS i A hAi
    · obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hA
      have hne := (Finset.mem_filter.mp hp).2
      exact (affineSpan ℝ (W i)).finrank_direction_inf_add_one_lt
        (affineSpan ℝ (W j)) (hdim i) (hdim j) hne

/-- The singular support of countably many codimension-one polyhedra has a countable
cover by affine subspaces of codimension at least two. No local finiteness is needed. -/
theorem exists_countable_singularSupport_cover [Countable ι]
    (W : ι → Set V) (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    ∃ S : Set (AffineSubspace ℝ V), S.Countable ∧
      singularSupport W ⊆ ⋃ A ∈ S, (A : Set V) ∧
      ∀ A ∈ S, Module.finrank ℝ A.direction + 1 < Module.finrank ℝ V := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, Set.countable_empty, by simp [singularSupport], by simp⟩
  let : FiniteDimensional ℝ V := .of_finrank_pos (by
    have := hdim (Classical.arbitrary ι)
    omega)
  -- Every singular point is already singular for a two-member subfamily.
  let pair (p : ι × ι) : Bool → Set V := fun b => W (if b then p.1 else p.2)
  choose S hcover hS using fun p : ι × ι =>
    exists_finite_singularSupport_cover (pair p)
      (fun b => hpoly (if b then p.1 else p.2))
      (fun b => hdim (if b then p.1 else p.2))
  refine ⟨⋃ p, (S p : Set (AffineSubspace ℝ V)),
    Set.countable_iUnion (fun p => (S p).countable_toSet), ?_, ?_⟩
  · intro x hx
    have hp : ∃ p, x ∈ singularSupport (pair p) := by
      rcases mem_singularSupport.mp hx with ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩
      · exact ⟨(i, i), mem_singularSupport.mpr (Or.inl ⟨true, hi⟩)⟩
      · exact ⟨(i, j), mem_singularSupport.mpr (Or.inr ⟨true, false, hij, hi, hj⟩)⟩
    obtain ⟨p, hp⟩ := hp
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hcover p hp)
    exact Set.mem_iUnion₂.mpr ⟨A, Set.mem_iUnion.mpr ⟨p, hA⟩, hxA⟩
  · intro A hA
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hA
    exact hS p A hp

end TauCeti

namespace ContinuousAffineEquiv

open TauCeti

variable {V V' ι ι' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] {W : ι → Set V} {W' : ι' → Set V'}

/-- Transporting walls along a continuous affine equivalence, with a bijective reindexing of the
walls, transports their singular support. -/
theorem singularSupport_image (e : V ≃ᴬ[ℝ] V') (r : ι ≃ ι')
    (hW : ∀ j, W' (r j) = e '' W j) : singularSupport W' = e '' singularSupport W := by
  have hd (j : ι) : (affineSpan ℝ (W' (r j))).direction =
      ((affineSpan ℝ (W j)).direction).map e.toAffineEquiv.linear.toLinearMap := by
    rw [hW]
    have h := (affineSpan ℝ (W j)).map_direction e.toAffineEquiv.toAffineMap
    rw [AffineSubspace.map_span] at h
    -- the two coercions of `e` to a function agree by definition
    exact h
  have hdir (j k : ι) :
      (affineSpan ℝ (W' (r j))).direction = (affineSpan ℝ (W' (r k))).direction ↔
        (affineSpan ℝ (W j)).direction = (affineSpan ℝ (W k)).direction := by
    rw [hd, hd]
    exact Submodule.map_injective_of_injective e.toAffineEquiv.linear.injective |>.eq_iff
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image, mem_singularSupport, mem_singularSupport]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, k, hne, hj, hk⟩)
    · obtain ⟨j, rfl⟩ := r.surjective j
      rw [hW, e.intrinsicFrontier_image, e.injective.mem_set_image] at hj
      exact Or.inl ⟨j, hj⟩
    · obtain ⟨j, rfl⟩ := r.surjective j
      obtain ⟨k, rfl⟩ := r.surjective k
      exact Or.inr ⟨j, k, fun h => hne ((hdir j k).mpr h),
        (e.injective.mem_set_image).mp (hW j ▸ hj),
        (e.injective.mem_set_image).mp (hW k ▸ hk)⟩
  · rintro (⟨j, hj⟩ | ⟨j, k, hne, hj, hk⟩)
    · exact Or.inl ⟨r j, by rw [hW, e.intrinsicFrontier_image]; exact mem_image_of_mem e hj⟩
    · exact Or.inr ⟨r j, r k, fun h => hne ((hdir j k).mp h),
        by rw [hW]; exact mem_image_of_mem e hj,
        by rw [hW]; exact mem_image_of_mem e hk⟩

end ContinuousAffineEquiv
