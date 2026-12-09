/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Analysis.Convex.Polyhedron.Escape
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Topology

/-!
# Trivial transport for walls escaping in a common direction

Suppose a vector is parallel to each wall with nonidentity label and lies outside
its recession cone. Off-wall endpoints can be joined by an admissible polygonal
path with trivial product. The connecting path goes far in the common direction
to pass beyond the supports. Each step can be made admissible for the full wall
family inside an open convex neighborhood that misses the nonidentity walls.

For consistent transport the original path has the same product. The argument
applies separately to homomorphic images of the labels, so the common direction
may depend on the component. This is the vanishing argument used for uniqueness
of outgoing completions in Travis Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, Theorem 2.6
([arXiv:1503.06183](https://arxiv.org/abs/1503.06183)).

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Escape.lean` and
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Outgoing.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open Set Filter Metric TauCeti.WallComplement

namespace TauCeti.AdmissiblePLPath

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Group G]
  {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {label : ι → G}
  {hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j)}

private theorem segment_product_eq_one {x y : WallComplement W} (e : x ⟶ y)
    (hseg : ∀ p ∈ segment ℝ x.val y.val, ∀ i, label i ≠ 1 → p ∉ W i) :
    segmentPathProduct ν label hcomm e = 1 := by
  rw [segmentPathProduct_def]
  apply List.prod_eq_one
  intro g hg
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hg
  rw [crossingEventProduct_eq_crossingWalls]
  refine Finset.noncommProd_induction _ _ _ (· = 1) (by simp_all) rfl fun i hi => ?_
  obtain ⟨ht, hti⟩ := mem_crossings x y i t |>.mp (mem_crossingWalls x y t i |>.mp hi)
  have he : label i = 1 := by
    by_contra hne
    exact hseg _ (lineMap_mem_segment ℝ x.val y.val ht) i hne hti
  simp [he]

private theorem exists_product_eq_one_of_segment_subset
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {U : Set V} (hU : IsOpen U) (havoid : ∀ p ∈ U, ∀ i, label i ≠ 1 → p ∉ W i)
    {x y : WallComplement W} (hseg : segment ℝ x.val y.val ⊆ U) :
    ∃ p : AdmissiblePLPath x y, p.wallPathProduct ν label hcomm = 1 := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_segment ℝ x.val y.val).exists_thickening_subset_open hU hseg
  have hsub := self_subset_thickening hε (segment ℝ x.val y.val)
  have hx := hsub (left_mem_segment ℝ x.val y.val)
  have hy := hsub (right_mem_segment ℝ x.val y.val)
  obtain ⟨z, hz, hzoff, htrans, hreg⟩ :=
    exists_mem_open_two_transverse_lineMaps W hpoly hdim x.notMem y.notMem
      isOpen_thickening ⟨x.val, hx⟩
  let w : WallComplement W := ⟨z, hzoff⟩
  let e : x ⟶ w := ⟨⟨fun i _ => (htrans i).1, fun t _ => (hreg t).1⟩⟩
  have hyw : AdmissibleSegment y w := ⟨fun i _ => (htrans i).2, fun t _ => (hreg t).2⟩
  let f : w ⟶ y := ⟨hyw.symm⟩
  have hconv := (convex_segment (𝕜 := ℝ) x.val y.val).thickening ε
  have he : segmentPathProduct ν label hcomm e = 1 :=
    segment_product_eq_one e fun p hp => havoid p (hthick (hconv.segment_subset hx hz hp))
  have hf : segmentPathProduct ν label hcomm f = 1 :=
    segment_product_eq_one f fun p hp => havoid p (hthick (hconv.segment_subset hz hy hp))
  exact ⟨e.toPath.comp f.toPath, by simp [he, hf]⟩

private theorem exists_far_translate (hpoly : ∀ i, IsConvexPolyhedron (W i))
    {a b v : V} (ha : ∀ i, a ∉ affineSpan ℝ (W i)) (hb : ∀ i, b ∉ affineSpan ℝ (W i))
    (hrec : ∀ i, label i ≠ 1 → v ∉ recessionCone ℝ (W i)) :
    ∃ t : ℝ, (∀ p ∈ segment ℝ a b, ∀ i, label i ≠ 1 → p + t • v ∉ W i) ∧
      (∀ i, a + t • v ∉ affineSpan ℝ (W i)) ∧ (∀ i, b + t • v ∉ affineSpan ℝ (W i)) := by
  -- For each endpoint and supporting hyperplane there is at most one bad parameter.
  have ends {p : V} (hp : ∀ i, p ∉ affineSpan ℝ (W i)) :
      ∀ᶠ t : ℝ in atTop, ∀ i, p + t • v ∉ affineSpan ℝ (W i) := by
    apply eventually_all.mpr
    intro i
    have hs := (affineSpan ℝ (W i)).subsingleton_preimage_of_notMem
      (AffineMap.lineMap p (v +ᵥ p)) (t₀ := 0)
      (by simpa only [AffineMap.lineMap_apply_zero] using hp i)
    filter_upwards [atTop_le_cofinite hs.finite.eventually_cofinite_notMem] with t ht
    have hline : AffineMap.lineMap p (v +ᵥ p) t = p + t • v := by
      rw [AffineMap.lineMap_vadd_apply, vadd_eq_add, add_comm]
    exact fun h => ht (by simpa only [Set.mem_preimage, AffineSubspace.mem_coe, hline] using h)
  have he := eventually_all.mpr fun i : {i // label i ≠ 1} =>
    (hpoly i).eventually_forall_notMem_add_smul (hrec i i.property) (isCompact_segment ℝ a b)
  have hfar : ∀ᶠ t : ℝ in atTop, ∀ p ∈ segment ℝ a b, ∀ i, label i ≠ 1 → p + t • v ∉ W i :=
    he.mono fun t ht p hp i hi => ht ⟨i, hi⟩ p hp
  exact (hfar.and ((ends ha).and (ends hb))).exists

/-- If every nonidentity wall is parallel to a common direction outside its recession cone,
any two off-wall endpoints admit a path with identity transport. Identity walls can still
constrain the admissible paths. -/
theorem exists_wallPathProduct_eq_one_of_notMem_recessionCone
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {v : V} (hpar : ∀ i, label i ≠ 1 → v ∈ (affineSpan ℝ (W i)).direction)
    (hrec : ∀ i, label i ≠ 1 → v ∉ recessionCone ℝ (W i)) (x y : WallComplement W) :
    ∃ q : AdmissiblePLPath x y, q.wallPathProduct ν label hcomm = 1 := by
  let U : Set V := ⋂ i : {i // label i ≠ 1}, (W i)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => (hpoly i).isClosed.isOpen_compl
  have hU_iff (p : V) : p ∈ U ↔ ∀ i, label i ≠ 1 → p ∉ W i := by
    simp [U, Subtype.forall]
  have connect {a b : WallComplement W} (hab : segment ℝ a.val b.val ⊆ U) :
      ∃ q : AdmissiblePLPath a b, q.wallPathProduct ν label hcomm = 1 :=
    exists_product_eq_one_of_segment_subset hpoly hdim hU (fun p => (hU_iff p).mp) hab
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact connect fun p _ => (hU_iff p).mpr fun i => isEmptyElim i
  let : FiniteDimensional ℝ V := .of_finrank_pos (by have := hdim (Classical.arbitrary ι); omega)
  have hA i := (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)
  have near (p : WallComplement W) :
      ∃ z, (∀ i, z ∉ affineSpan ℝ (W i)) ∧ segment ℝ p.val z ⊆ U := by
    have hp := (hU_iff p.val).mpr fun i _ => p.notMem i
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p.val hp
    obtain ⟨z, hz, hzA⟩ := AffineSubspace.exists_dist_lt_genericLocus _ hA p.val hε
    exact ⟨z, hzA, ((convex_ball _ _).segment_subset (mem_ball_self hε) hz).trans hball⟩
  -- Move just off the supporting hyperplanes, then translate the middle segment.
  obtain ⟨a, ha, hxa⟩ := near x
  obtain ⟨b, hb, hyb⟩ := near y
  obtain ⟨t, hab, hat, hbt⟩ := exists_far_translate hpoly ha hb hrec
  let a₀ : WallComplement W := ⟨a, fun i h => ha i (subset_affineSpan ℝ _ h)⟩
  let b₀ : WallComplement W := ⟨b, fun i h => hb i (subset_affineSpan ℝ _ h)⟩
  let a₁ : WallComplement W := ⟨a + t • v, fun i h => hat i (subset_affineSpan ℝ _ h)⟩
  let b₁ : WallComplement W := ⟨b + t • v, fun i h => hbt i (subset_affineSpan ℝ _ h)⟩
  have side {p : V} (hp : ∀ i, p ∉ affineSpan ℝ (W i)) : segment ℝ p (p + t • v) ⊆ U := by
    rw [segment_eq_image_lineMap]
    rintro z ⟨s, -, rfl⟩
    refine (hU_iff _).mpr fun i hi hz => hp i ?_
    have hdir := (affineSpan ℝ (W i)).direction.smul_mem (s * t) (hpar i hi)
    apply (AffineSubspace.vadd_mem_iff_mem_of_mem_direction hdir).mp
    have hz' := subset_affineSpan ℝ _ hz
    rw [add_comm p, ← vadd_eq_add, AffineMap.lineMap_vadd_apply, smul_smul] at hz'
    exact hz'
  -- Each of the five segments admits a detour inside the open set `U`.
  obtain ⟨p₁, hp₁⟩ := connect (a := x) (b := a₀) hxa
  obtain ⟨p₂, hp₂⟩ := connect (a := a₀) (b := a₁) (side ha)
  have hacross : segment ℝ (a + t • v) (b + t • v) ⊆ U := by
    rw [add_comm a, add_comm b, ← segment_translate_image]
    refine image_subset_iff.mpr fun p hp => ?_
    have h := (hU_iff _).mpr (hab p hp)
    simpa only [Set.mem_preimage, add_comm] using h
  obtain ⟨p₃, hp₃⟩ := connect (a := a₁) (b := b₁) hacross
  obtain ⟨p₄, hp₄⟩ := connect (a := b₁) (b := b₀) (by rw [segment_symm]; exact side hb)
  obtain ⟨p₅, hp₅⟩ := connect (a := b₀) (b := y) (by rw [segment_symm]; exact hyb)
  exact ⟨(((p₁.comp p₂).comp p₃).comp p₄).comp p₅, by simp [hp₁, hp₂, hp₃, hp₄, hp₅]⟩

end TauCeti.AdmissiblePLPath

namespace TauCeti.WallComplement.IsConsistent

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Group G]
  {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {label : ι → G}
  {hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j)}
  (hcons : IsConsistent ν label hcomm)
  (hpoly : ∀ i, IsConvexPolyhedron (W i))
  (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)

include hcons hpoly hdim

/-- Consistent transport is trivial when every nonidentity wall is parallel to a common
direction outside its recession cone. -/
theorem wallPathProduct_eq_one_of_notMem_recessionCone {v : V}
    (hpar : ∀ i, label i ≠ 1 → v ∈ (affineSpan ℝ (W i)).direction)
    (hrec : ∀ i, label i ≠ 1 → v ∉ recessionCone ℝ (W i))
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm = 1 := by
  obtain ⟨q, hq⟩ := AdmissiblePLPath.exists_wallPathProduct_eq_one_of_notMem_recessionCone
    (hcomm := hcomm) hpoly hdim hpar hrec x y
  exact (hcons.wallPathProduct_eq p q).trans hq

/-- If homomorphisms jointly detect the identity, the escape direction may be chosen
separately for the walls with nonidentity label in each image. -/
theorem wallPathProduct_eq_one_of_notMem_recessionCone_of_maps
    {κ : Type*} {K : κ → Type*} [∀ j, Group (K j)] (f : ∀ j, G →* K j)
    (hf : ∀ g, (∀ j, f j g = 1) → g = 1) (v : κ → V)
    (hpar : ∀ j i, f j (label i) ≠ 1 → v j ∈ (affineSpan ℝ (W i)).direction)
    (hrec : ∀ j i, f j (label i) ≠ 1 → v j ∉ recessionCone ℝ (W i))
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm = 1 := by
  apply hf
  intro j
  have hj : IsConsistent ν (fun i => f j (label i)) (fun i k h => (hcomm i k h).map (f j)) := by
    apply (isConsistent_iff _ _ _).mpr
    intro a b q r
    simpa only [Quiver.Path.map_wallPathProduct] using congrArg (f j)
      (hcons.wallPathProduct_eq q r)
  rw [Quiver.Path.map_wallPathProduct]
  exact hj.wallPathProduct_eq_one_of_notMem_recessionCone hpoly hdim (hpar j) (hrec j) p

end TauCeti.WallComplement.IsConsistent
