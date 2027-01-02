/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Irreducible.Covering.Innermost
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Half-ball charts of locally flat disk boundaries

A product chart flattening a regular closed set boundary has exactly one side
inside the set. Embedded disks are regular closed, so their locally flat
sphere boundaries have explicit positive or negative half-ball descriptions.
-/

public section

universe u

section

open Set Topology Metric

variable {N F : Type*} [TopologicalSpace N]

private theorem chart_side_preconnected [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph N (F × ℝ))
    {c : F} {r s : ℝ} (ht : φ.target = ball c r ×ˢ ball (0 : ℝ) s)
    {V : Set ℝ} (hV : Convex ℝ V) :
    IsPreconnected (φ.source ∩ φ ⁻¹' {z | z.2 ∈ V}) := by
  have heq : φ.source ∩ φ ⁻¹' {z | z.2 ∈ V} =
      φ.symm '' (ball c r ×ˢ (ball (0 : ℝ) s ∩ V)) := by
    ext x
    constructor
    · rintro ⟨hx, hxV⟩
      have hxt : φ x ∈ ball c r ×ˢ ball (0 : ℝ) s := ht ▸ φ.map_source hx
      exact ⟨φ x, ⟨hxt.1, hxt.2, hxV⟩, φ.left_inv hx⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ φ.target := ht.symm ▸ And.intro hz.1 hz.2.1
      refine ⟨φ.map_target hzt, ?_⟩
      change (φ (φ.symm z)).2 ∈ V
      simpa only [φ.right_inv hzt] using hz.2.2
  rw [heq]
  apply ((convex_ball c r).prod ((convex_ball (0 : ℝ) s).inter hV)).isPreconnected.image
    φ.symm
  apply φ.continuousOn_symm.mono
  intro z hz
  rw [ht]
  exact ⟨hz.1, hz.2.1⟩

private theorem chart_sides_not_both_inside [TopologicalSpace F]
    (φ : OpenPartialHomeomorph N (F × ℝ))
    {B : Set N} (hB : IsClosed B)
    (hf : φ.IsImage (frontier B) {z | z.2 = 0})
    (hne : (φ.source ∩ frontier B).Nonempty) :
    ¬ ((φ.source ∩ φ ⁻¹' {z | 0 < z.2}) ⊆ interior B ∧
       (φ.source ∩ φ ⁻¹' {z | z.2 < 0}) ⊆ interior B) := by
  rintro ⟨hp, hn⟩
  obtain ⟨x, hx, hxf⟩ := hne
  have hsource : φ.source ⊆ B := by
    intro y hy
    rcases lt_trichotomy (φ y).2 0 with hn' | hz | hp'
    · exact interior_subset (hn ⟨hy, hn'⟩)
    · exact hB.closure_subset (frontier_subset_closure ((hf hy).mp hz))
    · exact interior_subset (hp ⟨hy, hp'⟩)
  have hxB : x ∈ interior B := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (φ.open_source.mem_nhds hx) hsource)
  exact hxf.2 hxB

private theorem chart_sides_not_both_outside [TopologicalSpace F]
    (φ : OpenPartialHomeomorph N (F × ℝ))
    {B : Set N} (hr : closure (interior B) = B)
    (hf : φ.IsImage (frontier B) {z | z.2 = 0})
    (hne : (φ.source ∩ frontier B).Nonempty) :
    ¬ ((φ.source ∩ φ ⁻¹' {z | 0 < z.2}) ⊆ Bᶜ ∧
       (φ.source ∩ φ ⁻¹' {z | z.2 < 0}) ⊆ Bᶜ) := by
  have hB : IsClosed B := hr ▸ (isClosed_closure : IsClosed (closure (interior B)))
  rintro ⟨hp, hn⟩
  obtain ⟨x, hx, hxf⟩ := hne
  have hxc : x ∈ closure (interior B) :=
    hr.symm ▸ hB.closure_subset (frontier_subset_closure hxf)
  obtain ⟨y, hy, hyB⟩ := mem_closure_iff.mp hxc φ.source φ.open_source hx
  rcases lt_trichotomy (φ y).2 0 with hn' | hz | hp'
  · exact hn ⟨hy, hn'⟩ (interior_subset hyB)
  · exact ((hf hy).mp hz).2 hyB
  · exact hp ⟨hy, hp'⟩ (interior_subset hyB)

private theorem chart_sides_alternative [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph N (F × ℝ)) {B : Set N}
    (hr : closure (interior B) = B) {c : F} {r s : ℝ}
    (ht : φ.target = ball c r ×ˢ ball (0 : ℝ) s)
    (hf : φ.IsImage (frontier B) {z | z.2 = 0})
    (hne : (φ.source ∩ frontier B).Nonempty) :
    ((φ.source ∩ φ ⁻¹' {z | 0 < z.2}) ⊆ interior B ∧
     (φ.source ∩ φ ⁻¹' {z | z.2 < 0}) ⊆ Bᶜ) ∨
    ((φ.source ∩ φ ⁻¹' {z | z.2 < 0}) ⊆ interior B ∧
     (φ.source ∩ φ ⁻¹' {z | 0 < z.2}) ⊆ Bᶜ) := by
  have hB : IsClosed B := hr ▸ (isClosed_closure : IsClosed (closure (interior B)))
  have hpconn := chart_side_preconnected φ ht (convex_Ioi (0 : ℝ))
  have hnconn := chart_side_preconnected φ ht (convex_Iio (0 : ℝ))
  have hpdis : Disjoint (φ.source ∩ φ ⁻¹' {z | 0 < z.2}) (frontier B) := by
    apply disjoint_left.mpr
    rintro x ⟨hx, hxp⟩ hxf
    have hp' : 0 < (φ x).2 := hxp
    exact (ne_of_gt hp') ((hf hx).mpr hxf)
  have hndis : Disjoint (φ.source ∩ φ ⁻¹' {z | z.2 < 0}) (frontier B) := by
    apply disjoint_left.mpr
    rintro x ⟨hx, hxn⟩ hxf
    have hn' : (φ x).2 < 0 := hxn
    exact (ne_of_lt hn') ((hf hx).mpr hxf)
  have hp := hpconn.subset_interior_or_subset_compl_closure hpdis
  have hn := hnconn.subset_interior_or_subset_compl_closure hndis
  rw [hB.closure_eq] at hp hn
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · exact False.elim (chart_sides_not_both_inside φ hB hf hne ⟨hp, hn⟩)
  · exact Or.inl ⟨hp, hn⟩
  · exact Or.inr ⟨hn, hp⟩
  · exact False.elim (chart_sides_not_both_outside φ hr hf hne ⟨hp, hn⟩)

/-- In a product chart flattening a regular closed set's boundary, the set is one half-ball. -/
theorem OpenPartialHomeomorph.isImage_halfspace_of_frontier
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph N (F × ℝ)) {B : Set N}
    (hr : closure (interior B) = B) {c : F} {r s : ℝ}
    (ht : φ.target = ball c r ×ˢ ball (0 : ℝ) s)
    (hf : φ.IsImage (frontier B) {z | z.2 = 0}) :
    φ.IsImage B {z | 0 ≤ z.2} ∨ φ.IsImage B {z | z.2 ≤ 0} := by
  by_cases hsource : φ.source.Nonempty
  · obtain ⟨x, hx⟩ := hsource
    have hxt := ht ▸ φ.map_source hx
    have hradius : 0 < r := lt_of_le_of_lt dist_nonneg hxt.1
    have hs : 0 < s := lt_of_le_of_lt dist_nonneg hxt.2
    have hz : (c, 0) ∈ φ.target := ht.symm ▸ And.intro (mem_ball_self hradius) (mem_ball_self hs)
    have hzero : (φ (φ.symm (c, 0))).2 = 0 := by rw [φ.right_inv hz]
    have hne : (φ.source ∩ frontier B).Nonempty :=
      ⟨φ.symm (c, 0), φ.map_target hz, (hf (φ.map_target hz)).mp hzero⟩
    have hB : IsClosed B := hr ▸ (isClosed_closure : IsClosed (closure (interior B)))
    rcases chart_sides_alternative φ hr ht hf hne with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · left
      intro x hx
      constructor
      · intro hxp
        change 0 ≤ (φ x).2 at hxp
        rcases lt_or_eq_of_le hxp with hp' | hz
        · exact interior_subset (hp ⟨hx, hp'⟩)
        · exact hB.closure_subset (frontier_subset_closure ((hf hx).mp hz.symm))
      · intro hxB
        by_contra hxp
        change ¬ (0 ≤ (φ x).2) at hxp
        exact hn ⟨hx, (show (φ x).2 < 0 from lt_of_not_ge hxp)⟩ hxB
    · right
      intro x hx
      constructor
      · intro hxn
        change (φ x).2 ≤ 0 at hxn
        rcases lt_or_eq_of_le hxn with hn' | hz
        · exact interior_subset (hn ⟨hx, hn'⟩)
        · exact hB.closure_subset (frontier_subset_closure ((hf hx).mp hz))
      · intro hxB
        by_contra hxn
        change ¬ ((φ x).2 ≤ 0) at hxn
        exact hp ⟨hx, (show 0 < (φ x).2 from lt_of_not_ge hxn)⟩ hxB
  · left
    intro x hx
    exact (hsource ⟨x, hx⟩).elim

end

section

open Set Topology Metric

namespace TauCeti

variable {A N F : Type*} [TopologicalSpace A] [TopologicalSpace N]

/-- Connectivity of a flattened slice is read in the chart target. -/
theorem IsSliceChart.isPreconnected_source_inter [TopologicalSpace F]
    {φ : OpenPartialHomeomorph N F} {S : Set F} {B : Set N}
    (h : IsSliceChart φ S B) (hs : IsPreconnected (φ.target ∩ S)) :
    IsPreconnected (φ.source ∩ B) := by
  have him : φ.IsImage B S := fun x hx => (h.mem_iff hx).symm
  rw [← him.symm_image_eq]
  exact hs.image φ.symm (φ.continuousOn_symm.mono inter_subset_left)

variable [NormedAddCommGroup F]

/-- A codimension-one locally flat chart can be shrunk to a convex product of open balls. -/
theorem IsLocallyFlat.exists_ball_product_chart {f : A → N}
    (hf : IsLocallyFlat F ℝ f) (a : A) :
    ∃ (φ : OpenPartialHomeomorph N (F × ℝ)) (c : F) (r s : ℝ),
      0 < r ∧ 0 < s ∧ f a ∈ φ.source ∧
      φ.target = ball c r ×ˢ ball (0 : ℝ) s ∧
      IsSliceChart φ ((univ : Set F) ×ˢ ({0} : Set ℝ)) (range f) := by
  obtain ⟨φ, hfa, hflat⟩ := hf.exists_isSliceChart a
  have hfx : φ (f a) = ((φ (f a)).1, (0 : ℝ)) :=
    Prod.ext rfl ((hflat.mem_iff hfa).mp (mem_range_self a)).2
  obtain ⟨u, w, hu, hw, hcu, h0w, huw⟩ :=
    isOpen_prod_iff.mp φ.open_target _ _ (hfx ▸ φ.map_source hfa)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp hu _ hcu
  obtain ⟨s, hs, hsw⟩ := Metric.isOpen_iff.mp hw _ h0w
  obtain ⟨ψ, hψ, hsource, htarget, hψflat⟩ := hflat.exists_target_eq
    (isOpen_ball.prod isOpen_ball) (fun z hz => huw ⟨hru hz.1, hsw hz.2⟩)
  refine ⟨ψ, (φ (f a)).1, r, s, hr, hs, ?_, htarget, hψflat⟩
  rw [hsource]
  exact ⟨hfa, by rw [mem_preimage, hfx]; exact ⟨mem_ball_self hr, mem_ball_self hs⟩⟩

/-- Convex product targets give simply connected local domains and connected zero slices. -/
theorem IsLocallyFlat.exists_simplyConnected_source_connected_slice [NormedSpace ℝ F]
    {f : A → N} (hf : IsLocallyFlat F ℝ f) (a : A) :
    ∃ φ : OpenPartialHomeomorph N (F × ℝ), f a ∈ φ.source ∧
      IsSliceChart φ ((univ : Set F) ×ˢ ({0} : Set ℝ)) (range f) ∧
      SimplyConnectedSpace φ.source ∧ LocallyPathConnectedSpace φ.source ∧
      IsPreconnected (φ.source ∩ range f) := by
  obtain ⟨φ, c, r, s, hr, hs, hfa, ht, hflat⟩ := hf.exists_ball_product_chart a
  have : ContractibleSpace φ.target := by
    rw [ht]
    exact ((convex_ball c r).prod (convex_ball (0 : ℝ) s)).contractibleSpace
      ⟨(c, 0), mem_ball_self hr, mem_ball_self hs⟩
  have : SimplyConnectedSpace φ.target := SimplyConnectedSpace.ofContractible _
  have hsource : SimplyConnectedSpace φ.source :=
    φ.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace
  have hlpc : LocallyPathConnectedSpace φ.source :=
    φ.isOpenEmbedding_restrict.locallyPathConnectedSpace
  refine ⟨φ, hfa, hflat, hsource, hlpc, hflat.isPreconnected_source_inter ?_⟩
  have hz : φ.target ∩ ((univ : Set F) ×ˢ ({0} : Set ℝ)) = ball c r ×ˢ {0} := by
    rw [ht]
    ext x
    simp only [mem_inter_iff, mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨hx, _⟩, hzero⟩
      exact ⟨hx, hzero⟩
    · rintro ⟨hx, hzero⟩
      exact ⟨⟨hx, hzero.symm ▸ mem_ball_self hs⟩, hzero⟩
  rw [hz]
  exact (convex_ball c r).isPreconnected.prod isPreconnected_singleton

end TauCeti

end

section

open Set Topology Metric

/-- An actual embedded disk with locally flat boundary has half-ball charts along its boundary. -/
theorem Topology.IsClosedEmbedding.exists_half_ball_chart
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {b : C((TopCat.disk 3 : TopCat.{u}), N)} (hb : IsClosedEmbedding b)
    {s : C((TopCat.sphere 2 : TopCat.{u}), N)}
    (hbdry : b.comp (TopCat.diskBoundaryInclusion 3).hom = s)
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ s)
    (a : (TopCat.sphere 2 : TopCat.{u})) :
    ∃ (φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2) × ℝ))
      (c : EuclideanSpace ℝ (Fin 2)) (r t : ℝ),
      0 < r ∧ 0 < t ∧ s a ∈ φ.source ∧
      φ.target = ball c r ×ˢ ball (0 : ℝ) t ∧
      (φ.IsImage (range b) {z | 0 ≤ z.2} ∨ φ.IsImage (range b) {z | z.2 ≤ 0}) := by
  obtain ⟨φ, c, r, t, hr, ht, ha, htarget, hslice⟩ :=
    hflat.exists_ball_product_chart a
  have hfront : frontier (range b) = range s := by
    rw [hb.frontier_range_topCatDisk]
    exact congrArg range (funext (ContinuousMap.congr_fun hbdry))
  have hf : φ.IsImage (frontier (range b)) {z | z.2 = 0} := by
    rw [hfront]
    have heq : ((univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ ({0} : Set ℝ)) =
        {z | z.2 = 0} := by ext z; simp
    rw [← heq]
    exact fun x hx => (hslice.mem_iff hx).symm
  refine ⟨φ, c, r, t, hr, ht, ha, htarget, ?_⟩
  apply φ.isImage_halfspace_of_frontier hb.closure_interior_range_topCatDisk htarget hf

end
