/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Separation
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Topology.ConnectedComponents

/-!
# Connected frontiers of complementary components (L2)

Let `M` be a preconnected surface with `H¹_dR(M) = 0`, `D ⊆ M` a closed set whose frontier is a
union of bicollared connected hypersurfaces, and `Z` a component of `M \ D`. This file develops
the topological core of the L2 step of A3: every boundary component of `D` can meet the frontier
of at most one component of `M \ D`, and two distinct boundary components cannot both lie in the
frontier of the same component `Z`. The latter uses the separation theorem for compact bicollared
hypersurfaces (`TauCeti.IsBicollar.separates_of_subsingleton_deRhamCohomology_one`) and paths in
`Z` and in `interior D`.

The results are stated for an explicit `BoundaryComponentData M N D`, which packages a boundary
component together with its bicollar and the local side information. The A2/A3-1/#61782 interface
will supply these data once merged.

## Main results

* `TauCeti.BoundaryComponentData`: a bicollared boundary component of a closed set `D` with its
  positive side in `interior D` and its negative side in `Dᶜ`.
* `TauCeti.BoundaryComponentData.negative_strip_subset_of_frontier`: if a point of the
  component lies in the frontier of a complementary component `Z`, a full negative strip of the
  bicollar lies in `Z`.
* `TauCeti.BoundaryComponentData.range_subset_frontier_of_mem_frontier`: a boundary component
  that meets the frontier of `Z` lies wholly in it.
* `TauCeti.not_two_bicollar_components_in_frontier`: two disjoint bicollared boundary components
  cannot both meet the frontier of the same complementary component.
* `TauCeti.isPreconnected_frontier_of_boundary_components` and
  `TauCeti.isConnected_frontier_of_boundary_components`: the frontier of `Z` is connected when
  it is covered by disjoint bicollared boundary components of `D`.
* `TauCeti.isPreconnected_frontier_of_frontier_components` and
  `TauCeti.isConnected_frontier_of_frontier_components`: the same conclusions from a cover of
  the whole frontier of `D` (the form supplied by a boundary-component decomposition).
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- In a locally connected space, the frontier of a connected component of an open set `U` is
contained in the frontier of `U`. -/
theorem frontier_connectedComponentIn_subset_frontier {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (x : X) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  set Z := connectedComponentIn U x
  have hZopen : IsOpen Z := hU.connectedComponentIn
  have hZsubU : Z ⊆ U := connectedComponentIn_subset U x
  intro p hp
  have hpcl : p ∈ closure Z := hp.1
  have hpnotZ : p ∉ Z := by
    intro hpZ
    exact hp.2 (by rwa [hZopen.interior_eq])
  have hpnotU : p ∉ U := by
    intro hpU
    have hVopen : IsOpen (connectedComponentIn U p) := hU.connectedComponentIn
    have hpV : p ∈ connectedComponentIn U p := mem_connectedComponentIn hpU
    obtain ⟨z, hzV, hzZ⟩ := mem_closure_iff.mp hpcl _ hVopen hpV
    have h1 : Z = connectedComponentIn U z := connectedComponentIn_eq hzZ
    have h2 : connectedComponentIn U p = connectedComponentIn U z := connectedComponentIn_eq hzV
    have hZeq : Z = connectedComponentIn U p := h1.trans h2.symm
    exact hpnotZ (hZeq ▸ mem_connectedComponentIn hpU)
  rw [hU.frontier_eq]
  exact ⟨closure_mono hZsubU hpcl, hpnotU⟩

/-- A complementary component of a proper closed set in a preconnected locally connected space has
nonempty frontier. -/
theorem frontier_connectedComponentIn_compl_nonempty {M : Type*} [TopologicalSpace M]
    [LocallyConnectedSpace M] [PreconnectedSpace M]
    {D : Set M} (hDclosed : IsClosed D) (hDne : D.Nonempty) {z₀ : M} (hz₀ : z₀ ∈ Dᶜ) :
    (frontier (connectedComponentIn Dᶜ z₀)).Nonempty := by
  set Z := connectedComponentIn Dᶜ z₀
  have hZopen : IsOpen Z := hDclosed.isOpen_compl.connectedComponentIn
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hZclosed : IsClosed Z := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxZ
    have hxfr : x ∈ frontier Z := by
      rw [hZopen.frontier_eq]
      exact ⟨hx, hxZ⟩
    rw [hne] at hxfr
    exact hxfr
  have hZuniv : Z = univ := by
    have hleft :=
      (isPreconnected_univ : IsPreconnected (univ : Set M)).subset_left_of_subset_union
        hZopen
      hZclosed.isOpen_compl (by simp [Set.disjoint_left]) (by simp)
      ⟨z₀, mem_univ z₀, mem_connectedComponentIn hz₀⟩
    exact Set.eq_univ_of_univ_subset hleft
  obtain ⟨d, hd⟩ := hDne
  have hdZ : d ∈ Z := by
    rw [hZuniv]
    exact mem_univ d
  have hdDc : d ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hdZ
  exact hdDc hd

/-- A bicollared boundary component of a closed set `D ⊆ M`.

The positive side of the bicollar lies in `interior D`, its negative side lies in `Dᶜ`, and the
collared hypersurface lies in `frontier D`. -/
structure BoundaryComponentData (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (D : Set M) where
  /-- The collared hypersurface map. -/
  f : N → M
  /-- The bicollar map. -/
  b : N × ℝ → M
  /-- The bicollar witness. -/
  isBicollar : IsBicollar f b
  /-- The collared hypersurface lies in the frontier of `D`. -/
  range_subset_frontier : range f ⊆ frontier D
  /-- The positive side of the bicollar lies in the interior of `D`. -/
  positive_side_subset : b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ interior D
  /-- The negative side of the bicollar lies in the complement of `D`. -/
  negative_side_subset : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Dᶜ

namespace BoundaryComponentData

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {D : Set M}

/-- If a point `f y` of a boundary component lies in the frontier of a complementary component `Z`
of a closed set `D`, then a full negative strip of radius `ρ` around `f y` lies in `Z`. The
domain `N` of the boundary component is assumed preconnected so that the whole strip is
preconnected. -/
theorem negative_strip_subset_of_frontier [PreconnectedSpace N] (c : BoundaryComponentData M N D)
    (hDclosed : IsClosed D) {ρ : ℝ} (hρ : 0 < ρ) {Z : Set M} {z₀ : M}
    (hZ : Z = connectedComponentIn Dᶜ z₀) {y : N} (hy : c.f y ∈ frontier Z) :
    c.b '' (univ ×ˢ Ioo (-ρ) 0) ⊆ Z := by
  have hVopen : IsOpen (c.b '' (univ ×ˢ Ioo (-ρ) ρ)) :=
    c.isBicollar.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hpV : c.f y ∈ c.b '' (univ ×ˢ Ioo (-ρ) ρ) := by
    refine ⟨(y, 0), ⟨mem_univ _, ⟨by linarith, hρ⟩⟩, ?_⟩
    exact c.isBicollar.apply_zero y
  obtain ⟨z, hzV, hzZ⟩ := mem_closure_iff.mp hy.1 _ hVopen hpV
  obtain ⟨⟨y', t⟩, ht, rfl⟩ := hzV
  have htρ : t ∈ Ioo (-ρ) ρ := ht.2
  have hzDc : c.b (y', t) ∈ Dᶜ := by
    have hzZ' : c.b (y', t) ∈ connectedComponentIn Dᶜ z₀ := by
      rwa [hZ] at hzZ
    exact connectedComponentIn_subset Dᶜ z₀ hzZ'
  have htneg : t < 0 := by
    by_contra hnot
    have ht0 : 0 ≤ t := le_of_not_gt hnot
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · apply hzDc
      have hfmem : c.f y' ∈ frontier D := c.range_subset_frontier ⟨y', rfl⟩
      have hfD : c.f y' ∈ D := hDclosed.frontier_subset hfmem
      rw [← ht_eq, c.isBicollar.apply_zero y']
      exact hfD
    · apply hzDc
      have hpos : c.b (y', t) ∈ interior D :=
        c.positive_side_subset ⟨(y', t), ⟨mem_univ _, ht_pos⟩, rfl⟩
      exact interior_subset hpos
  have hstrip_pre : IsPreconnected (c.b '' (univ ×ˢ Ioo (-ρ) 0)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image c.b
      c.isBicollar.isOpenEmbedding.continuous.continuousOn
  have hstrip_sub : c.b '' (univ ×ˢ Ioo (-ρ) 0) ⊆ Dᶜ := by
    rintro _ ⟨⟨y'', t'⟩, ⟨-, ht'⟩, rfl⟩
    exact c.negative_side_subset ⟨(y'', t'), ⟨mem_univ _, ht'.2⟩, rfl⟩
  have hzstrip : c.b (y', t) ∈ c.b '' (univ ×ˢ Ioo (-ρ) 0) :=
    ⟨(y', t), ⟨mem_univ _, ⟨htρ.1, htneg⟩⟩, rfl⟩
  have hstrip_sub_comp : c.b '' (univ ×ˢ Ioo (-ρ) 0) ⊆
      connectedComponentIn Dᶜ (c.b (y', t)) :=
    hstrip_pre.subset_connectedComponentIn hzstrip hstrip_sub
  have hzZ' : c.b (y', t) ∈ connectedComponentIn Dᶜ z₀ := by
    rwa [hZ] at hzZ
  have hEq : connectedComponentIn Dᶜ (c.b (y', t)) = connectedComponentIn Dᶜ z₀ :=
    (connectedComponentIn_eq hzZ').symm
  rw [hZ]
  intro x hx
  exact hEq ▸ hstrip_sub_comp hx

/-- If one point of a boundary component lies in the frontier of a complementary component `Z`,
then the whole component lies in `frontier Z`. -/
theorem range_subset_frontier_of_mem_frontier [LocallyConnectedSpace M] [PreconnectedSpace N]
    (c : BoundaryComponentData M N D) (hDclosed : IsClosed D) {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    range c.f ⊆ frontier (connectedComponentIn Dᶜ z₀) := by
  set Z := connectedComponentIn Dᶜ z₀
  have hZopen : IsOpen Z := hDclosed.isOpen_compl.connectedComponentIn
  intro p hp
  obtain ⟨y', rfl⟩ := hp
  have hpD : c.f y' ∈ D := by
    have hfmem : c.f y' ∈ frontier D := c.range_subset_frontier ⟨y', rfl⟩
    exact hDclosed.frontier_subset hfmem
  have hpnotZ : c.f y' ∉ Z := fun hpZ => by
    have hpDc : c.f y' ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hpZ
    exact hpDc hpD
  have hpcl : c.f y' ∈ closure Z := by
    rw [mem_closure_iff]
    intro V hVopen hpV
    have hpre : c.b ⁻¹' V ∈ 𝓝 (y', 0) := by
      have hcont : ContinuousAt c.b (y', 0) := c.isBicollar.isOpenEmbedding.continuous.continuousAt
      have hmem : V ∈ 𝓝 (c.b (y', 0)) := by
        simpa [c.isBicollar.apply_zero y'] using hVopen.mem_nhds hpV
      exact hcont.preimage_mem_nhds hmem
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have htW : -ρ / 2 ∈ W := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have h1 : |(-ρ / 2 : ℝ)| = ρ / 2 := by
        rw [abs_of_neg (by linarith)]
        ring
      dsimp [ρ] at h1 ⊢
      linarith
    have htIoo : -ρ / 2 ∈ Ioo (-ρ) 0 := ⟨by linarith, by linarith⟩
    have hstrip := c.negative_strip_subset_of_frontier hDclosed hρ (Z := Z) rfl hy
    have hzZ : c.b (y', -ρ / 2) ∈ Z :=
      hstrip ⟨(y', -ρ / 2), ⟨mem_univ _, htIoo⟩, rfl⟩
    have hzV : c.b (y', -ρ / 2) ∈ V := hUW ⟨mem_of_mem_nhds hU, htW⟩
    exact ⟨c.b (y', -ρ / 2), hzV, hzZ⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨hpcl, ?_⟩
  have hpZc : c.f y' ∈ Zᶜ := hpnotZ
  rwa [hZopen.isClosed_compl.closure_eq]

end BoundaryComponentData

namespace BoundaryComponentData

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {D : Set M}

/-- A vertical segment of a bicollar at a fixed point of the collared hypersurface, small enough to
avoid a given closed set disjoint from the hypersurface. -/
theorem exists_vertical_segment_avoiding (c : BoundaryComponentData M N D)
    {C : Set M} (hCclosed : IsClosed C) (hdisj : Disjoint C (range c.f)) (y : N) :
    ∃ ρ > 0, ∀ t ∈ Icc (-ρ) ρ, c.b (y, t) ∈ Cᶜ := by
  have hpC : c.f y ∈ Cᶜ := fun h => Set.disjoint_left.mp hdisj h ⟨y, rfl⟩
  have hpre : c.b ⁻¹' Cᶜ ∈ 𝓝 (y, 0) := by
    have hcont : ContinuousAt c.b (y, 0) := c.isBicollar.isOpenEmbedding.continuous.continuousAt
    have hmem : Cᶜ ∈ 𝓝 (c.b (y, 0)) := by
      rw [c.isBicollar.apply_zero y]
      exact hCclosed.isOpen_compl.mem_nhds hpC
    exact hcont.preimage_mem_nhds hmem
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  have htV : t ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have h1 : |t| ≤ ρ := abs_le.mpr ht
    dsimp [ρ] at h1 ⊢
    linarith
  exact hUV ⟨mem_of_mem_nhds hU, htV⟩

end BoundaryComponentData

section ConnectedFrontier

variable {E H M N₁ N₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **L2: two boundary components cannot both lie in the frontier of one complementary component.**
Let `M` be a connected surface with `H¹_dR(M) = 0`, `D` a closed set with connected interior, and
`Z` a component of `M \ D`. If two disjoint bicollared boundary components of `D` each meet the
frontier of `Z`, then `Z` and `interior D` can be joined across the second boundary component to
connect the two sides of the first one inside the complement of the first, contradicting the
separation theorem for bicollared hypersurfaces. -/
theorem not_two_bicollar_components_in_frontier [TopologicalSpace N₁] [TopologicalSpace N₂]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsConnected (interior D)) [CompactSpace N₁] [PreconnectedSpace N₁]
    [PreconnectedSpace N₂]
    (c₁ : BoundaryComponentData M N₁ D) (c₂ : BoundaryComponentData M N₂ D)
    (hdisj : Disjoint (range c₁.f) (range c₂.f)) {z₀ : M} (hz₀ : z₀ ∈ Dᶜ)
    {y₁ : N₁} {y₂ : N₂}
    (hy₁ : c₁.f y₁ ∈ frontier (connectedComponentIn Dᶜ z₀))
    (hy₂ : c₂.f y₂ ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    False := by
  set Z := connectedComponentIn Dᶜ z₀
  have hZopen : IsOpen Z := hDclosed.isOpen_compl.connectedComponentIn
  have hZconn : IsConnected Z :=
    ⟨⟨z₀, mem_connectedComponentIn hz₀⟩, isPreconnected_connectedComponentIn⟩
  have hZpath : IsPathConnected Z := (hZopen.isConnected_iff_isPathConnected).mp hZconn
  have hDintpath : IsPathConnected (interior D) :=
    (isOpen_interior.isConnected_iff_isPathConnected).mp hDint
  have hrange1_closed : IsClosed (range c₁.f) :=
    (isCompact_range c₁.isBicollar.continuous).isClosed
  have hC1D : range c₁.f ⊆ D := c₁.range_subset_frontier.trans hDclosed.frontier_subset
  -- Negative strips of `c₁` and `c₂` lie in `Z`.
  have hneg1 : c₁.b '' (univ ×ˢ Ioo (-1 : ℝ) 0) ⊆ Z :=
    c₁.negative_strip_subset_of_frontier hDclosed one_pos (Z := Z) rfl hy₁
  obtain ⟨ρ₂, hρ₂, hρ₂avoid⟩ :=
    c₂.exists_vertical_segment_avoiding hrange1_closed hdisj y₂
  have hneg2 : c₂.b '' (univ ×ˢ Ioo (-ρ₂) 0) ⊆ Z :=
    c₂.negative_strip_subset_of_frontier hDclosed hρ₂ (Z := Z) rfl hy₂
  let qneg1 : M := c₁.b (y₁, -(1 / 2 : ℝ))
  let qpos1 : M := c₁.b (y₁, (1 / 2 : ℝ))
  let qneg2 : M := c₂.b (y₂, -ρ₂ / 2)
  let qpos2 : M := c₂.b (y₂, ρ₂)
  have hqneg1Z : qneg1 ∈ Z := by
    apply hneg1
    exact ⟨(y₁, -(1 / 2 : ℝ)), ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  have hqpos1D : qpos1 ∈ interior D := by
    apply c₁.positive_side_subset
    exact ⟨(y₁, (1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hqneg2Z : qneg2 ∈ Z := by
    apply hneg2
    exact ⟨(y₂, -ρ₂ / 2), ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hqpos2D : qpos2 ∈ interior D := by
    apply c₂.positive_side_subset
    exact ⟨(y₂, ρ₂), ⟨mem_univ _, hρ₂⟩, rfl⟩
  -- Path in `Z` from the negative side of `c₁` to the negative side of `c₂`.
  have hα : JoinedIn Z qneg1 qneg2 := hZpath.joinedIn qneg1 hqneg1Z qneg2 hqneg2Z
  -- Vertical path crossing `c₂`, avoiding the image of `c₁`.
  have hβ : JoinedIn (range c₁.f)ᶜ qneg2 qpos2 := by
    refine JoinedIn.ofLine (f := fun s : ℝ => c₂.b (y₂, ρ₂ * (3 * s / 2 - 1 / 2))) ?_ ?_ ?_ ?_
    · exact (c₂.isBicollar.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk (by fun_prop))).continuousOn
    · change c₂.b (y₂, ρ₂ * (3 * (0 : ℝ) / 2 - 1 / 2)) = c₂.b (y₂, -ρ₂ / 2)
      congr 1
      ring_nf
    · change c₂.b (y₂, ρ₂ * (3 * (1 : ℝ) / 2 - 1 / 2)) = c₂.b (y₂, ρ₂)
      congr 1
      ring_nf
    · rintro _ ⟨s, hs, rfl⟩
      apply hρ₂avoid
      have hs0 : (0 : ℝ) ≤ s := hs.1
      have hs1 : s ≤ 1 := hs.2
      constructor <;> nlinarith
  -- Path in `interior D` from the positive side of `c₂` to the positive side of `c₁`.
  have hγ : JoinedIn (interior D) qpos2 qpos1 := hDintpath.joinedIn qpos2 hqpos2D qpos1 hqpos1D
  have hα' : JoinedIn (range c₁.f)ᶜ qneg1 qneg2 := by
    refine hα.mono fun z hz => ?_
    intro hzC
    have hzD : z ∈ D := hC1D hzC
    have hzDc : z ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hz
    exact hzDc hzD
  have hγ' : JoinedIn (range c₁.f)ᶜ qpos2 qpos1 := by
    refine hγ.mono fun z hz => ?_
    intro hzC
    have hzfr : z ∈ frontier D := c₁.range_subset_frontier hzC
    exact Set.disjoint_left.mp disjoint_interior_frontier hz hzfr
  have hjoined : JoinedIn (range c₁.f)ᶜ qneg1 qpos1 := (hα'.trans hβ).trans hγ'
  let γ : Path qneg1 qpos1 := hjoined.somePath
  have hγrange : range γ ⊆ (range c₁.f)ᶜ := by
    rintro z ⟨s, rfl⟩
    exact hjoined.somePath_mem s
  have hγpre : IsPreconnected (range γ) := by
    simpa [Set.image_univ] using (isPreconnected_univ.image γ γ.continuous.continuousOn)
  have hqneg1_range : qneg1 ∈ range γ := ⟨0, γ.source'⟩
  have hqpos1_range : qpos1 ∈ range γ := ⟨1, γ.target'⟩
  have hrangeB_pre : range γ ⊆ connectedComponentIn (range c₁.f)ᶜ qneg1 :=
    hγpre.subset_connectedComponentIn hqneg1_range hγrange
  -- Separation theorem for the first bicollared component.
  have hsep := c₁.isBicollar.separates_of_subsingleton_deRhamCohomology_one
    (I := I) hH hrange1_closed y₁
  obtain ⟨-, -, -, -, hABdisj, -, hposA, hnegB, -, -⟩ := hsep
  have hqpos1A : qpos1 ∈ connectedComponentIn (range c₁.f)ᶜ (c₁.b (y₁, 1)) := by
    apply hposA
    exact ⟨(y₁, (1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hqneg1B : qneg1 ∈ connectedComponentIn (range c₁.f)ᶜ (c₁.b (y₁, -1)) := by
    apply hnegB
    exact ⟨(y₁, -(1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hcomp_q : connectedComponentIn (range c₁.f)ᶜ qneg1 =
      connectedComponentIn (range c₁.f)ᶜ (c₁.b (y₁, -1)) :=
    (connectedComponentIn_eq hqneg1B).symm
  have hqpos1B : qpos1 ∈ connectedComponentIn (range c₁.f)ᶜ (c₁.b (y₁, -1)) := by
    have := hrangeB_pre hqpos1_range
    rwa [hcomp_q] at this
  exact Set.disjoint_left.mp hABdisj hqpos1A hqpos1B

/-- **L2: connected frontier of a complementary component.** In the setting of
`not_two_bicollar_components_in_frontier`, if the frontier of `Z` is covered by disjoint
bicollared boundary components of `D`, then the frontier of `Z` is preconnected. Each
component that meets the frontier is wholly contained in it by
`BoundaryComponentData.range_subset_frontier_of_mem_frontier`. -/
theorem isPreconnected_frontier_of_boundary_components {ι : Type*}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [∀ i, CompactSpace (N i)] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsConnected (interior D)) (c : ∀ i, BoundaryComponentData M (N i) D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) {z₀ : M}
    (hz₀ : z₀ ∈ Dᶜ)
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsPreconnected (frontier (connectedComponentIn Dᶜ z₀)) := by
  let Z := connectedComponentIn Dᶜ z₀
  by_cases hne : (frontier Z).Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨i, hpi⟩ := mem_iUnion.mp (hcover hp)
    obtain ⟨y₁, hy₁⟩ := hpi
    have hy₁fr : (c i).f y₁ ∈ frontier (connectedComponentIn Dᶜ z₀) := by rwa [hy₁]
    have hi_sub : range (c i).f ⊆ frontier (connectedComponentIn Dᶜ z₀) :=
      (c i).range_subset_frontier_of_mem_frontier hDclosed hy₁fr
    have hfron_sub : frontier (connectedComponentIn Dᶜ z₀) ⊆ range (c i).f := by
      intro q hq
      obtain ⟨j, hqj⟩ := mem_iUnion.mp (hcover hq)
      by_contra hqnot
      have hne_ji : j ≠ i := by
        intro hji
        exact hqnot (hji ▸ hqj)
      obtain ⟨y₂, hy₂⟩ := hqj
      have hy₂fr : (c j).f y₂ ∈ frontier (connectedComponentIn Dᶜ z₀) := by rwa [hy₂]
      exact not_two_bicollar_components_in_frontier hH hDclosed hDint (c i) (c j)
        (hdisj i j (Ne.symm hne_ji)) hz₀ hy₁fr hy₂fr
    have heq : frontier (connectedComponentIn Dᶜ z₀) = range (c i).f :=
      subset_antisymm hfron_sub hi_sub
    rw [heq]
    have hcont : Continuous (c i).f := (c i).isBicollar.continuous
    simpa [Set.image_univ] using (isPreconnected_univ.image (c i).f hcont.continuousOn)
  · have hempty : frontier (connectedComponentIn Dᶜ z₀) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    exact isPreconnected_empty

/-- **L2: the frontier of a complementary component is connected.** Nonemptiness uses that `D` is a
nonempty closed proper subset of a preconnected space; preconnectedness is
`isPreconnected_frontier_of_boundary_components`. -/
theorem isConnected_frontier_of_boundary_components {ι : Type*}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [∀ i, CompactSpace (N i)] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDne : D.Nonempty) (hDint : IsConnected (interior D))
    (c : ∀ i, BoundaryComponentData M (N i) D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) {z₀ : M}
    (hz₀ : z₀ ∈ Dᶜ)
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsConnected (frontier (connectedComponentIn Dᶜ z₀)) :=
  ⟨frontier_connectedComponentIn_compl_nonempty hDclosed hDne hz₀,
    isPreconnected_frontier_of_boundary_components hH hDclosed hDint c hdisj hz₀ hcover⟩

/-- **L2: connected frontier from a cover of the frontier of `D`.** This is the form in which a
boundary-component decomposition of `D` supplies the cover hypothesis: the frontier of any
complementary component lies in the frontier of `D`. -/
theorem isPreconnected_frontier_of_frontier_components {ι : Type*}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [∀ i, CompactSpace (N i)] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsConnected (interior D)) (c : ∀ i, BoundaryComponentData M (N i) D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) {z₀ : M}
    (hz₀ : z₀ ∈ Dᶜ) (hcover : frontier D ⊆ ⋃ i, range (c i).f) :
    IsPreconnected (frontier (connectedComponentIn Dᶜ z₀)) :=
  isPreconnected_frontier_of_boundary_components hH hDclosed hDint c hdisj hz₀
    ((frontier_connectedComponentIn_compl_subset_frontier (A := D) z₀).trans hcover)

/-- **L2: connected frontier from a cover of the frontier of `D`.** Connected version of
`isPreconnected_frontier_of_frontier_components`. -/
theorem isConnected_frontier_of_frontier_components {ι : Type*}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [∀ i, CompactSpace (N i)] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDne : D.Nonempty) (hDint : IsConnected (interior D))
    (c : ∀ i, BoundaryComponentData M (N i) D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) {z₀ : M}
    (hz₀ : z₀ ∈ Dᶜ) (hcover : frontier D ⊆ ⋃ i, range (c i).f) :
    IsConnected (frontier (connectedComponentIn Dᶜ z₀)) :=
  isConnected_frontier_of_boundary_components hH hDclosed hDne hDint c hdisj hz₀
    ((frontier_connectedComponentIn_compl_subset_frontier (A := D) z₀).trans hcover)

end ConnectedFrontier

end TauCeti
