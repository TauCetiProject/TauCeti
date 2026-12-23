/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.LocallyFinite
public import TauCeti.GroupTheory.GroupAction.MirrorStructure

/-!
# The topology of the unfolding of a mirror structure

Let `M` be a mirror structure on a topological space `Q` with values in a group `G`
(`TauCeti.MirrorStructure`). Its unfolding `U = (G × Q)/∼` is given the quotient topology of `G × Q`
with `G` discrete: a set is open exactly when its preimage under every copy `x ↦ [g, x]` is open
(`TauCeti.MirrorStructure.isOpen_unfolding_iff`). This is the topology of the basic construction
`U(G, Q)` of Vinberg and Davis (Davis, Chapter 5), and of the Katok–Zemlyakov surface `S_P` of a
polygonal billiard table, glued from copies of the table along its sides (Masur–Tabachnikov,
Section 1).

The projection `[g, x] ↦ x` is a continuous left inverse of every copy, so each copy is an
embedding. The group `G` acts by homeomorphisms, relabelling the copies. For finite `G` and
compact `Q` the unfolding is compact. It is connected exactly when `Q` is connected and the
reflections of the nonempty mirrors generate `G`: the copies `g` and `g * reflection i` meet along
the mirror `i`, so the copies reached from the copy `1` form a subgroup. It is Hausdorff when `Q` is
and the isotropy groups can only shrink near each point, which holds for a locally finite family
of closed mirrors, such as the finitely many sides of a table. On an open set of points with
trivial isotropy groups, for instance the interior of a table, each copy is an open embedding.

## Main results

* `TauCeti.MirrorStructure.isOpen_unfolding_iff`,
  `TauCeti.MirrorStructure.continuous_unfolding_iff`: the universal property of the topology.
* `TauCeti.MirrorStructure.isEmbedding_point`,
  `TauCeti.MirrorStructure.isClosedEmbedding_point`: each copy is an embedding, closed when the
  unfolding is Hausdorff.
* `TauCeti.MirrorStructure.isOpenEmbedding_domRestrict_point`: on an open set of points with trivial
  isotropy group, each copy is an open embedding.
* `TauCeti.MirrorStructure.continuousConstSMul_unfolding`: `G` acts by homeomorphisms.
* `TauCeti.MirrorStructure.compactSpace_unfolding`: the unfolding of a compact space by a
  finite group is compact.
* `TauCeti.MirrorStructure.connectedSpace_unfolding_iff`: the connectedness criterion.
* `TauCeti.MirrorStructure.t2Space_unfolding`,
  `TauCeti.MirrorStructure.t2Space_unfolding_of_locallyFinite`: the Hausdorff criteria.

## References

* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Princeton University Press (2008),
  Chapter 5.
* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology Filter

namespace TauCeti

namespace MirrorStructure

variable {ι Q G : Type*} [Group G] [TopologicalSpace Q] (M : MirrorStructure ι Q G)

/-- The topology of the unfolding: the quotient topology of `G × Q` with `G` discrete, that is,
the finest topology for which every copy `x ↦ [g, x]` is continuous. -/
instance : TopologicalSpace M.Unfolding :=
  ⨆ g : G, TopologicalSpace.coinduced (M.point g) ‹_›

/-- A set of the unfolding is open exactly when its trace on every copy is open. -/
theorem isOpen_unfolding_iff {U : Set M.Unfolding} : IsOpen U ↔ ∀ g, IsOpen (M.point g ⁻¹' U) :=
  isOpen_iSup_iff.trans <| forall_congr' fun _ => isOpen_coinduced

/-- A set of the unfolding is closed exactly when its trace on every copy is closed. -/
theorem isClosed_unfolding_iff {U : Set M.Unfolding} :
    IsClosed U ↔ ∀ g, IsClosed (M.point g ⁻¹' U) := by
  simp only [← isOpen_compl_iff, isOpen_unfolding_iff, preimage_compl]

/-- A map out of the unfolding is continuous exactly when it is continuous on every copy. -/
theorem continuous_unfolding_iff {Y : Type*} [TopologicalSpace Y] {f : M.Unfolding → Y} :
    Continuous f ↔ ∀ g, Continuous fun x => f (M.point g x) :=
  continuous_iSup_dom.trans <| forall_congr' fun _ => continuous_coinduced_dom

/-- Each copy `x ↦ [g, x]` is continuous. -/
@[fun_prop]
theorem continuous_point (g : G) : Continuous (M.point g) :=
  (M.continuous_unfolding_iff (f := id)).1 continuous_id g

/-- The projection `[g, x] ↦ x` is continuous. -/
@[fun_prop]
theorem continuous_proj : Continuous M.proj :=
  M.continuous_unfolding_iff.2 fun _ => by simp only [proj_point]; exact continuous_id

/-- Each copy `x ↦ [g, x]` is an embedding: the projection is a continuous left inverse. -/
theorem isEmbedding_point (g : G) : IsEmbedding (M.point g) :=
  Function.LeftInverse.isEmbedding (f := M.proj) (fun _ => M.proj_point g _) M.continuous_proj
    (M.continuous_point g)

/-- If the unfolding is Hausdorff, each copy `x ↦ [g, x]` is a closed embedding. -/
theorem isClosedEmbedding_point [T2Space M.Unfolding] (g : G) : IsClosedEmbedding (M.point g) :=
  Function.LeftInverse.isClosedEmbedding (f := M.proj) (fun _ => M.proj_point g _)
    M.continuous_proj (M.continuous_point g)

/-- If no point of the open set `U` has a nontrivial isotropy group (for instance, `U` meets no
mirror), the image of `U` in each copy is open. -/
theorem isOpen_image_point {U : Set Q} (hU : IsOpen U) (hU' : ∀ x ∈ U, M.isotropy x = ⊥)
    (g : G) : IsOpen (M.point g '' U) := by
  refine M.isOpen_unfolding_iff.2 fun k => ?_
  have : M.point k ⁻¹' (M.point g '' U) = U ∩ {_x | g = k} := by
    ext y
    simp only [mem_preimage, mem_image, point_eq_point_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl, hgk⟩
      rw [hU' x hx, Subgroup.mem_bot, inv_mul_eq_one] at hgk
      exact ⟨hx, hgk⟩
    · rintro ⟨hy, rfl⟩
      exact ⟨y, hy, rfl, by simp [one_mem]⟩
  rw [this]
  exact hU.inter isOpen_const

/-- On an open set `U` of points with trivial isotropy group, each copy `x ↦ [g, x]` is an open
embedding. For a billiard table this is the copy of the interior of the table. -/
theorem isOpenEmbedding_domRestrict_point {U : Set Q} (hU : IsOpen U)
    (hU' : ∀ x ∈ U, M.isotropy x = ⊥) (g : G) : IsOpenEmbedding (U.domRestrict (M.point g)) :=
  ⟨(M.isEmbedding_point g).comp IsEmbedding.subtypeVal, by
    rw [range_domRestrict]
    exact M.isOpen_image_point hU hU' g⟩

/-- The group `G` acts on the unfolding by homeomorphisms, relabelling the copies. -/
instance continuousConstSMul_unfolding : ContinuousConstSMul G M.Unfolding where
  continuous_const_smul h := M.continuous_unfolding_iff.2 fun g => by
    simpa using M.continuous_point (h * g)

/-- The unfolding of a compact space by a finite group is compact: it is the union of finitely
many copies. -/
instance compactSpace_unfolding [Finite G] [CompactSpace Q] : CompactSpace M.Unfolding := by
  refine ⟨?_⟩
  have : ⋃ g, range (M.point g) = univ := eq_univ_of_forall fun p =>
    Unfolding.induction_on M p fun g x => mem_iUnion.2 ⟨g, mem_range_self x⟩
  rw [← this]
  exact isCompact_iUnion fun g => isCompact_range (M.continuous_point g)

/-! ### Connectedness -/

/-- Two points of one copy lie in the same connected component. -/
private theorem connectedComponent_point_eq [PreconnectedSpace Q] (g : G) (x y : Q) :
    connectedComponent (M.point g x) = connectedComponent (M.point g y) :=
  connectedComponent_eq <| (isPreconnected_range (M.continuous_point g)).subset_connectedComponent
    (mem_range_self x) (mem_range_self y)

/-- The subgroup of the labels `k` such that every copy `g` lies in the connected component of the
copy `g * k`. -/
private def componentSubgroup [PreconnectedSpace Q] : Subgroup G where
  carrier :=
    {k | ∀ g x y, connectedComponent (M.point g x) = connectedComponent (M.point (g * k) y)}
  one_mem' g x y := by
    rw [mul_one]
    exact M.connectedComponent_point_eq g x y
  mul_mem' {k₁ k₂} h₁ h₂ g x y := by
    rw [h₁ g x y, h₂ (g * k₁) y y, mul_assoc]
  inv_mem' {k} hk g x y := by
    rw [hk (g * k⁻¹) y x, inv_mul_cancel_right]

/-- The reflections of the nonempty mirrors lie in `componentSubgroup`: the copies `g` and
`g * reflection i` share the points of the mirror `i`. -/
private theorem closure_le_componentSubgroup [PreconnectedSpace Q] :
    Subgroup.closure (M.reflection '' {i | (M.mirror i).Nonempty}) ≤ M.componentSubgroup := by
  rw [Subgroup.closure_le]
  rintro _ ⟨i, ⟨z, hz⟩, rfl⟩ g x y
  have hshare : M.point g z = M.point (g * M.reflection i) z :=
    M.point_eq_point_iff.2 ⟨rfl, by simpa using M.reflection_mem_isotropy hz⟩
  rw [M.connectedComponent_point_eq g x z, hshare, M.connectedComponent_point_eq _ z y]

omit [TopologicalSpace Q] in
/-- The copies labelled by the subgroup `H` generated by the reflections of the nonempty mirrors:
the copy `k'` meets them exactly when `k' ∈ H`, since every isotropy group lies in `H`. -/
private theorem preimage_point_iUnion_range_point (k' : G) :
    M.point k' ⁻¹' (⋃ k ∈ Subgroup.closure (M.reflection '' {i | (M.mirror i).Nonempty}),
      range (M.point k)) =
      {_y | k' ∈ Subgroup.closure (M.reflection '' {i | (M.mirror i).Nonempty})} := by
  ext y
  simp only [mem_preimage, mem_iUnion, mem_range, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, x, hx⟩
    obtain ⟨rfl, hkk'⟩ := M.point_eq_point_iff.1 hx
    have hiso : M.isotropy x ≤ Subgroup.closure (M.reflection '' {i | (M.mirror i).Nonempty}) :=
      M.isotropy_le_iff.2 fun i hi => Subgroup.subset_closure ⟨i, ⟨x, hi⟩, rfl⟩
    simpa using mul_mem hk (hiso hkk')
  · exact fun hk' => ⟨k', hk', y, rfl⟩

/-- **Connectedness of the unfolding.** The unfolding is connected exactly when `Q` is connected
and the reflections of the nonempty mirrors generate `G`. For a polygonal billiard table, whose
sides are nonempty and whose reflection group is generated by the side reflections, this makes the
Katok–Zemlyakov surface connected. -/
theorem connectedSpace_unfolding_iff :
    ConnectedSpace M.Unfolding ↔
      ConnectedSpace Q ∧ Subgroup.closure (M.reflection '' {i | (M.mirror i).Nonempty}) = ⊤ := by
  constructor
  · intro h
    obtain ⟨p⟩ := h.toNonempty
    refine ⟨?_, ?_⟩
    · -- `Q` is the continuous image of the unfolding under the projection.
      exact Function.Surjective.connectedSpace (fun x => ⟨M.point 1 x, M.proj_point 1 x⟩)
        M.continuous_proj
    -- the copies labelled by the generated subgroup form a nonempty clopen set, hence everything.
    have hclopen : IsClopen (⋃ k ∈ Subgroup.closure (M.reflection '' {i | (M.mirror i).Nonempty}),
        range (M.point k)) :=
      ⟨M.isClosed_unfolding_iff.2 fun k' =>
          M.preimage_point_iUnion_range_point k' ▸ isClosed_const,
        M.isOpen_unfolding_iff.2 fun k' => M.preimage_point_iUnion_range_point k' ▸ isOpen_const⟩
    have huniv := hclopen.eq_univ ⟨M.point 1 (M.proj p), mem_biUnion (one_mem _) (mem_range_self _)⟩
    refine (Subgroup.eq_top_iff' _).2 fun k' => ?_
    have hk' : M.point k' (M.proj p) ∈ ⋃ k ∈ Subgroup.closure
        (M.reflection '' {i | (M.mirror i).Nonempty}), range (M.point k) :=
      huniv ▸ mem_univ _
    rwa [← mem_preimage, M.preimage_point_iUnion_range_point k'] at hk'
  · -- every copy lies in the connected component of the copy `1`.
    rintro ⟨hQ, hgen⟩
    obtain ⟨x₀⟩ := hQ.toNonempty
    have htop : M.componentSubgroup = ⊤ := top_unique (hgen ▸ M.closure_le_componentSubgroup)
    refine connectedSpace_iff_connectedComponent.2 ⟨M.point 1 x₀, eq_univ_of_forall fun p => ?_⟩
    induction p using Unfolding.induction_on with
    | point g x =>
      have hg : g ∈ M.componentSubgroup := htop ▸ Subgroup.mem_top g
      rw [hg 1 x₀ x, one_mul]
      exact mem_connectedComponent

/-! ### Separation -/

/-- Near a point `x` whose neighbours have isotropy groups in `G_x`, the points `[k, y]` with `y`
close to `x` and `k` in a fixed left coset `c G_x` form an open set. -/
private theorem isOpen_setOf_mem_coset {x : Q} {W : Set Q} (hW : IsOpen W)
    (hWx : ∀ y ∈ W, M.isotropy y ≤ M.isotropy x) (c : G) :
    IsOpen {p | ∃ k, c⁻¹ * k ∈ M.isotropy x ∧ ∃ y ∈ W, M.point k y = p} := by
  refine M.isOpen_unfolding_iff.2 fun k' => ?_
  have : M.point k' ⁻¹' {p | ∃ k, c⁻¹ * k ∈ M.isotropy x ∧ ∃ y ∈ W, M.point k y = p} =
      W ∩ {_y | c⁻¹ * k' ∈ M.isotropy x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, point_eq_point_iff]
    constructor
    · rintro ⟨k, hk, z, hz, rfl, hkk'⟩
      exact ⟨hz, by simpa [mul_assoc] using mul_mem hk (hWx z hz hkk')⟩
    · rintro ⟨hy, hk'⟩
      exact ⟨k', hk', y, hy, rfl, by simp [one_mem]⟩
  rw [this]
  exact hW.inter isOpen_const

/-- **The unfolding is Hausdorff** when `Q` is Hausdorff and, near every point `x`, the isotropy
groups are contained in `G_x`. -/
theorem t2Space_unfolding [T2Space Q] (hM : ∀ x, ∀ᶠ y in 𝓝 x, M.isotropy y ≤ M.isotropy x) :
    T2Space M.Unfolding := by
  refine ⟨fun p q hpq => ?_⟩
  induction p using Unfolding.induction_on with | point g x => ?_
  induction q using Unfolding.induction_on with | point h y => ?_
  by_cases hxy : x = y
  · -- the same point of `Q`: separate the two cosets of `G_x` over a small neighbourhood of `x`.
    subst hxy
    have hgh : g⁻¹ * h ∉ M.isotropy x := fun hgh => hpq (M.point_eq_point_iff.2 ⟨rfl, hgh⟩)
    obtain ⟨W, hWx, hW, hxW⟩ := eventually_nhds_iff.1 (hM x)
    refine ⟨_, _, M.isOpen_setOf_mem_coset hW hWx g, M.isOpen_setOf_mem_coset hW hWx h,
      ⟨g, by simp [one_mem], x, hxW, rfl⟩, ⟨h, by simp [one_mem], x, hxW, rfl⟩, ?_⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, hk, z, hz, rfl⟩ ⟨k', hk', z', hz', hzz'⟩
    obtain ⟨rfl, hkk'⟩ := M.point_eq_point_iff.1 hzz'.symm
    have := mul_mem (mul_mem hk (hWx z hz hkk')) (inv_mem hk')
    exact hgh (by simpa [mul_assoc] using this)
  · -- different points of `Q`: pull back disjoint neighbourhoods along the projection.
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    exact ⟨_, _, hU.preimage M.continuous_proj, hV.preimage M.continuous_proj,
      by simpa using hxU, by simpa using hyV, hUV.preimage M.proj⟩

/-- **The unfolding is Hausdorff** when `Q` is Hausdorff and the mirrors are closed and form a
locally finite family, for instance finitely many closed mirrors. -/
theorem t2Space_unfolding_of_locallyFinite [T2Space Q] (hf : LocallyFinite M.mirror)
    (hc : ∀ i, IsClosed (M.mirror i)) : T2Space M.Unfolding :=
  M.t2Space_unfolding fun x => (hf.eventually_subset hc x).mono fun _ hy =>
    M.isotropy_le_iff.2 fun _ hi => M.reflection_mem_isotropy (hy hi)

end MirrorStructure

end TauCeti
