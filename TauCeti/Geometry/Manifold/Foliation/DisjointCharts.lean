/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Chart
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.ShrinkingLemma
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Manifold.Foliation.GoodCover
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Disjoint foliation charts meeting every leaf

On a Hausdorff σ-compact manifold with boundaryless finite-dimensional model, a foliation of
positive rank has a locally finite family of foliation charts whose domains have compact and
pairwise disjoint closures and together meet every leaf. Choose in each chart `φ i` a horizontal
coordinate `a i` occurring in its target. The transverse slices
`{y ∈ (φ i).source | (φ i y).1 = a i}` then form a locally finite family of discs, transverse to
the foliation and with pairwise disjoint closures, such that every leaf meets one of the discs. On
a compact manifold the family is finite. The chart domains `Ω i ≅ ball × T i` around the discs `T i`
are the ones along which the leafwise directions split off the reduction of the holonomy groupoid
to `T = ⋃ T i`, in the proof of Hilsum and Skandalis that the `C*`-algebra of a foliation is
stable.

The discs are built first, finitely many at a time along a locally finite cover. A new disc has to
avoid the finitely many discs already placed. A plaque of a chart meets a transverse slice of
another chart in countably many points
(`TauCeti.Foliation.IsFoliationChart.countable_setOf_mem_slice`), and a plaque of positive
dimension is uncountable, so near any plaque a disc fits at some horizontal coordinate. Since the
closed discs are compact, disjoint and locally finite, their relative interiors then thicken to
open boxes with disjoint closures. For the foliation by points there is no room to move, and the
statement fails.

## Main definitions

* `TauCeti.Foliation.IsDisjointChartFamily F φ`: the charts `φ i` form a locally finite family of
  foliation charts of `F` onto boxes, with compact and pairwise disjoint closures of their domains,
  meeting every leaf.

## Main results

* `TauCeti.Foliation.exists_isDisjointChartFamily`: on a Hausdorff σ-compact manifold with
  boundaryless finite-dimensional model, a foliation of positive rank has a countable disjoint
  chart family.
* `TauCeti.Foliation.IsDisjointChartFamily.exists_slice_inter_leaf_nonempty`: every leaf meets
  one of the transverse slices chosen in the charts of the family. The slices have disjoint closures
  (`TauCeti.Foliation.IsDisjointChartFamily.pairwise_disjoint_closure_slice`), and the closure of
  each is compact and lies in a slice of a larger chart
  (`TauCeti.Foliation.IsDisjointChartFamily.exists_closure_slice_subset`).
* `TauCeti.Foliation.IsDisjointChartFamily.finite`: on a compact manifold the family is finite.
* `TauCeti.Foliation.not_isDisjointChartFamily_ofSubmodule_bot`: the foliation of a nontrivial
  normed space by its points has no disjoint chart family.

## References

* M. Hilsum, G. Skandalis, *Stabilité des C*-algèbres de feuilletages*, Ann. Inst. Fourier 33
  (1983), no. 3, 201–208, Lemme 2 and the construction following it, pp. 202–203.
-/

public section

noncomputable section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ∞ω} {α : Type*} {F : Foliation I n M k}

/-- A family of foliation charts `φ i` onto boxes, products of a ball of `P` and a ball of `Q`,
which is locally finite, has compact and pairwise disjoint closures of its domains, and meets every
leaf. Each chart extends across the closure of its domain. -/
structure IsDisjointChartFamily (F : Foliation I n M k)
    (φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) : Prop where
  /-- Each chart flattens the foliation. -/
  isFoliationChart : ∀ i, F.IsFoliationChart (φ i)
  /-- The target of each chart is a product of open balls. -/
  target_eq_prod : ∀ i, ∃ (a : P) (b : Q), ∃ r > 0, ∃ s > 0,
    (φ i).target = Metric.ball a r ×ˢ Metric.ball b s
  /-- Each chart extends as a foliation chart across the closure of its domain. -/
  exists_extension : ∀ i, ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m,
    F.IsFoliationChart ψ ∧ closure (φ i).source ⊆ ψ.source ∧ EqOn (φ i) ψ (φ i).source
  /-- The chart domains are relatively compact. -/
  isCompact_closure : ∀ i, IsCompact (closure (φ i).source)
  /-- Only finitely many domains meet some neighbourhood of each point. -/
  locallyFinite : LocallyFinite fun i ↦ (φ i).source
  /-- The closures of the chart domains are pairwise disjoint. -/
  pairwise_disjoint_closure : Pairwise (Disjoint on fun i ↦ closure (φ i).source)
  /-- Every leaf meets some chart domain. -/
  exists_mem_leaf : ∀ x, ∃ i, ((φ i).source ∩ F.leaf x).Nonempty

namespace IsDisjointChartFamily

variable {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}

/-- The chart domains of a disjoint chart family are nonempty. -/
theorem nonempty_source (h : F.IsDisjointChartFamily φ) (i : α) : (φ i).source.Nonempty := by
  obtain ⟨a, b, r, hr, s, hs, htarget⟩ := h.target_eq_prod i
  have hab : (a, b) ∈ (φ i).target :=
    htarget ▸ mk_mem_prod (Metric.mem_ball_self hr) (Metric.mem_ball_self hs)
  exact ⟨_, (φ i).map_target hab⟩

/-- On a compact manifold a disjoint chart family is finite. -/
theorem finite [CompactSpace M] (h : F.IsDisjointChartFamily φ) : Finite α :=
  finite_univ_iff.1 (h.locallyFinite.finite_of_compact h.nonempty_source)

/-- The transverse slices of the charts of a disjoint chart family, one in each chart, have
pairwise disjoint closures. -/
theorem pairwise_disjoint_closure_slice (h : F.IsDisjointChartFamily φ) (a : α → P) :
    Pairwise (Disjoint on fun i ↦ closure {y ∈ (φ i).source | (φ i y).1 = a i}) :=
  fun _ _ hij ↦ (h.pairwise_disjoint_closure hij).mono (closure_mono (sep_subset _ _))
    (closure_mono (sep_subset _ _))

/-- **Slices in disjoint charts meet every leaf.** Choose a transverse slice in each chart of a
disjoint chart family, at any horizontal coordinate `a i` occurring in its target. Every leaf
meets one of these slices. -/
theorem exists_slice_inter_leaf_nonempty (h : F.IsDisjointChartFamily φ) (hm : 1 ≤ m) {a : α → P}
    (ha : ∀ i, ∃ v, (a i, v) ∈ (φ i).target) (x : M) :
    ∃ i, ({y ∈ (φ i).source | (φ i y).1 = a i} ∩ F.leaf x).Nonempty := by
  obtain ⟨i, y, hy, hyx⟩ := h.exists_mem_leaf x
  obtain ⟨A, B, -, htarget⟩ := (h.isFoliationChart i).exists_target_eq_prod
  obtain ⟨v, hv⟩ := ha i
  have hw : (a i, (φ i y).2) ∈ (φ i).target := by
    have hy' := (φ i).map_source hy
    rw [htarget] at hv hy' ⊢
    exact ⟨hv.1, hy'.2⟩
  have hr : φ i ((φ i).symm (a i, (φ i y).2)) = (a i, (φ i y).2) := (φ i).right_inv hw
  exact ⟨i, (φ i).symm (a i, (φ i y).2), ⟨(φ i).map_target hw, congrArg Prod.fst hr⟩,
    mem_leaf.2 ((mem_leaf.1 hyx).trans
      ((h.isFoliationChart i).sameLeaf_of_snd_eq hm hy ((φ i).map_target hw) (by rw [hr])))⟩

/-- A transverse slice of a chart of a disjoint chart family has compact closure. -/
theorem isCompact_closure_slice (h : F.IsDisjointChartFamily φ) (i : α) (a : P) :
    IsCompact (closure {y ∈ (φ i).source | (φ i y).1 = a}) :=
  (h.isCompact_closure i).of_isClosed_subset isClosed_closure (closure_mono (sep_subset _ _))

/-- The closure of a transverse slice of a chart of a disjoint chart family lies in the slice at
the same horizontal coordinate of a larger foliation chart. -/
theorem exists_closure_slice_subset (h : F.IsDisjointChartFamily φ) (i : α) (a : P) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m, F.IsFoliationChart ψ ∧
      closure {y ∈ (φ i).source | (φ i y).1 = a} ⊆ {y ∈ ψ.source | (ψ y).1 = a} := by
  obtain ⟨ψ, hψ, hcl, he⟩ := h.exists_extension i
  refine ⟨ψ, hψ, fun y hy ↦ ?_⟩
  have hyψ : y ∈ ψ.source := hcl (closure_mono (sep_subset _ _) hy)
  have hc : ContinuousAt (fun y ↦ (ψ y).1) y := continuous_fst.continuousAt.comp
    (ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hyψ))
  have hmem := hc.continuousWithinAt.mem_closure hy (t := {a})
    fun z hz ↦ (congrArg Prod.fst (he hz.1)).symm.trans hz.2
  rw [closure_singleton] at hmem
  exact ⟨hyψ, hmem⟩

end IsDisjointChartFamily

/-! ### Transverse discs -/

/-- A closed transverse disc `{a} × closedBall v s` in a foliation chart. -/
private structure Disc (F : Foliation I n M k) (P Q : Type*) [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] (m : ℕ∞ω) where
  chart : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m
  isFoliationChart : F.IsFoliationChart chart
  fst : P
  center : Q
  radius : ℝ
  radius_pos : 0 < radius
  subset_target : {fst} ×ˢ Metric.closedBall center radius ⊆ chart.target

namespace Disc

/-- The points of `M` on the closed disc. -/
private def carrier (D : Disc F P Q m) : Set M :=
  D.chart.symm '' ({D.fst} ×ˢ Metric.closedBall D.center D.radius)

private theorem center_mem_carrier (D : Disc F P Q m) :
    D.chart.symm (D.fst, D.center) ∈ D.carrier :=
  ⟨_, mk_mem_prod (mem_singleton _) (Metric.mem_closedBall_self D.radius_pos.le), rfl⟩

/-- Discs at distinct horizontal coordinates of one chart are disjoint. -/
private theorem disjoint_carrier {D D' : Disc F P Q m} (hchart : D.chart = D'.chart)
    (hfst : D.fst ≠ D'.fst) : Disjoint D.carrier D'.carrier := by
  unfold carrier
  rw [← hchart]
  exact (disjoint_prod.2 (.inl (disjoint_singleton.2 hfst))).image D.chart.symm.injOn
    D.subset_target (hchart ▸ D'.subset_target)

/-- The leaves through the points of `s` meet the interiors of the discs in `T`. -/
private def Hits (T : Set (Disc F P Q m)) (s : Set M) : Prop :=
  ∀ y ∈ s, ∃ D ∈ T, ∃ v ∈ Metric.ball D.center D.radius, F.SameLeaf y (D.chart.symm (D.fst, v))

private theorem isCompact_carrier [ProperSpace Q] (D : Disc F P Q m) : IsCompact D.carrier :=
  (isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (D.chart.symm.contMDiffOn.continuousOn.mono D.subset_target)

private theorem countable_plaque_inter_carrier (D : Disc F P Q m)
    (hm : 1 ≤ m) {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ)
    (v : Q) : {b : P | (b, v) ∈ φ.target ∧ φ.symm (b, v) ∈ D.carrier}.Countable := by
  refine (hφ.countable_setOf_mem_slice D.isFoliationChart hm hm D.fst v).mono ?_
  rintro b ⟨hb, w, hw, he⟩
  have hw' := D.subset_target hw
  have hr : D.chart (D.chart.symm w) = w := D.chart.right_inv hw'
  refine ⟨hb, he ▸ D.chart.map_target hw', ?_⟩
  rw [← he, hr]
  exact hw.1

/-- In a chart onto a product of a ball and a set `B`, every transverse coordinate `v ∈ B` has a
ball of admissible horizontal coordinates: the closed discs of some fixed radius centred at `v`
over that ball lie in the chart and avoid a given finite union of discs. -/
private theorem exists_ball_prod_closedBall_subset [Nontrivial P]
    [ProperSpace Q] [T2Space M] (hm : 1 ≤ m)
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) {a₀ : P}
    {r : ℝ} (hr : 0 < r) {B : Set Q} (htarget : φ.target = Metric.ball a₀ r ×ˢ B)
    {S : Set (Disc F P Q m)} (hS : S.Finite) {v : Q} (hv : v ∈ B) :
    ∃ (a : P), ∃ ε > 0, Metric.ball a ε ×ˢ Metric.closedBall v ε ⊆
      φ.target ∩ φ.symm ⁻¹' (⋃ D ∈ S, D.carrier)ᶜ := by
  have hK : IsClosed (⋃ D ∈ S, D.carrier) :=
    (hS.isCompact_biUnion fun D _ ↦ D.isCompact_carrier).isClosed
  have hcount : {b : P | (b, v) ∈ φ.target ∧ φ.symm (b, v) ∈ ⋃ D ∈ S, D.carrier}.Countable := by
    refine (hS.countable.biUnion fun D _ ↦ D.countable_plaque_inter_carrier hm hφ v).mono ?_
    rintro b ⟨hb, hbK⟩
    obtain ⟨D, hD, hbD⟩ := mem_iUnion₂.1 hbK
    exact mem_iUnion₂.2 ⟨D, hD, hb, hbD⟩
  -- The plaque at `v` is uncountable, so it has a point outside the discs of `S`.
  obtain ⟨a, ha, haK⟩ := (hcount.dense_compl ℝ).inter_open_nonempty _ Metric.isOpen_ball
    ⟨a₀, Metric.mem_ball_self hr⟩
  have hat : (a, v) ∈ φ.target := htarget ▸ mk_mem_prod ha hv
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1
    (φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_target hK.isOpen_compl) (a, v)
    ⟨hat, fun h ↦ haK ⟨hat, h⟩⟩
  refine ⟨a, δ / 2, half_pos hδ, Subset.trans ?_ hsub⟩
  rw [← ball_prod_same]
  exact prod_mono (Metric.ball_subset_ball (half_le_self hδ.le))
    (Metric.closedBall_subset_ball (half_lt_self hδ))

/-- A point `x` of an open set `W` has a neighbourhood `t` such that, for every finite set `S` of
discs, finitely many pairwise disjoint discs in `W`, disjoint from the discs of `S`, meet every
leaf through `t`. -/
private theorem exists_finite_hits_nhds [Nontrivial P]
    [FiniteDimensional ℝ Q] [T2Space M] (hm : 1 ≤ m)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    (hchart : ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m,
      F.IsFoliationChart ψ ∧ x ∈ ψ.source) :
    ∃ t ∈ 𝓝 x, ∀ S : Set (Disc F P Q m), S.Finite → ∃ T : Set (Disc F P Q m), T.Finite ∧
      (∀ D ∈ T, D.carrier ⊆ W ∧ ∀ D' ∈ S, Disjoint D.carrier D'.carrier) ∧
      T.PairwiseDisjoint carrier ∧ Hits T t := by
  obtain ⟨ψ, hψ, hxψ⟩ := hchart
  obtain ⟨φ, ⟨hφ, hxφ, ⟨r, hr, hball⟩, -, -⟩, hφW⟩ :=
    (F.nhds_basis_isFoliationChart_of_map_mfderiv_eq_ker_snd hψ.map_mfderiv_distribution
      hxψ).mem_iff.1 (hW.mem_nhds hx)
  rw [← Prod.eta (φ x), ← ball_prod_same] at hball
  refine ⟨φ.source ∩ φ ⁻¹' (univ ×ˢ Metric.ball (φ x).2 (r / 2)),
    (φ.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_source
      (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
      ⟨hxφ, mem_univ _, Metric.mem_ball_self (half_pos hr)⟩, fun S hS ↦ ?_⟩
  let G : Set (P × Q) := φ.target ∩ φ.symm ⁻¹' (⋃ D ∈ S, D.carrier)ᶜ
  have hbox (v : Q) (hv : v ∈ Metric.closedBall (φ x).2 (r / 2)) : ∃ (a : P), ∃ ε > 0,
      Metric.ball a ε ×ˢ Metric.closedBall v ε ⊆ G :=
    exists_ball_prod_closedBall_subset hm hφ hr hball hS
      (Metric.closedBall_subset_ball (half_lt_self hr) hv)
  choose! a ε hε hsub using hbox
  -- Finitely many of the transverse balls cover, and their discs can be put at distinct heights.
  obtain ⟨t, ht, hcov⟩ := (isCompact_closedBall (φ x).2 (r / 2)).elim_nhds_subcover
    (fun v ↦ Metric.ball v (ε v)) fun v hv ↦ Metric.ball_mem_nhds v (hε v hv)
  obtain ⟨b, hbinj, hb⟩ := exists_injective_forall_mem_of_forall_infinite fun v : t ↦
    infinite_of_mem_nhds (a v) (Metric.ball_mem_nhds _ (hε v (ht v v.property)))
  have hdisc (v : t) : {b v} ×ˢ Metric.closedBall (v : Q) (ε v) ⊆ G :=
    (prod_mono (singleton_subset_iff.2 (hb v)) subset_rfl).trans (hsub v (ht v v.property))
  let D (v : t) : Disc F P Q m :=
    ⟨φ, hφ, b v, v, ε v, hε v (ht v v.property), (hdisc v).trans inter_subset_left⟩
  refine ⟨range D, finite_range D, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨?_, fun D' hD' ↦ disjoint_left.2 ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hφW (φ.map_target (hdisc v hw).1)
    · rintro _ ⟨w, hw, rfl⟩ h
      exact (hdisc v hw).2 (mem_biUnion hD' h)
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hvw
    exact disjoint_carrier rfl fun h ↦ hvw (congrArg D (hbinj h))
  · rintro y ⟨hy, -, hy2⟩
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (hcov (Metric.ball_subset_closedBall hy2))
    have hyb : (b ⟨v, hv⟩, (φ y).2) ∈ {b ⟨v, hv⟩} ×ˢ Metric.closedBall v (ε v) :=
      ⟨rfl, Metric.ball_subset_closedBall hyv⟩
    have hmem : (b ⟨v, hv⟩, (φ y).2) ∈ φ.target := (hdisc ⟨v, hv⟩ hyb).1
    have hr : φ (φ.symm (b ⟨v, hv⟩, (φ y).2)) = (b ⟨v, hv⟩, (φ y).2) := φ.right_inv hmem
    exact ⟨D ⟨v, hv⟩, mem_range_self _, (φ y).2, hyv,
      hφ.sameLeaf_of_snd_eq hm hy (φ.map_target hmem) (by rw [hr])⟩

/-- Finitely many disjoint discs in an open set `W`, avoiding a given finite union of discs, meet
every leaf through a given compact subset of `W`. -/
private theorem exists_finite_hits_of_isCompact [Nontrivial P]
    [FiniteDimensional ℝ Q] [T2Space M] (hm : 1 ≤ m)
    (hchart : ∀ x, ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m,
      F.IsFoliationChart ψ ∧ x ∈ ψ.source)
    {W C : Set M} (hW : IsOpen W) (hC : IsCompact C) (hCW : C ⊆ W)
    {S : Set (Disc F P Q m)} (hS : S.Finite) :
    ∃ T : Set (Disc F P Q m), T.Finite ∧
      (∀ D ∈ T, D.carrier ⊆ W ∧ ∀ D' ∈ S, Disjoint D.carrier D'.carrier) ∧
      T.PairwiseDisjoint carrier ∧ Hits T C := by
  refine hC.induction_on (p := fun C ↦ ∀ S : Set (Disc F P Q m), S.Finite →
    ∃ T : Set (Disc F P Q m), T.Finite ∧
      (∀ D ∈ T, D.carrier ⊆ W ∧ ∀ D' ∈ S, Disjoint D.carrier D'.carrier) ∧
      T.PairwiseDisjoint carrier ∧ Hits T C) ?_ ?_ ?_ ?_ S hS
  · exact fun S _ ↦ ⟨∅, finite_empty, by simp, pairwiseDisjoint_empty, by simp [Hits]⟩
  · intro s t hst ih S hS
    obtain ⟨T, h1, h2, h3, h4⟩ := ih S hS
    exact ⟨T, h1, h2, h3, fun y hy ↦ h4 y (hst hy)⟩
  · intro s t ihs iht S hS
    obtain ⟨T, h1, h2, h3, h4⟩ := ihs S hS
    obtain ⟨T', h1', h2', h3', h4'⟩ := iht _ (hS.union h1)
    refine ⟨T ∪ T', h1.union h1', ?_, pairwiseDisjoint_union.2 ⟨h3, h3', fun D hD D' hD' _ ↦
      ((h2' D' hD').2 D (.inr hD)).symm⟩, ?_⟩
    · rintro D (hD | hD)
      exacts [h2 D hD, ⟨(h2' D hD).1, fun D' hD' ↦ (h2' D hD).2 D' (.inl hD')⟩]
    · rintro y (hy | hy)
      · obtain ⟨D, hD, h⟩ := h4 y hy
        exact ⟨D, .inl hD, h⟩
      · obtain ⟨D, hD, h⟩ := h4' y hy
        exact ⟨D, .inr hD, h⟩
  · intro x hx
    obtain ⟨t, ht, h⟩ := exists_finite_hits_nhds hm hW (hCW hx) (hchart x)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩

/-- A finite set of pairwise disjoint discs extends to one meeting every leaf through a compact
set `C`, all new discs lying in a given neighbourhood `W` of `C`. -/
private theorem exists_superset_hits_of_isCompact [Nontrivial P]
    [FiniteDimensional ℝ Q] [T2Space M] (hm : 1 ≤ m)
    (hchart : ∀ x, ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m,
      F.IsFoliationChart ψ ∧ x ∈ ψ.source)
    {W C : Set M} (hW : IsOpen W) (hC : IsCompact C) (hCW : C ⊆ W)
    {S : Set (Disc F P Q m)} (hS : S.Finite) (hSd : S.PairwiseDisjoint carrier) :
    ∃ T : Set (Disc F P Q m), T.Finite ∧ T.PairwiseDisjoint carrier ∧ S ⊆ T ∧
      (∀ D ∈ T, D ∈ S ∨ D.carrier ⊆ W) ∧ Hits T C := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_finite_hits_of_isCompact hm hchart hW hC hCW hS
  refine ⟨S ∪ T, hS.union h1, pairwiseDisjoint_union.2
    ⟨hSd, h3, fun D hD D' hD' _ ↦ ((h2 D' hD').2 D hD).symm⟩, subset_union_left, ?_,
    fun y hy ↦ ?_⟩
  · rintro D (hD | hD)
    exacts [.inl hD, .inr (h2 D hD).1]
  · obtain ⟨D, hD, hyD⟩ := h4 y hy
    exact ⟨D, .inr hD, hyD⟩

/-- Given a countable open cover `W` with a shrinking to compact sets `C i ⊆ W i` that still cover,
there is a family of pairwise disjoint discs meeting every leaf, each assigned to an index `i` with
the disc contained in `W i`, such that every index has finitely many discs. -/
private theorem exists_pairwiseDisjoint_hits_univ [Nontrivial P]
    [FiniteDimensional ℝ Q] [T2Space M] (hm : 1 ≤ m)
    (hchart : ∀ x, ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m,
      F.IsFoliationChart ψ ∧ x ∈ ψ.source)
    [Countable α] {W C : α → Set M} (hW : ∀ i, IsOpen (W i)) (hC : ∀ i, IsCompact (C i))
    (hCW : ∀ i, C i ⊆ W i) (hcov : ⋃ i, C i = univ) :
    ∃ (T : Set (Disc F P Q m)) (c : T → α), T.PairwiseDisjoint carrier ∧ Hits T univ ∧
      (∀ D : T, D.val.carrier ⊆ W (c D)) ∧ ∀ i, (c ⁻¹' {i}).Finite := by
  obtain ⟨e, he⟩ := exists_injective_nat α
  -- Process the indices one at a time, keeping a finite set of pairwise disjoint discs.
  let Good := {T : Set (Disc F P Q m) // T.Finite ∧ T.PairwiseDisjoint carrier}
  have hstep (N : ℕ) (S : Good) : ∃ T : Good, S.val ⊆ T.val ∧
      (∀ D ∈ T.val, D ∈ S.val ∨ ∃ i, e i = N ∧ D.carrier ⊆ W i) ∧
      ∀ i, e i = N → Hits T.val (C i) := by
    by_cases h : ∃ i, e i = N
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨T, h1, h2, h3, h4, h5⟩ := exists_superset_hits_of_isCompact hm hchart (hW i) (hC i)
        (hCW i) S.property.1 S.property.2
      exact ⟨⟨T, h1, h2⟩, h3, fun D hD ↦ (h4 D hD).imp_right fun h ↦ ⟨i, rfl, h⟩,
        fun j hj ↦ he hj ▸ h5⟩
    · exact ⟨S, subset_rfl, fun D hD ↦ .inl hD, fun i hi ↦ (h ⟨i, hi⟩).elim⟩
  choose next hsub hnew hhit using hstep
  let U (N : ℕ) : Good := Nat.rec ⟨∅, finite_empty, pairwiseDisjoint_empty⟩ next N
  have hU (N : ℕ) : U (N + 1) = next N (U N) := rfl
  have hmono : Monotone fun N ↦ (U N).val := monotone_nat_of_le_succ fun N ↦ hU N ▸ hsub N _
  have horigin (N : ℕ) : ∀ D ∈ (U N).val, ∃ i, D ∈ (U (e i + 1)).val ∧ D.carrier ⊆ W i := by
    induction N with
    | zero => exact fun D hD ↦ hD.elim
    | succ N ih =>
      intro D hD
      obtain h | ⟨i, rfl, hi⟩ := hnew N (U N) D (hU N ▸ hD)
      exacts [ih D h, ⟨i, hD, hi⟩]
  have hc (D : ↥(⋃ N, (U N).val)) :
      ∃ i, D.val ∈ (U (e i + 1)).val ∧ D.val.carrier ⊆ W i := by
    obtain ⟨N, hN⟩ := mem_iUnion.1 D.property
    exact horigin N D hN
  choose c hcU hcW using hc
  refine ⟨⋃ N, (U N).val, c, (pairwiseDisjoint_iUnion hmono.directed_le).2 fun N ↦
    (U N).property.2, fun y _ ↦ ?_, hcW, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ y)
    obtain ⟨D, hD, h⟩ := hhit (e i) (U (e i)) i rfl y hi
    exact ⟨D, mem_iUnion.2 ⟨e i + 1, hU _ ▸ hD⟩, h⟩
  · refine Finite.of_finite_image (f := Subtype.val) ((U (e i + 1)).property.1.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨D, rfl, rfl⟩
    exact hcU D

/-- The relative interior of a closed disc thickens to the domain of a foliation chart onto an open
box, with compact closure inside a given neighbourhood of the closed disc. -/
private theorem exists_box [FiniteDimensional ℝ Q] [T2Space M]
    (D : Disc F P Q m) {O : Set M} (hO : IsOpen O) (hDO : D.carrier ⊆ O) :
    ∃ φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m, F.IsFoliationChart φ ∧
      (∃ r > 0, φ.target = Metric.ball D.fst r ×ˢ Metric.ball D.center D.radius) ∧
      closure φ.source ⊆ D.chart.source ∩ O ∧ IsCompact (closure φ.source) ∧
      (φ : M → P × Q) = D.chart ∧ ∀ w ∈ φ.target, D.chart.symm w ∈ φ.source := by
  have : FiniteDimensional ℝ P := D.isFoliationChart.finiteDimensional ⟨_, D.chart.map_target
    (D.subset_target (mk_mem_prod rfl (Metric.mem_closedBall_self D.radius_pos.le)))⟩
  have hG : IsOpen (D.chart.target ∩ D.chart.symm ⁻¹' O) :=
    D.chart.symm.contMDiffOn.continuousOn.isOpen_inter_preimage D.chart.open_target hO
  obtain ⟨u, w, hu, -, hau, hvw, huw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall D.center D.radius) hG
    fun z hz ↦ ⟨D.subset_target hz, hDO ⟨z, hz, rfl⟩⟩
  obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hu.mem_nhds (hau rfl))
  let B : Set (P × Q) := Metric.closedBall D.fst r ×ˢ Metric.closedBall D.center D.radius
  have hB : B ⊆ D.chart.target ∩ D.chart.symm ⁻¹' O := (prod_mono hru hvw).trans huw
  have hbB : Metric.ball D.fst r ×ˢ Metric.ball D.center D.radius ⊆ B :=
    prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hbt := hbB.trans (hB.trans inter_subset_left)
  let φ := D.chart.restrTarget _ (Metric.isOpen_ball.prod Metric.isOpen_ball :
    IsOpen (Metric.ball D.fst r ×ˢ Metric.ball D.center D.radius))
  have hφ : F.IsFoliationChart φ := F.isFoliationChart_restrTarget_of_map_mfderiv_eq_ker_snd _
    D.isFoliationChart.map_mfderiv_distribution (convex_ball _ _) Metric.isOpen_ball
      Metric.isOpen_ball hbt
  have htarget : φ.target = Metric.ball D.fst r ×ˢ Metric.ball D.center D.radius :=
    (D.chart.restrTarget_target _).trans (inter_eq_right.2 hbt)
  have hsource := D.chart.restrTarget_source (Metric.isOpen_ball.prod Metric.isOpen_ball :
    IsOpen (Metric.ball D.fst r ×ˢ Metric.ball D.center D.radius))
  have hcompact : IsCompact (D.chart.symm '' B) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (D.chart.symm.contMDiffOn.continuousOn.mono (hB.trans inter_subset_left))
  have hcl : closure φ.source ⊆ D.chart.symm '' B := by
    refine closure_minimal (fun y hy ↦ ?_) hcompact.isClosed
    rw [hsource] at hy
    exact ⟨D.chart y, hbB hy.2, D.chart.left_inv hy.1⟩
  refine ⟨φ, hφ, ⟨r, hr, htarget⟩, hcl.trans ?_, hcompact.of_isClosed_subset isClosed_closure hcl,
    D.chart.coe_restrTarget _, fun w hw ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨D.chart.map_target (hB hz).1, (hB hz).2⟩
  · have hw' : w ∈ D.chart.target := (hB (hbB (htarget ▸ hw))).1
    have hr : D.chart (D.chart.symm w) = w := D.chart.right_inv hw'
    rw [hsource, mem_inter_iff, mem_preimage, hr]
    exact ⟨D.chart.map_target hw', htarget ▸ hw⟩

end Disc

/-! ### Existence -/

/-- **Disjoint foliation charts meeting every leaf exist** (Hilsum–Skandalis, Lemme 2). On a
Hausdorff σ-compact manifold with boundaryless finite-dimensional model, a foliation of positive
rank and class `C^n` has a countable, locally finite family of `C^m` foliation charts, for
`m : ℕ∞` with `1 ≤ m ≤ n`, with compact and pairwise disjoint closures of the chart domains, such
that every leaf meets one of the domains. The regularity `m` is finite or `∞`, also when `n = ω`.
The rank must be positive, see `TauCeti.Foliation.not_isDisjointChartFamily_ofSubmodule_bot`. -/
theorem exists_isDisjointChartFamily [T2Space M] [SigmaCompactSpace M]
    [I.Boundaryless] [FiniteDimensional ℝ Q] (F : Foliation I n M k) (hk : 0 < k) {m : ℕ∞}
    (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) ≤ n)
    (hP : finrank ℝ P = k) (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) :
    ∃ (α : Type) (_ : Countable α) (φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m),
      F.IsDisjointChartFamily φ := by
  have hm' : (1 : ℕ∞ω) ≤ m := by exact_mod_cast hm
  have : Nontrivial P := nontrivial_of_finrank_pos (R := ℝ) (hP ▸ hk)
  have : FiniteDimensional ℝ P := .of_finrank_pos (hP ▸ hk)
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  -- A countable locally finite cover by relatively compact open sets `W i`, shrunk to `C i`.
  obtain ⟨β, _, ψ, hψ, hψc⟩ := F.exists_isGoodFoliationCover hm hmn hP hPQ
  obtain ⟨V, hV, -, hVψ⟩ := exists_iUnion_eq_closure_subset (fun i ↦ (ψ i).open_source)
    (fun x ↦ hψ.locallyFinite.point_finite x) hψ.iUnion_source
  obtain ⟨T, c, hdisj, hhit, hcW, hcfin⟩ := Disc.exists_pairwiseDisjoint_hits_univ (F := F) hm'
    (fun x ↦ (mem_iUnion.1 (hψ.iUnion_source.symm ▸ mem_univ x)).imp' ψ fun i hi ↦
      ⟨hψ.isFoliationChart i, hi⟩)
    (fun i ↦ (ψ i).open_source)
    (fun i ↦ (hψc i).of_isClosed_subset isClosed_closure ((hVψ i).trans subset_closure)) hVψ
    (univ_subset_iff.1 (hV ▸ iUnion_mono fun i ↦ subset_closure))
  have hfin : LocallyFinite fun D : T ↦ (ψ (c D)).source := fun x ↦ by
    obtain ⟨N, hN, hNf⟩ := hψ.locallyFinite x
    exact ⟨N, hN, (hNf.preimage' fun i _ ↦ hcfin i)⟩
  -- Thicken the relative interiors of the discs to open boxes with disjoint closures.
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨δ, hδ, hδd⟩ := (hfin.subset hcW).exists_cthickenings_pairwiseDisjoint
    (K := fun D : T ↦ D.val.carrier) (fun D ↦ D.val.isCompact_carrier)
    fun D D' h ↦ hdisj D.property D'.property (Subtype.coe_ne_coe.2 h)
  choose φ hφ hbox hcl hcomp hcoe hsource using fun D : T ↦
    D.val.exists_box (Metric.isOpen_thickening.inter (ψ (c D)).open_source)
      (subset_inter (Metric.self_subset_thickening (hδ D) _) (hcW D))
  have hclδ (D : T) : closure (φ D).source ⊆ Metric.cthickening (δ D) D.val.carrier :=
    (hcl D).trans (inter_subset_right.trans
      (inter_subset_left.trans (Metric.thickening_subset_cthickening _ _)))
  have hTc : Countable T := countable_univ_iff.1 <| hfin.countable_univ fun D ↦
    ⟨_, hcW D D.val.center_mem_carrier⟩
  obtain ⟨e, he⟩ := exists_injective_nat T
  let σ := (Equiv.ofInjective e he).symm
  refine ⟨range e, inferInstance, fun i ↦ φ (σ i), fun i ↦ hφ _, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ hcomp _, ?_, ?_, fun x ↦ ?_⟩
  · obtain ⟨r, hr, h⟩ := hbox (σ i)
    exact ⟨_, _, r, hr, _, (σ i).val.radius_pos, h⟩
  · exact ⟨_, (σ i).val.isFoliationChart, (hcl _).trans inter_subset_left,
      fun y _ ↦ congrFun (hcoe _) y⟩
  · exact (hfin.subset fun D ↦ subset_closure.trans
      ((hcl D).trans (inter_subset_right.trans inter_subset_right))).comp_injective σ.injective
  · exact fun i j hij ↦ (hδd (σ.injective.ne hij)).mono (hclδ _) (hclδ _)
  · obtain ⟨D, hD, v, hv, h⟩ := hhit x (mem_univ x)
    obtain ⟨r, hr, hbox⟩ := hbox ⟨D, hD⟩
    refine ⟨σ.symm ⟨D, hD⟩, D.chart.symm (D.fst, v), ?_, mem_leaf.2 h⟩
    rw [σ.apply_symm_apply]
    exact hsource _ _ (hbox ▸ ⟨Metric.mem_ball_self hr, hv⟩)

/-- **Positive rank is needed.** The foliation of a nontrivial normed space by its points, of rank
`0`, has no disjoint chart family: the chart domains would cover the space, so by connectedness
one of them would be the whole space, which is not compact. -/
theorem not_isDisjointChartFamily_ofSubmodule_bot [Nontrivial E] (hn : 1 ≤ n)
    (φ : α → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, P × Q) E (P × Q) m) :
    ¬ (ofSubmodule (⊥ : Submodule ℝ E) hn).IsDisjointChartFamily φ := by
  intro h
  have hcov (x : E) : ∃ i, x ∈ (φ i).source := by
    obtain ⟨i, y, hy, hyx⟩ := h.exists_mem_leaf x
    rw [leaf_ofSubmodule, mem_ofPred_eq, Submodule.mem_bot, sub_eq_zero] at hyx
    exact ⟨i, hyx ▸ hy⟩
  obtain ⟨i, hi⟩ := hcov 0
  have huniv := univ_subset_iff.1 <| isPreconnected_univ.subset_of_subset_iUnion
    (fun j ↦ (φ j).open_source)
    (fun _ _ hij ↦ (h.pairwise_disjoint_closure hij).mono subset_closure subset_closure)
    (fun x _ ↦ mem_iUnion.2 (hcov x)) ⟨0, mem_univ _, hi⟩
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  exact noncompact_univ E (by simpa [huniv] using h.isCompact_closure i)

end TauCeti.Foliation
