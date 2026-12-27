/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Graft
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import TauCeti.MeasureTheory.Measure.LiminfUnion

/-!
# Weak convergence of locally finite plane-tree laws

This module characterizes weak convergence of probability measures on locally finite plane trees by
convergence on truncation cylinders. The local topology is developed separately in
`TauCeti.Combinatorics.Tree.Plane.LocalTopology`; this module adds the measure-theoretic interface.

When the limit law is carried by the trees with at most one ray, as is the law of a tree with one
infinite spine, there is a second criterion, due to Abraham and Delmas. It involves the masses of
the finite trees `t` and of the sets `𝕋(t, x)` of trees obtained by grafting a tree at a leaf `x` of
a finite tree `t` (`TauCeti.LocallyFiniteTree.graftSet`), and for the latter it only asks for a
lower bound.

## Main statements

* `TauCeti.LocallyFiniteTree.tendsto_iff_forall_tendsto_truncate`: bundled probability measures
  converge weakly along a filter exactly when every `ℝ≥0`-valued truncation cylinder probability
  converges.
* `TauCeti.tendsto_integral_iff_truncate`: for raw probability laws, convergence along a filter of
  the integrals of all bounded continuous real functions is equivalent to convergence of every
  `ℝ≥0∞`-valued truncation-cylinder probability. Specializing to `atTop` gives the sequence
  statement.
* `TauCeti.tendsto_integral_of_le_liminf_graftSet`: **the grafting criterion**. If the limit law is
  carried by the trees with at most one ray, the laws converge in distribution as soon as the mass
  of every finite tree converges and the lower limit of the masses of every `𝕋(t, x)` is at least
  its mass for the limit law.
* `TauCeti.tendsto_integral_iff_graftSet`: under the same assumption on the limit law, convergence
  in distribution is equivalent to convergence of the masses of all finite trees and of all
  `𝕋(t, x)`.

No countability assumption is made on the filters: there are only countably many truncation
cylinders, so the convergence of their masses is itself described by a countably generated filter.

The raw and bundled criteria are connected by the general measure bridges in
`TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic`.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, §3.1.1, equations (21)–(22), p. 15, and Proposition 3.3, p. 16.
-/

public section

namespace TauCeti

open Filter Topology MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LocallyFiniteTree

/-- **Truncation criterion for weak convergence of bundled probability laws**: bundled
probability measures on locally finite plane trees converge weakly along a filter exactly when the
probabilities of every truncation cylinder `{T | T.truncate h = t}` converge. These bundled
probabilities take values in `ℝ≥0`; use
`MeasureTheory.Measure.tendsto_toProbabilityMeasure_apply_iff` to translate a raw law's values in
`ℝ≥0∞`. The filter `atTop` recovers the sequence formulation. -/
theorem tendsto_iff_forall_tendsto_truncate {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure LocallyFiniteTree} {ν : ProbabilityMeasure LocallyFiniteTree} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ (h : ℕ) (t : PlaneTree Unit),
        Tendsto (fun i ↦ μ i {T : LocallyFiniteTree | T.truncate h = t}) l
          (𝓝 (ν {T : LocallyFiniteTree | T.truncate h = t})) := by
  constructor
  · intro h height t
    exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h
      (isClopen_setOf_truncate_eq height t)
  · intro h
    -- `L` is the coarsest filter along which the mass of every truncation cylinder tends to that
    -- of `ν`. It is countably generated, so the π-system criterion shows that it converges to `ν`.
    let L := ⨅ p : ℕ × PlaneTree Unit,
      comap (fun m : ProbabilityMeasure LocallyFiniteTree ↦ m {T | T.truncate p.1 = p.2})
        (𝓝 (ν {T | T.truncate p.1 = p.2}))
    suffices hL : Tendsto id L (𝓝 ν) from
      hL.comp (tendsto_iInf.2 fun p ↦ tendsto_comap_iff.2 (h p.1 p.2))
    apply isPiSystem_range_setOf_truncate_eq.tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro _ ⟨⟨height, t⟩, rfl⟩
      exact measurableSet_setOf_truncate_eq height t
    · intro u hu T hT
      have hb := countable_and_isTopologicalBasis_range_setOf_truncate_eq.2
      obtain ⟨s, hs, hTs, hsu⟩ := hb.isOpen_iff.1 hu T hT
      exact ⟨s, hs, (hb.isOpen hs).mem_nhds hTs, hsu⟩
    · rintro _ ⟨p, rfl⟩
      exact tendsto_iInf' p tendsto_comap

end LocallyFiniteTree

/-- **Convergence in distribution through truncations** (Abraham–Delmas, (21)–(22)): raw
probability measures `μ i` on locally finite plane trees converge in distribution to `μ₀` along a
filter exactly when the mass of every truncation cylinder `{T | T.truncate h = t}` converges to its
mass for `μ₀`. Along a nontrivial filter, either side forces `μ₀` to be a probability measure.
The test-integral and raw cylinder forms are translated through the bundled-law theorem
`LocallyFiniteTree.tendsto_iff_forall_tendsto_truncate`; unlike bundled probabilities in `ℝ≥0`, raw
cylinder values lie in `ℝ≥0∞`. The filter `atTop` recovers the sequence formulation. -/
theorem tendsto_integral_iff_truncate {ι : Type*} {l : Filter ι}
    (μ : ι → Measure LocallyFiniteTree) (μ₀ : Measure LocallyFiniteTree)
    [∀ i : ι, IsProbabilityMeasure (μ i)] :
    (∀ g : LocallyFiniteTree →ᵇ ℝ,
        Tendsto (fun i : ι ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂μ₀))) ↔
      ∀ (h : ℕ) (t : PlaneTree Unit),
        Tendsto (fun i : ι ↦ μ i {T : LocallyFiniteTree | T.truncate h = t}) l
          (𝓝 (μ₀ {T : LocallyFiniteTree | T.truncate h = t})) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  by_cases hμ₀ : IsProbabilityMeasure μ₀
  swap
  · -- the cylinder at height `0` is the whole space, so both sides force `μ₀` to have mass `1`
    refine iff_of_false (fun h ↦ hμ₀ ⟨?_⟩) fun h ↦ hμ₀ ⟨?_⟩
    · have h1 : μ₀.real Set.univ = 1 := by simpa [eq_comm] using h (.const _ 1)
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    · simpa [eq_comm] using h 0 (.leaf ())
  rw [← Measure.tendsto_toProbabilityMeasure_iff_forall_integral_tendsto,
    LocallyFiniteTree.tendsto_iff_forall_tendsto_truncate]
  simp only [Measure.tendsto_toProbabilityMeasure_apply_iff]

/-! ### The grafting criterion -/

namespace LocallyFiniteTree

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure LocallyFiniteTree}
  {μ₀ : Measure LocallyFiniteTree}

/-- The singletons of finite trees and the sets `𝕋(t, x)`, for a finite tree `t` and a leaf `x` of
`t` of depth `h`. -/
private def graftSetsAt (h : ℕ) : Set (Set LocallyFiniteTree) :=
  Set.range (fun t : PlaneTree Unit ↦ {t.toLocallyFinite}) ∪
    Set.range fun p : {p : PlaneTree Unit × List ℕ //
      p.2 ∈ p.1.vertices ∧ p.1.degreeAt p.2 = 0 ∧ p.2.length = h} ↦
        p.val.1.toLocallyFinite.graftSet p.val.2

/-- Two distinct members of `graftSetsAt h` have at most one common element, which is a finite
tree. -/
private theorem pairwise_graftSetsAt (h : ℕ) :
    (graftSetsAt h).Pairwise fun A B ↦
      (A ∩ B).Subsingleton ∧ A ∩ B ⊆ {T | T.IsFinite} := by
  intro A hA B hB hne
  rcases hA with ⟨t, rfl⟩ | ⟨⟨⟨t, x⟩, hx, _, hxh⟩, rfl⟩
  · exact ⟨Set.subsingleton_singleton.anti Set.inter_subset_left,
      Set.inter_subset_left.trans (Set.singleton_subset_iff.2 t.isFinite_toLocallyFinite)⟩
  rcases hB with ⟨s, rfl⟩ | ⟨⟨⟨s, y⟩, hy, _, hyh⟩, rfl⟩
  · exact ⟨Set.subsingleton_singleton.anti Set.inter_subset_right,
      Set.inter_subset_right.trans (Set.singleton_subset_iff.2 s.isFinite_toLocallyFinite)⟩
  dsimp only at hx hxh hy hyh ⊢
  by_cases hxy : x = y
  · -- two sets with the same `x` are equal or disjoint
    subst hxy
    rcases Set.eq_empty_or_nonempty
      (t.toLocallyFinite.graftSet x ∩ s.toLocallyFinite.graftSet x) with h0 | h0
    · simp [h0]
    · have h0' := Set.inter_comm _ _ ▸ h0
      exact absurd ((graftSet_subset_graftSet List.prefix_rfl h0').antisymm
        (graftSet_subset_graftSet List.prefix_rfl h0)) hne
  · have hxy' : ¬x <+: y := fun hp ↦ hxy (hp.eq_of_length (hxh.trans hyh.symm))
    have hyx' : ¬y <+: x := fun hp ↦ hxy (hp.eq_of_length (hyh.trans hxh.symm)).symm
    refine ⟨subsingleton_graftSet_inter_graftSet hxy' hyx', fun S hS ↦
      isFinite_of_mem_graftSet_inter_graftSet
        (t.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix x)
        (s.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix y) hxy' hyx' hS⟩

/-- The lower bound behind the grafting criterion, for the event that the truncation at height `h`
belongs to a set `S` of finite trees. Up to trees with several rays, this event is the countable
union of the members of `graftSetsAt h` that it contains. -/
private theorem measure_truncate_mem_le_liminf
    (hray : ∀ᵐ T ∂μ₀, {r | T.IsRay r}.Subsingleton)
    (hfin : ∀ t : PlaneTree Unit,
      Tendsto (fun i ↦ μ i {t.toLocallyFinite}) l (𝓝 (μ₀ {t.toLocallyFinite})))
    (hgraft : ∀ t : PlaneTree Unit, ∀ x ∈ t.vertices, t.degreeAt x = 0 →
      μ₀ (t.toLocallyFinite.graftSet x) ≤ l.liminf fun i ↦ μ i (t.toLocallyFinite.graftSet x))
    (h : ℕ) (S : Set (PlaneTree Unit)) :
    μ₀ {T | T.truncate h ∈ S} ≤ l.liminf fun i ↦ μ i {T | T.truncate h ∈ S} := by
  let 𝒜 : Set (Set LocallyFiniteTree) := {A ∈ graftSetsAt h | A ⊆ {T | T.truncate h ∈ S}}
  have hsub : ⋃₀ 𝒜 ⊆ {T | T.truncate h ∈ S} := Set.sUnion_subset fun A hA ↦ hA.2
  have hcover : {T | T.truncate h ∈ S} ≤ᵐ[μ₀] ⋃₀ 𝒜 := by
    filter_upwards [hray] with T hT hTS
    by_cases hTf : T.IsFinite
    · obtain ⟨t, rfl⟩ : T ∈ Set.range PlaneTree.toLocallyFinite := by
        rwa [PlaneTree.range_toLocallyFinite]
      exact ⟨_, ⟨.inl ⟨t, rfl⟩, Set.singleton_subset_iff.2 hTS⟩, rfl⟩
    · obtain ⟨t, x, hx, hx0, hxh, hTx⟩ := exists_mem_graftSet_of_not_isFinite hTf hT h
      refine ⟨_, ⟨.inr ⟨⟨⟨t, x⟩, hx, hx0, hxh⟩, rfl⟩, fun R hR ↦ ?_⟩, hTx⟩
      rwa [Set.mem_ofPred_eq, truncate_eq_of_mem_graftSet hR hxh.ge,
        ← truncate_eq_of_mem_graftSet hTx hxh.ge]
  refine (measure_mono_ae hcover).trans <| le_trans ?_ <|
    liminf_le_liminf (.of_forall fun i ↦ measure_mono hsub)
  refine Set.Countable.le_liminf_measure_sUnion_of_limsup_singleton_le
    (((Set.countable_range _).union (Set.countable_range _)).mono fun A hA ↦ hA.1) ?_ ?_ ?_
  · rintro _ ⟨⟨t, rfl⟩ | ⟨⟨⟨t, x⟩, -⟩, rfl⟩, -⟩
    · exact measurableSet_singleton _
    · exact measurableSet_graftSet _ x
  · rintro _ ⟨⟨t, rfl⟩ | ⟨⟨⟨t, x⟩, hx, hx0, -⟩, rfl⟩, -⟩
    · exact (le_liminf_iff).2 (tendsto_order.1 (hfin t)).1
    · exact hgraft t x hx hx0
  · intro A hA B hB hne
    obtain ⟨hsing, hfinite⟩ := pairwise_graftSetsAt h hA.1 hB.1 hne
    refine ⟨hsing.finite, fun T hT ↦ ?_⟩
    obtain ⟨t, rfl⟩ := PlaneTree.range_toLocallyFinite.ge (hfinite hT)
    exact (limsup_le_iff).2 (tendsto_order.1 (hfin t)).2

end LocallyFiniteTree

/-- **The grafting criterion for convergence in distribution** (Abraham–Delmas, Proposition 3.3).
Let `μ₀` be a probability law on locally finite plane trees carried by the trees with at most one
ray, that is, by the finite trees and the trees with exactly one infinite line of descent
(`LocallyFiniteTree.subsingleton_setOf_isRay_iff`). Probability laws `μ i` converge in distribution
to `μ₀` as soon as the mass of every finite tree `t` converges to its mass for `μ₀` and, for every
finite tree `t` and every leaf `x` of `t`, the lower limit of the masses of the set `𝕋(t, x)` of the
trees obtained by grafting a tree on `t` at `x` is at least its mass for `μ₀`.

Nothing is assumed on the trees that carry the laws `μ i`. -/
theorem tendsto_integral_of_le_liminf_graftSet {ι : Type*} {l : Filter ι}
    (μ : ι → Measure LocallyFiniteTree) (μ₀ : Measure LocallyFiniteTree)
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure μ₀]
    (hray : ∀ᵐ T ∂μ₀, {r | T.IsRay r}.Subsingleton)
    (hfin : ∀ t : PlaneTree Unit,
      Tendsto (fun i ↦ μ i {t.toLocallyFinite}) l (𝓝 (μ₀ {t.toLocallyFinite})))
    (hgraft : ∀ t : PlaneTree Unit, ∀ x ∈ t.vertices, t.degreeAt x = 0 →
      μ₀ (t.toLocallyFinite.graftSet x) ≤ l.liminf fun i ↦ μ i (t.toLocallyFinite.graftSet x))
    (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂μ₀)) := by
  refine (tendsto_integral_iff_truncate μ μ₀).2 (fun h t ↦ ?_) g
  have key := LocallyFiniteTree.measure_truncate_mem_le_liminf hray hfin hgraft h
  -- the lower bound for the complementary event is the upper bound for the event
  refine tendsto_measure_of_le_liminf_measure_of_limsup_measure_le subset_rfl subset_rfl (by simp)
    (key {t}) (limsup_measure_le_of_le_liminf_measure_compl ?_ (key {t}ᶜ))
  exact (LocallyFiniteTree.isClopen_setOf_truncate_eq h t).isOpen.measurableSet

/-- **The grafting characterization of convergence in distribution** (Abraham–Delmas,
Proposition 3.3): if the law `μ₀` is carried by the trees with at most one ray, then probability
laws `μ i` converge in distribution to `μ₀` exactly when the mass of every finite tree `t`, and the
mass of the set `𝕋(t, x)` for every finite tree `t` and every leaf `x` of `t`, converge to their
masses for `μ₀`. Along a nontrivial filter, either side forces `μ₀` to be a probability measure. -/
theorem tendsto_integral_iff_graftSet {ι : Type*} {l : Filter ι}
    (μ : ι → Measure LocallyFiniteTree) (μ₀ : Measure LocallyFiniteTree)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hray : ∀ᵐ T ∂μ₀, {r | T.IsRay r}.Subsingleton) :
    (∀ g : LocallyFiniteTree →ᵇ ℝ, Tendsto (fun i ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂μ₀))) ↔
      (∀ t : PlaneTree Unit,
        Tendsto (fun i ↦ μ i {t.toLocallyFinite}) l (𝓝 (μ₀ {t.toLocallyFinite}))) ∧
      ∀ t : PlaneTree Unit, ∀ x ∈ t.vertices, t.degreeAt x = 0 →
        Tendsto (fun i ↦ μ i (t.toLocallyFinite.graftSet x)) l
          (𝓝 (μ₀ (t.toLocallyFinite.graftSet x))) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  by_cases hμ₀ : IsProbabilityMeasure μ₀
  swap
  · -- the total masses converge on both sides, which forces `μ₀` to be a probability measure
    refine iff_of_false (fun h ↦ hμ₀ ⟨?_⟩) fun h ↦ hμ₀ ⟨?_⟩
    · simpa [eq_comm] using (tendsto_integral_iff_truncate μ μ₀).1 h 0 (.leaf ())
    · simpa [eq_comm] using h.2 (.leaf ()) [] (by simp) (by simp)
  constructor
  · intro h
    rw [← Measure.tendsto_toProbabilityMeasure_iff_forall_integral_tendsto] at h
    have hclopen {A : Set LocallyFiniteTree} (hA : IsClopen A) :
        Tendsto (fun i ↦ μ i A) l (𝓝 (μ₀ A)) :=
      (Measure.tendsto_toProbabilityMeasure_apply_iff μ μ₀ A).1
        (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hA)
    exact ⟨fun t ↦ hclopen (LocallyFiniteTree.isClopen_singleton_toLocallyFinite t),
      fun t x _ _ ↦ hclopen (LocallyFiniteTree.isClopen_graftSet
        (t.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix x))⟩
  · rintro ⟨hfin, hgraft⟩
    exact tendsto_integral_of_le_liminf_graftSet μ μ₀ hray hfin fun t x hx hx0 ↦
      (le_liminf_iff).2 (tendsto_order.1 (hgraft t x hx hx0)).1

end TauCeti
