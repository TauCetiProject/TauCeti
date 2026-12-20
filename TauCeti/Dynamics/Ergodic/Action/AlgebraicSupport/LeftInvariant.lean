/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Basic
public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Measure.Support.Projected
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# Left invariance of minimal supports

Inside an injective orbit chart, small translates of a positive piece
overlap it in positive measure. Minimality extends this overlap to
the entire algebraic set. The stabilizer is therefore open.
-/

public section

open TauCeti Filter MeasureTheory MulAction Set
open scoped Topology Pointwise symmDiff

/-- The image of a relatively open part of a closed set is measurable. -/
theorem Continuous.measurableSet_image_inter_open {G X : Type*}
    [TopologicalSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {π : G → X} (hπ : Continuous π) {M V : Set G} (hM : IsClosed M) (hV : IsOpen V) :
    MeasurableSet (π '' (M ∩ V)) := by
  have := (hM.isLocallyClosed.inter hV.isLocallyClosed).locallyCompactSpace
  have hs : IsSigmaCompact (M ∩ V) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hK, he⟩ := hs.image hπ
  rw [← he]
  exact MeasurableSet.iUnion fun n ↦ (hK n).measurableSet

namespace MvPolynomial

section

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]

/-- A discrete point stabilizer makes the orbit map locally injective. -/
theorem exists_injOn_smul_nhds [IsTopologicalGroup G] (x : X)
    [DiscreteTopology (stabilizer G x)] (a : G) :
    ∃ V ∈ 𝓝 a, InjOn (fun g : G ↦ g • x) V := by
  have hd : IsDiscrete (stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology (stabilizer G x)))
  obtain ⟨W, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1
    (stabilizer G x).one_mem
  have h1 : 1 ∈ W := (show (1 : G) ∈ W ∩ stabilizer G x by rw [he]; rfl).1
  have h : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) := by fun_prop
  obtain ⟨U, hu, V, hv, hs⟩ := mem_nhds_prod_iff.mp
    ((h.tendsto (a, a)) (show W ∈ 𝓝 (a⁻¹ * a) by simpa using ho.mem_nhds h1))
  refine ⟨U ∩ V, inter_mem hu hv, ?_⟩
  intro g hg k hk heq
  change g • x = k • x at heq
  have hm : g⁻¹ * k ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, ← heq, inv_smul_smul]
  have hw : g⁻¹ * k ∈ W := hs (show (g, k) ∈ U ×ˢ V from ⟨hg.1, hk.2⟩)
  apply inv_mul_eq_one.mp
  change g⁻¹ * k ∈ ({1} : Set G)
  rw [← he]
  exact ⟨hw, hm⟩

variable [TopologicalSpace X] [ContinuousSMul G X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
  [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SMulInvariantMeasure G X ν]

variable (G) in
/-- All sufficiently small translates of a positive set overlap that set
in positive measure. -/
theorem eventually_measure_inter_preimage_ne_zero
    {S : Set X} (hS : MeasurableSet S) (hp : ν S ≠ 0) :
    ∀ᶠ u : G in 𝓝 1, ν (S ∩ (fun x ↦ u • x) ⁻¹' S) ≠ 0 := by
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  have hf (g : G) : MeasurePreserving (F g) ν ν := measurePreserving_smul g ν
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (F.continuous.tendsto 1)
    (.of_forall hf) (hf 1) hS.nullMeasurableSet (measure_ne_top ν S)
  filter_upwards [ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hp))] with g hg
  intro he
  apply hg.not_ge
  apply measure_mono_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with x hx hxS
  exact Or.inr ⟨show (1 : G) • x ∈ S by rwa [one_smul], fun h ↦ hx ⟨hxS, h⟩⟩

end

namespace MinimalSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : MinimalSupport c x ν M) (ha : HasAlgebraicTranslates c) (hc : Continuous c)
  (U : Subgroup G) [SMulInvariantMeasure U X ν]

include hM ha hc

/-- Small elements of the acting group preserve the minimal support. -/
theorem eventually_mapsTo : ∀ᶠ u : U in 𝓝 1, MapsTo (fun y ↦ u.val * y) M M := by
  let π : G → X := fun g ↦ g • x
  have hπ : Continuous π := continuous_id.smul continuous_const
  obtain ⟨a, h⟩ :=
    essentialLifts_nonempty π ν M (HereditarilyLindelofSpace.isLindelof _) hM.positive
  obtain ⟨W, hw, hi⟩ := exists_injOn_smul_nhds x a
  have hf : Continuous (fun p : U × G ↦ p.1.val * p.2) := by fun_prop
  obtain ⟨D, hd, V, hv, hs⟩ := mem_nhds_prod_iff.mp
    ((hf.tendsto (1, a)) (show W ∈ 𝓝 ((1 : U).val * a) by simpa using hw))
  have hs' (u : U) (hu : u ∈ D) (y : G) (hy : y ∈ interior V) : u.val * y ∈ W :=
    hs (show (u, y) ∈ D ×ˢ V from ⟨hu, interior_subset hy⟩)
  have hvw : interior V ⊆ W := fun y hy ↦ by
    simpa using hs' 1 (mem_of_mem_nhds hd) y hy
  let S := π '' (M ∩ interior V)
  have hS : MeasurableSet S := hπ.measurableSet_image_inter_open
    (hM.algebraic.isClosed hc) isOpen_interior
  have hp : ν S ≠ 0 :=
    ((mem_essentialLifts_iff π ν M).mp h).2 _ (interior_mem_nhds.mpr hv)
  filter_upwards [hd, eventually_measure_inter_preimage_ne_zero U hS hp] with u hu hpos
  have hr : ν (π '' (M ∩ (fun y ↦ u.val * y * 1) ⁻¹' M)) ≠ 0 := by
    apply mt (measure_mono_null _)
    · exact hpos
    rintro _ ⟨⟨b, ⟨hb, hbV⟩, rfl⟩, ⟨z, ⟨hz, hzV⟩, hz'⟩⟩
    have he : z = u.val * b := hi (hvw hzV) (hs' u hu b hbV)
      (show z • x = (u.val * b) • x by rw [mul_smul]; exact hz')
    exact ⟨b, ⟨hb, show u.val * b * 1 ∈ M by rw [mul_one, ← he]; exact hz⟩, rfl⟩
  simpa only [mul_one] using hM.mapsTo_of_positive ha u.val 1 hr

/-- Connectedness extends local invariance to all elements of the acting group. -/
theorem mul_mem [ConnectedSpace U] {u : G} (hu : u ∈ U) {a : G} (ha' : a ∈ M) : u * a ∈ M := by
  let H := stabilizer U M
  have he := hM.eventually_mapsTo ha hc U
  have hh : (H : Set U) ∈ 𝓝 (1 : U) := by
    filter_upwards [he, (continuous_inv.tendsto (1 : U)).eventually (by simpa using he)]
      with v hv hv'
    refine mem_stabilizer_set.mpr fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ hv hb⟩
    simpa using (show v.val⁻¹ * (v.val * b) ∈ M from hv' hb)
  have ho := H.isOpen_of_mem_nhds hh
  have hall : (H : Set U) = univ := IsClopen.eq_univ ⟨H.isClosed_of_isOpen ho, ho⟩
    ⟨1, H.one_mem⟩
  have hmem : (⟨u, hu⟩ : U) ∈ H := show _ ∈ (H : Set U) by rw [hall]; trivial
  exact (mem_stabilizer_set.mp hmem a).mpr ha'

end MinimalSupport

end MvPolynomial
