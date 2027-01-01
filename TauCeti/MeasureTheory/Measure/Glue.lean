/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Gluing measures along a cover

A family of measures prescribed on the members of a family of measurable sets, agreeing on
overlaps, comes from a single measure as soon as countably many of the sets cover the
space, and that measure is unique. This is the descent step for measures that are only defined
locally, such as the Riemannian volume, which is given chart by chart.

## Main results

* `TauCeti.existsUnique_restrict_eq`: compatible measures on a family of measurable
  sets with a countable subcover glue to a unique measure.
* `TauCeti.restrict_eq_restrict_of_forall_nhds`: on a hereditarily Lindelöf space, two measures that
  agree near each point of a set agree on the set.
* `MeasurableSet.measure_eq_setLIntegral_of_forall_nhds`: on a hereditarily Lindelöf space whose
  open sets are measurable, a measure that has a continuous density near each point of a measurable
  set `s` has on `s` the density formed by the values at these points. The reference measure is
  σ-finite and positive on nonempty open sets.
* `TauCeti.measure_image_eq_of_locally_eq_of_injOn`, `TauCeti.measure_image_eq_of_locally_eq`: on a
  hereditarily Lindelöf space, if a map carries `μ` to `ν` on the measurable subsets of a
  neighbourhood of each point of a measurable set `s`, then it does so on `s`. The map is injective
  on `s` and sends measurable subsets of `s` to measurable sets, for instance as a measurable
  embedding.
-/

public section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α]

/-- Measures `μ i` prescribed on measurable sets `s i` are the restrictions of a unique measure,
provided that the sets `s i` with `i` in a countable index set `t` cover the space, and that each
such `μ i` agrees with every `μ j` on the overlap `s i ∩ s j`. The overlap condition is necessary,
and every `s i` is matched, not only those of the countable subcover. -/
theorem existsUnique_restrict_eq {s : ι → Set α} {μ : ι → Measure α}
    (hs : ∀ i, MeasurableSet (s i)) {t : Set ι} (ht : t.Countable) (hcover : ⋃ i ∈ t, s i = univ)
    (h : ∀ i ∈ t, ∀ j, (μ i).restrict (s i ∩ s j) = (μ j).restrict (s i ∩ s j)) :
    ∃! ν : Measure α, ∀ i, ν.restrict (s i) = (μ i).restrict (s i) := by
  refine existsUnique_of_exists_of_unique ?_ fun ν ν' hν hν' ↦
    ext_of_biUnion_eq_univ ht hcover fun i _ ↦ (hν i).trans (hν' i).symm
  obtain rfl | htne := t.eq_empty_or_nonempty
  · have : IsEmpty α := univ_eq_empty_iff.1 (by simpa [eq_comm] using hcover)
    exact ⟨0, fun i ↦ Subsingleton.elim _ _⟩
  -- Enumerate the countable subcover and sum the prescribed measures over its disjointed pieces.
  obtain ⟨f, rfl⟩ := ht.exists_eq_range htne
  set d := disjointed fun n ↦ s (f n) with hd_def
  have hd : ∀ n, MeasurableSet (d n) := MeasurableSet.disjointed fun n ↦ hs (f n)
  have hdcover : ⋃ n, d n = univ := by rw [hd_def, iUnion_disjointed, ← biUnion_range, hcover]
  refine ⟨sum fun n ↦ (μ (f n)).restrict (d n), fun j ↦ ?_⟩
  -- On each piece `d n ⊆ s (f n)`, the prescribed measure `μ (f n)` agrees with `μ j` on `s j`.
  have hpiece (n : ℕ) : ((μ (f n)).restrict (d n)).restrict (s j) = (μ j).restrict (s j ∩ d n) := by
    have hsub : s j ∩ d n ⊆ s (f n) ∩ s j :=
      fun y hy ↦ ⟨disjointed_subset _ n hy.2, hy.1⟩
    rw [restrict_restrict (hs j), ← restrict_restrict_of_subset hsub, h (f n) (mem_range_self n) j,
      restrict_restrict_of_subset hsub]
  have hdisj : Pairwise (Disjoint on fun n ↦ s j ∩ d n) :=
    (disjoint_disjointed _).mono fun _ _ hmn ↦ hmn.mono inter_subset_right inter_subset_right
  rw [restrict_sum _ (hs j), funext hpiece, ← restrict_iUnion hdisj fun n ↦ (hs j).inter (hd n),
    ← inter_iUnion, hdcover, inter_univ]

/-- On a hereditarily Lindelöf space, two measures whose restrictions agree on a neighbourhood of
each point of a set `s` have the same restriction to `s`. The set need not be measurable. -/
theorem restrict_eq_restrict_of_forall_nhds [TopologicalSpace α] [HereditarilyLindelofSpace α]
    {μ ν : Measure α} {s : Set α}
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, μ.restrict u = ν.restrict u) : μ.restrict s = ν.restrict s := by
  choose! u hu huv using h
  obtain ⟨t, htc, hts, hst⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover u hu
  rw [← restrict_restrict_of_subset hst, ← restrict_restrict_of_subset (μ := ν) hst,
    (restrict_biUnion_congr htc).2 fun x hx ↦ huv x (hts x hx)]

/-- **A density read off from local continuous densities.** On a hereditarily Lindelöf space whose
open sets are measurable, let `μ` be a σ-finite measure that is positive on nonempty open sets, let
`ν` be any measure, and let every point `x` of a measurable set `s` have an open neighbourhood on
which `ν` has a continuous density `g` with respect to `μ`, with `g x = f x`. Then
`ν s = ∫⁻ x in s, f x ∂μ`. The value `f x` is prescribed only at the point `x` itself, by a density
that may change with `x`: two densities of the same measure agree `μ`-almost everywhere, because
`μ` is σ-finite, and so continuous densities agree on overlaps, because `μ` is positive on nonempty
open sets. -/
theorem _root_.MeasurableSet.measure_eq_setLIntegral_of_forall_nhds [TopologicalSpace α]
    [HereditarilyLindelofSpace α] [OpensMeasurableSpace α] {μ ν : Measure α} [SigmaFinite μ]
    [μ.IsOpenPosMeasure] {s : Set α} (hs : MeasurableSet s) {f : α → ℝ≥0∞}
    (h : ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ ∃ g : α → ℝ≥0∞, ContinuousOn g u ∧
      ν.restrict u = (μ.withDensity g).restrict u ∧ g x = f x) :
    ν s = ∫⁻ x in s, f x ∂μ := by
  choose! u hu hxu g hg hνg hgf using h
  have key {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hyx : y ∈ u x) : g x y = f y := by
    have hW : IsOpen (u x ∩ u y) := (hu x hx).inter (hu y hy)
    have hgx := (hg x hx).mono (inter_subset_left (t := u y))
    have hgy := (hg y hy).mono (inter_subset_right (s := u x))
    have h : (μ.restrict (u x ∩ u y)).withDensity (g x) =
        (μ.restrict (u x ∩ u y)).withDensity (g y) := by
      rw [← restrict_withDensity hW.measurableSet, ← restrict_withDensity hW.measurableSet,
        ← restrict_congr_mono inter_subset_left (hνg x hx),
        ← restrict_congr_mono inter_subset_right (hνg y hy)]
    rw [withDensity_eq_iff_of_sigmaFinite (hgx.aemeasurable hW.measurableSet)
      (hgy.aemeasurable hW.measurableSet)] at h
    exact (eqOn_open_of_ae_eq h hW hgx hgy ⟨hyx, hxu y hy⟩).trans (hgf y hy)
  have hrestr : (ν.restrict s).restrict s = ((μ.withDensity f).restrict s).restrict s := by
    refine restrict_eq_restrict_of_forall_nhds fun x hx ↦ ⟨u x, (hu x hx).mem_nhds (hxu x hx), ?_⟩
    have hsu := (hu x hx).measurableSet.inter hs
    rw [restrict_restrict (hu x hx).measurableSet, restrict_restrict (hu x hx).measurableSet,
      restrict_congr_mono inter_subset_left (hνg x hx), restrict_withDensity hsu,
      restrict_withDensity hsu]
    exact withDensity_congr_ae ((ae_restrict_mem hsu).mono fun y hy ↦ key hx hy.2 hy.1)
  rw [restrict_restrict_of_subset subset_rfl, restrict_restrict_of_subset subset_rfl] at hrestr
  rw [← withDensity_apply _ hs, ← restrict_apply_self ν s, hrestr, restrict_apply_self]

/-- **Image measures from local pieces**, for a map `Φ : M → Y` on a hereditarily Lindelöf space `M`
in which open sets are measurable. Let `Φ` be injective on a measurable subset `s` of `M` and send
the measurable subsets of `s` to measurable sets. If each point `x` of `s` has a neighbourhood `U x`
such that `ν (Φ '' u) = μ u` for every measurable `u ⊆ s` contained in `U x`, then
`ν (Φ '' s) = μ s`. Countably many of the neighbourhoods cover `s`, so the measures
`t ↦ ν (Φ '' t)` and `t ↦ μ t` on the subtype `s` agree. The map `Φ` need not be measurable. -/
theorem measure_image_eq_of_locally_eq_of_injOn {M Y : Type*} [TopologicalSpace M]
    [HereditarilyLindelofSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [MeasurableSpace Y]
    {μ : Measure M} {ν : Measure Y} {Φ : M → Y} {s : Set M} (hs : MeasurableSet s)
    (hinj : InjOn Φ s) (himage : ∀ u ⊆ s, MeasurableSet u → MeasurableSet (Φ '' u))
    {U : M → Set M} (hU : ∀ x ∈ s, U x ∈ 𝓝 x)
    (h : ∀ x ∈ s, ∀ u, MeasurableSet u → u ⊆ s → u ⊆ U x → ν (Φ '' u) = μ u) :
    ν (Φ '' s) = μ s := by
  have hι : MeasurableEmbedding (Subtype.val : s → M) := .subtypeVal hs
  obtain ⟨T, hTc, hTs, hcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover
    (fun x ↦ interior (U x)) fun x hx ↦ interior_mem_nhds.2 (hU x hx)
  have hΦ (t : Set s) : s.domRestrict Φ '' t = Φ '' (Subtype.val '' t) := by
    rw [domRestrict_eq, image_comp]
  have hcomap_apply {t : Set s} (ht : MeasurableSet t) :
      ν.comap (s.domRestrict Φ) t = ν (Φ '' (Subtype.val '' t)) := by
    rw [comap_apply _ (injOn_iff_injective.1 hinj) (fun t ht ↦ ?_) _ ht, hΦ]
    exact hΦ t ▸ himage _ (Subtype.coe_image_subset s t) (hι.measurableSet_image' ht)
  suffices hcomap : ν.comap (s.domRestrict Φ) = μ.comap Subtype.val by
    simpa [hcomap_apply .univ, hι.comap_apply] using congrArg (· univ) hcomap
  refine ext_of_biUnion_eq_univ (s := fun x ↦ (Subtype.val : s → M) ⁻¹' interior (U x)) hTc
    (by rw [← preimage_iUnion₂]; exact eq_univ_of_forall fun y ↦ hcover y.property)
    fun x hx ↦ ?_
  ext t ht
  have htU : MeasurableSet (t ∩ Subtype.val ⁻¹' interior (U x)) :=
    ht.inter (isOpen_interior.measurableSet.preimage measurable_subtypeVal)
  rw [restrict_apply ht, restrict_apply ht, hcomap_apply htU, hι.comap_apply]
  exact h x (hTs x hx) _ (hι.measurableSet_image' htU) (Subtype.coe_image_subset s _)
    (by rintro _ ⟨y, hy, rfl⟩; exact interior_subset hy.2)

/-- `TauCeti.measure_image_eq_of_locally_eq_of_injOn` for a map `Φ` whose restriction to `s` is a
measurable embedding: if each point `x` of `s` has a neighbourhood `U x` such that
`ν (Φ '' u) = μ u` for every measurable `u ⊆ s` contained in `U x`, then `ν (Φ '' s) = μ s`. -/
theorem measure_image_eq_of_locally_eq {M Y : Type*} [TopologicalSpace M]
    [HereditarilyLindelofSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [MeasurableSpace Y]
    {μ : Measure M} {ν : Measure Y} {Φ : M → Y} {s : Set M} (hs : MeasurableSet s)
    (he : MeasurableEmbedding (s.domRestrict Φ)) {U : M → Set M} (hU : ∀ x ∈ s, U x ∈ 𝓝 x)
    (h : ∀ x ∈ s, ∀ u, MeasurableSet u → u ⊆ s → u ⊆ U x → ν (Φ '' u) = μ u) :
    ν (Φ '' s) = μ s := by
  refine measure_image_eq_of_locally_eq_of_injOn hs (injOn_iff_injective.2 he.injective)
    (fun u hus hu ↦ ?_) hU h
  rw [← inter_eq_left.2 hus, ← image_domRestrict]
  exact he.measurableSet_image' (measurable_subtypeVal hu)

end TauCeti
