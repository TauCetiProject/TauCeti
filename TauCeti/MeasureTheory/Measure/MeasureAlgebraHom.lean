/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.AEDisjoint
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.MeasureTheory.Measure.AESubset
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Measure-preserving homomorphisms of measure algebras, on representatives

The measure algebra of a measure `μ` on `S` consists of the measurable sets of `S` modulo `μ`-null
sets. Its measurable sets of finite measure form a Boolean ring under symmetric difference and
intersection, carrying the measure. A measure-preserving homomorphism of these rings, from `μ` on
`S` to `ν` on `T`, is determined by a choice of representatives: a map `θ : Set S → Set T`
sending measurable sets of finite `μ`-measure to measurable sets.

`TauCeti.IsMeasureAlgebraHom θ μ ν` says that `θ` is such a map, through the single condition
`ν (θ s ∩ θ t) = μ (s ∩ t)` for measurable sets `s` and `t` of finite measure. Taking `s = t`,
the map preserves measure. It also preserves intersections, unions and, almost everywhere,
disjointness, up to null sets; the conditions on representatives are therefore exactly those of a
measure-preserving Boolean homomorphism of the rings of finite-measure sets modulo null sets
(`TauCeti.isMeasureAlgebraHom_iff`). The values of `θ` on sets that are not measurable or have
infinite measure play no role.

The basic example is the preimage map of a measure-preserving map `f : S → T`, which goes from `ν`
to `μ` (`MeasureTheory.MeasurePreserving.isMeasureAlgebraHom_preimage`). A measure algebra
isomorphism need not come from a point map in this way, but choosing representatives of its
values always gives a map `θ` as above. Such maps act on `L¹`: the indicator class of `s` goes to
the indicator class of `θ s`, which is the subject of `TauCeti.IsMeasureAlgebraHom.transportL1`.

## Main declarations

* `TauCeti.IsMeasureAlgebraHom θ μ ν`: `θ` represents a measure-preserving homomorphism of
  measure algebras from `μ` to `ν`.
* `TauCeti.isMeasureAlgebraHom_iff`: equivalently, `θ` sends measurable sets of finite measure
  to measurable sets of the same measure, and commutes with intersections up to null sets.
* `TauCeti.IsMeasureAlgebraHom.ae_eq_iff`: the class of `θ s` modulo null sets depends only on,
  and determines, the class of `s`.
* `TauCeti.IsMeasureAlgebraHom.union_ae_eq`: compatibility with unions.
* `TauCeti.IsMeasureAlgebraHom.measure_symmDiff`: preservation of the distance `μ (s ∆ t)` for
  measurable sets of finite source measure.
* `TauCeti.IsMeasureAlgebraHom.sdiff_ae_eq` and `TauCeti.IsMeasureAlgebraHom.symmDiff_ae_eq`:
  compatibility with differences and symmetric differences of finite-measure measurable sets.
* `TauCeti.IsMeasureAlgebraHom.isSeparable` and `TauCeti.IsMeasureAlgebraHom.noAtoms`: transfer of
  separability and atomlessness along a homomorphism onto the finite measurable sets modulo null
  sets (for atomlessness the target is σ-finite).
* `TauCeti.IsMeasureAlgebraHom.exists_inverse`: a homomorphism that is onto up to null sets has an
  inverse homomorphism.
* `TauCeti.IsMeasureAlgebraHom.measure_univ_le`: a σ-finite target of a homomorphism that is onto
  up to null sets has total mass at most that of the source.
* `TauCeti.IsMeasureAlgebraHom.id`, `TauCeti.IsMeasureAlgebraHom.comp` and
  `MeasureTheory.MeasurePreserving.isMeasureAlgebraHom_preimage`: identity, composition and
  preimages along measure-preserving maps.

## References

* D. H. Fremlin, *Measure Theory*, Volume 3, Torres Fremlin, 2002, §321 (measure algebras) and
  §324 (homomorphisms of measure algebras).
* P. R. Halmos, *Measure Theory*, Van Nostrand, 1950, §40 (measure rings).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

namespace TauCeti

variable {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  {μ : Measure S} {ν : Measure T} {ρ : Measure U} {θ : Set S → Set T}

/-- The map `θ` represents a measure-preserving homomorphism of measure algebras from `μ` to `ν`:
it sends measurable sets of finite `μ`-measure to measurable sets, and the `ν`-measure of the
intersection of two images is the `μ`-measure of the intersection. Only the values of `θ` on
measurable sets of finite measure matter. -/
structure IsMeasureAlgebraHom (θ : Set S → Set T) (μ : Measure S) (ν : Measure T) : Prop where
  /-- The image of a measurable set of finite measure is measurable. -/
  measurableSet ⦃s : Set S⦄ : MeasurableSet s → μ s ≠ ∞ → MeasurableSet (θ s)
  /-- The measure of the intersection of two images is the measure of the intersection. -/
  measure_inter ⦃s t : Set S⦄ : MeasurableSet s → μ s ≠ ∞ → MeasurableSet t → μ t ≠ ∞ →
    ν (θ s ∩ θ t) = μ (s ∩ t)

namespace IsMeasureAlgebraHom

variable (hθ : IsMeasureAlgebraHom θ μ ν) {s t : Set S}
include hθ

/-- A measure-preserving homomorphism of measure algebras preserves measure. -/
theorem measure_eq (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : ν (θ s) = μ s := by
  simpa using hθ.measure_inter hs hμs hs hμs

/-- The image of a set of finite measure has finite measure. -/
theorem measure_ne_top (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : ν (θ s) ≠ ∞ := by
  rwa [hθ.measure_eq hs hμs]

/-- A measure-preserving homomorphism of measure algebras preserves the real-valued measure. -/
theorem measureReal_eq (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : ν.real (θ s) = μ.real s := by
  rw [measureReal_def, measureReal_def, hθ.measure_eq hs hμs]

/-- The images of almost disjoint sets are almost disjoint. -/
theorem aedisjoint (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hμt : μ t ≠ ∞)
    (hst : AEDisjoint μ s t) : AEDisjoint ν (θ s) (θ t) := by
  rw [AEDisjoint, hθ.measure_inter hs hμs ht hμt]
  exact hst

/-- The image of `s` is almost contained in the image of `t` exactly when `s` is almost contained
in `t`. -/
theorem ae_subset_iff (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : θ s ≤ᵐ[ν] θ t ↔ s ≤ᵐ[μ] t := by
  rw [ae_subset_iff_measure_inter_eq (hθ.measurableSet ht hμt).nullMeasurableSet
      (hθ.measure_ne_top hs hμs),
    ae_subset_iff_measure_inter_eq ht.nullMeasurableSet hμs, hθ.measure_inter hs hμs ht hμt,
    hθ.measure_eq hs hμs]

/-- The image of a set depends only on its class modulo null sets, and determines that class. -/
theorem ae_eq_iff (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : θ s =ᵐ[ν] θ t ↔ s =ᵐ[μ] t := by
  rw [eventuallySubset_antisymm_iff, eventuallySubset_antisymm_iff, hθ.ae_subset_iff hs hμs ht hμt,
    hθ.ae_subset_iff ht hμt hs hμs]

/-- A measure-preserving homomorphism of measure algebras commutes with intersections, up to null
sets. -/
theorem inter_ae_eq (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : θ (s ∩ t) =ᵐ[ν] θ s ∩ θ t := by
  have hst := hs.inter ht
  have hμst : μ (s ∩ t) ≠ ∞ := ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)
  refine ae_eq_of_ae_subset_of_measure_ge
    ((EventuallySubset.of_subset (subset_inter subset_rfl subset_rfl)).trans
      (((hθ.ae_subset_iff hst hμst hs hμs).2 (EventuallySubset.of_subset inter_subset_left)).inter
        ((hθ.ae_subset_iff hst hμst ht hμt).2 (EventuallySubset.of_subset inter_subset_right))))
    ?_ (hθ.measurableSet hst hμst).nullMeasurableSet ?_
  · rw [hθ.measure_inter hs hμs ht hμt, hθ.measure_eq hst hμst]
  · rw [hθ.measure_inter hs hμs ht hμt]
    exact hμst

/-- A measure-preserving homomorphism of measure algebras commutes with unions, up to null
sets. -/
theorem union_ae_eq (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : θ (s ∪ t) =ᵐ[ν] θ s ∪ θ t := by
  have hst := hs.union ht
  have hμst : μ (s ∪ t) ≠ ∞ := measure_union_ne_top hμs hμt
  have hs' := (hθ.ae_subset_iff hs hμs hst hμst).2 (EventuallySubset.of_subset subset_union_left)
  have ht' := (hθ.ae_subset_iff ht hμt hst hμst).2 (EventuallySubset.of_subset subset_union_right)
  have hle : θ s ∪ θ t ≤ᵐ[ν] θ (s ∪ t) :=
    (hs'.union ht').trans (EventuallySubset.of_subset (by simp))
  -- The measure of `θ s ∪ θ t` is that of `s ∪ t`, by inclusion–exclusion on both sides.
  have hmeas : ν (θ s ∪ θ t) = μ (s ∪ t) := by
    have h₁ := measure_union_add_inter (θ s) (hθ.measurableSet ht hμt) (μ := ν)
    have h₂ := measure_union_add_inter s ht (μ := μ)
    rw [hθ.measure_inter hs hμs ht hμt, hθ.measure_eq hs hμs, hθ.measure_eq ht hμt, ← h₂] at h₁
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left))).1 h₁
  refine (ae_eq_of_ae_subset_of_measure_ge hle ?_
    ((hθ.measurableSet hs hμs).union (hθ.measurableSet ht hμt)).nullMeasurableSet
    (hθ.measure_ne_top hst hμst)).symm
  rw [hθ.measure_eq hst hμst, hmeas]

/-- A measure-preserving homomorphism of measure algebras preserves the measure of differences
of measurable sets of finite source measure. Adapted from Tau Ceti PR #55876 by elorist. -/
theorem measure_sdiff (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : ν (θ s \ θ t) = μ (s \ t) := by
  have h := measure_inter_add_sdiff₀ (θ s) (hθ.measurableSet ht hμt).nullMeasurableSet (μ := ν)
  rw [hθ.measure_inter hs hμs ht hμt, hθ.measure_eq hs hμs,
    ← measure_inter_add_sdiff₀ s ht.nullMeasurableSet] at h
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left))).1 h

/-- A measure-preserving homomorphism of measure algebras preserves the measure of symmetric
differences of measurable sets of finite source measure, that is, the distance `μ (s ∆ t)`
of the measure algebra. -/
theorem measure_symmDiff (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : ν (θ s ∆ θ t) = μ (s ∆ t) := by
  rw [measure_symmDiff_eq (hθ.measurableSet hs hμs).nullMeasurableSet
      (hθ.measurableSet ht hμt).nullMeasurableSet,
    measure_symmDiff_eq hs.nullMeasurableSet ht.nullMeasurableSet, hθ.measure_sdiff hs hμs ht hμt,
    hθ.measure_sdiff ht hμt hs hμs]

/-- A measure-preserving homomorphism of measure algebras commutes a.e. with differences of
measurable sets of finite source measure. -/
theorem sdiff_ae_eq (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : θ (s \ t) =ᵐ[ν] θ s \ θ t := by
  have hst := hs.diff ht
  have hμst : μ (s \ t) ≠ ∞ := ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)
  have hle := (hθ.ae_subset_iff hst hμst hs hμs).2 (EventuallySubset.of_subset sdiff_subset)
  have hd := hθ.aedisjoint hst hμst ht hμt disjoint_sdiff_left.aedisjoint
  have hle' : θ (s \ t) ≤ᵐ[ν] θ s \ θ t := by
    filter_upwards [hle, hd.sdiff_ae_eq_left] with x hx hd' hxst
    exact ⟨hx hxst, (hd'.2 hxst).2⟩
  refine ae_eq_of_ae_subset_of_measure_ge hle' ?_
    (hθ.measurableSet hst hμst).nullMeasurableSet ?_
  · rw [hθ.measure_sdiff hs hμs ht hμt, hθ.measure_eq hst hμst]
  · rw [hθ.measure_sdiff hs hμs ht hμt]
    exact hμst

/-- A measure-preserving homomorphism of measure algebras commutes a.e. with symmetric
differences of measurable sets of finite source measure. -/
theorem symmDiff_ae_eq (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) : θ (s ∆ t) =ᵐ[ν] θ s ∆ θ t := by
  rw [symmDiff_def, symmDiff_def]
  exact (hθ.union_ae_eq (hs.diff ht) (ne_top_of_le_ne_top hμs (measure_mono sdiff_subset))
    (ht.diff hs) (ne_top_of_le_ne_top hμt (measure_mono sdiff_subset))).trans
      ((hθ.sdiff_ae_eq hs hμs ht hμt).union (hθ.sdiff_ae_eq ht hμt hs hμs))

/-- A homomorphism from a finite measure that is onto all measurable sets up to null sets
preserves the total mass. -/
theorem measure_univ_eq [IsFiniteMeasure μ]
    (hsurj : ∀ t, MeasurableSet t → ∃ s, MeasurableSet s ∧ θ s =ᵐ[ν] t) :
    ν univ = μ univ := by
  obtain ⟨s, hs, hsu⟩ := hsurj univ .univ
  refine le_antisymm ?_ ?_
  · rw [← measure_congr hsu, hθ.measure_eq hs (MeasureTheory.measure_ne_top μ s)]
    exact measure_mono (subset_univ s)
  · rw [← hθ.measure_eq .univ (MeasureTheory.measure_ne_top μ univ)]
    exact measure_mono (subset_univ _)

/-- Separability transfers along a measure algebra homomorphism that is onto the finite
measurable sets modulo null sets. -/
theorem isSeparable [IsSeparable μ]
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    IsSeparable ν := by
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense μ
  refine ⟨θ '' {a ∈ 𝒜 | μ a ≠ ∞}, (h𝒜c.mono (sep_subset _ _)).image θ, ?_, fun t ht hνt ε hε ↦ ?_⟩
  · rintro _ ⟨a, ⟨ha, hμa⟩, rfl⟩
    exact hθ.measurableSet (h𝒜.measurable a ha) hμa
  obtain ⟨s, hs, hμs, hst⟩ := hsurj t ht hνt
  obtain ⟨a, ha, hμa, hsa⟩ := h𝒜.fin_meas_approx hs.nullMeasurableSet hμs ε hε
  refine ⟨θ a, mem_image_of_mem θ ⟨ha, hμa⟩, ?_⟩
  rwa [← measure_congr (hst.symmDiff EventuallyEqSet.rfl),
    hθ.measure_symmDiff hs hμs (h𝒜.measurable a ha) hμa]

/-- Absence of atoms transfers to a σ-finite measure along a measure algebra homomorphism
that is onto the finite measurable sets modulo null sets. -/
theorem noAtoms [NoAtoms μ] [SigmaFinite ν]
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    NoAtoms ν := by
  refine ⟨fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hμs, hst⟩ := hsurj t ht.measurableSet ht.measure_ne_top
  have hνt : ν t = μ s := (measure_congr hst).symm.trans (hθ.measure_eq hs hμs)
  obtain ⟨u, hus, hu, hu0, hu'⟩ := NoAtoms.exists_measurable_subset_lt hs (hνt ▸ ht.pos)
  have hμu := ne_top_of_le_ne_top hμs (measure_mono hus)
  have htu : ν (t ∩ θ u) = μ u := by
    rw [← measure_congr (hst.inter EventuallyEqSet.rfl), hθ.measure_inter hs hμs hu hμu,
      inter_eq_right.mpr hus]
  exact Measure.IsAtom.not_isAtom_of_exists
    ⟨t ∩ θ u, inter_subset_left, by rwa [htu], by rwa [htu, hνt]⟩ ht

/-- **Inverse of a measure algebra isomorphism.** If every measurable set of finite `ν`-measure
agrees up to a null set with an image `θ s`, then `θ` represents an isomorphism of measure
algebras: choosing such preimages gives a map `η` representing the inverse homomorphism. -/
theorem exists_inverse
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    ∃ η : Set T → Set S, IsMeasureAlgebraHom η ν μ ∧
      (∀ s, MeasurableSet s → μ s ≠ ∞ → η (θ s) =ᵐ[μ] s) ∧
      ∀ t, MeasurableSet t → ν t ≠ ∞ → θ (η t) =ᵐ[ν] t := by
  choose! η hηm hημ hθη using hsurj
  refine ⟨η, ⟨fun t ht hνt ↦ hηm t ht hνt, fun t t' ht hνt ht' hνt' ↦ ?_⟩,
    fun s hs hμs ↦ ?_, hθη⟩
  · rw [← hθ.measure_inter (hηm t ht hνt) (hημ t ht hνt) (hηm t' ht' hνt') (hημ t' ht' hνt'),
      measure_congr ((hθη t ht hνt).inter (hθη t' ht' hνt'))]
  · -- `θ (η (θ s))` is almost `θ s`, and `θ` is injective on classes modulo null sets.
    have hθs := hθ.measurableSet hs hμs
    have hνθs := hθ.measure_ne_top hs hμs
    exact (hθ.ae_eq_iff (hηm _ hθs hνθs) (hημ _ hθs hνθs) hs hμs).1 (hθη _ hθs hνθs)

/-- If every measurable set of finite `ν`-measure agrees up to a null set with an image `θ s`,
then a σ-finite measure `ν` has total mass at most that of `μ`: every measurable set of finite
`ν`-measure has the measure of a measurable subset of `S`. -/
theorem measure_univ_le [SigmaFinite ν]
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    ν univ ≤ μ univ := by
  rw [← iUnion_spanningSets ν, (monotone_spanningSets ν).measure_iUnion]
  refine iSup_le fun n ↦ ?_
  obtain ⟨s, hs, hμs, hst⟩ :=
    hsurj _ (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n).ne
  rw [← measure_congr hst, hθ.measure_eq hs hμs]
  exact measure_mono (subset_univ s)

end IsMeasureAlgebraHom

/-- **Characterization of measure-preserving homomorphisms of measure algebras.** A map `θ`
represents a measure-preserving homomorphism of measure algebras from `μ` to `ν` if and only if
it sends measurable sets of finite measure to measurable sets of the same measure and commutes with
intersections of such sets up to null sets. -/
theorem isMeasureAlgebraHom_iff : IsMeasureAlgebraHom θ μ ν ↔
    (∀ ⦃s⦄, MeasurableSet s → μ s ≠ ∞ → MeasurableSet (θ s) ∧ ν (θ s) = μ s) ∧
      ∀ ⦃s t⦄, MeasurableSet s → μ s ≠ ∞ → MeasurableSet t → μ t ≠ ∞ →
        θ (s ∩ t) =ᵐ[ν] θ s ∩ θ t := by
  refine ⟨fun hθ ↦ ⟨fun s hs hμs ↦ ⟨hθ.measurableSet hs hμs, hθ.measure_eq hs hμs⟩,
    fun s t hs hμs ht hμt ↦ hθ.inter_ae_eq hs hμs ht hμt⟩, fun ⟨hm, hi⟩ ↦ ⟨fun s hs hμs ↦
      (hm hs hμs).1, fun s t hs hμs ht hμt ↦ ?_⟩⟩
  rw [← measure_congr (hi hs hμs ht hμt), (hm (hs.inter ht) _).2]
  exact ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)

namespace IsMeasureAlgebraHom

/-- The identity map of sets is a measure-preserving homomorphism of measure algebras. -/
protected theorem id (μ : Measure S) : IsMeasureAlgebraHom (fun s ↦ s) μ μ :=
  ⟨fun _ hs _ ↦ hs, fun _ _ _ _ _ _ ↦ rfl⟩

/-- The composite of measure-preserving homomorphisms of measure algebras is one. -/
protected theorem comp {θ' : Set T → Set U} (hθ' : IsMeasureAlgebraHom θ' ν ρ)
    (hθ : IsMeasureAlgebraHom θ μ ν) : IsMeasureAlgebraHom (θ' ∘ θ) μ ρ :=
  ⟨fun _ hs hμs ↦ hθ'.measurableSet (hθ.measurableSet hs hμs) (hθ.measure_ne_top hs hμs),
    fun _ _ hs hμs ht hμt ↦ (hθ'.measure_inter (hθ.measurableSet hs hμs) (hθ.measure_ne_top hs hμs)
      (hθ.measurableSet ht hμt) (hθ.measure_ne_top ht hμt)).trans (hθ.measure_inter hs hμs ht hμt)⟩

end IsMeasureAlgebraHom

end TauCeti

/-- The preimage map of a measure-preserving map `f : S → T` from `μ` to `ν` is a
measure-preserving homomorphism of measure algebras from `ν` to `μ`. -/
theorem MeasureTheory.MeasurePreserving.isMeasureAlgebraHom_preimage
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S} {ν : Measure T}
    {f : S → T} (hf : MeasurePreserving f μ ν) : TauCeti.IsMeasureAlgebraHom (f ⁻¹' ·) ν μ :=
  ⟨fun _ hs _ ↦ hs.preimage hf.measurable, fun _ _ hs _ ht _ ↦ by
    rw [← preimage_inter, hf.measure_preimage (hs.inter ht).nullMeasurableSet]⟩
