/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Order.Filter.CountableSeparatingOn

import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.ZeroOne

/-!
# Images of measure atoms

An atom (`MeasureTheory.Measure.IsAtom`) of a measure is a measurable positive-mass set whose
measurable subsets have either zero or full mass. When the atom has finite mass, every
almost-everywhere measurable map sends it to one point of a standard Borel target: the image of the
measure restricted to the atom is a scalar multiple of a Dirac measure. The same holds for
almost-everywhere strongly measurable maps into metrizable spaces, such as Banach-space-valued
functions.

The finite-mass hypothesis is essential: a zero-infinity measure may make its whole carrier an
atom while vanishing on every singleton.

## Main results

* `AEMeasurable.exists_ae_eq_const_restrict_of_atom` — an a.e.-measurable map into a standard
  Borel space is a.e. constant on every positive finite-mass measurable atom;
* `MeasureTheory.AEStronglyMeasurable.exists_ae_eq_const_restrict_of_atom` — an a.e. strongly
  measurable map into a metrizable space is a.e. constant on every positive finite-mass measurable
  atom;
* `MeasureTheory.AEStronglyMeasurable.exists_ae_eq_const_of_forall_ae_mem_or_ae_notMem` — the
  same for any measure, of any mass, that splits no measurable set;
* `MeasureTheory.Measure.IsAtom.ae_mem_or_ae_notMem_restrict` — almost every point of a
  finite-mass atom lies in a given null-measurable set, or almost every point lies outside it;
* `AEMeasurable.exists_map_restrict_eq_smul_dirac_of_atom` — an a.e.-measurable map from a
  positive finite-mass measurable atom into a standard Borel space has the corresponding point
  mass as its restricted pushforward;
* `MeasureTheory.Measure.exists_eq_smul_dirac_of_forall_restrict_eq_smul` — a finite measure on a
  standard Borel space that is proportional to each of its restrictions is a multiple of a point
  mass;
* `AEMeasurable.noAtoms_map_of_forall_ae_eq_preimage`,
  `MeasureTheory.Measure.noAtoms_map_of_comap_eq` — an a.e.-measurable map along which every
  measurable set of the source is almost everywhere the preimage of a measurable target set,
  in particular one along which the σ-algebra of the target pulls back to the whole σ-algebra of
  the source, sends a measure without atoms to a measure without atoms;
* `MeasureTheory.Measure.IsAtom.measure_ne_top` — an atom on which the measure is σ-finite has
  finite mass;
* `MeasureTheory.Measure.isAtom_restrict_iff_of_subset`,
  `MeasureTheory.Measure.IsAtom.inter_of_restrict` — atoms of a restricted measure;
* `MeasureTheory.Measure.IsAtom.exists_measure_sdiff_singleton_eq_zero_of_measure_ne_top`,
  `MeasureTheory.Measure.IsAtom.exists_measure_sdiff_singleton_eq_zero` — a finite-mass atom, in
  particular an atom on which the measure is σ-finite, of a measure on a countably separated
  space (such as `ℝ` with its Borel σ-algebra) is concentrated on one of its points;
* `MeasureTheory.Measure.not_isAtom_of_nullSingletonClass_of_measure_ne_top`,
  `MeasureTheory.Measure.not_isAtom_of_nullSingletonClass` — a measure on a countably separated
  space with zero mass on every singleton has no finite-mass atoms, and in particular no atoms on
  which the measure is σ-finite;
* `MeasureTheory.Measure.noAtoms_of_nullSingletonClass` — such a measure has no atoms at all when
  it is σ-finite;
* `TauCeti.exists_countable_subset_biUnion_of_le_generateFrom` — if pairwise disjoint
  sets of positive measure, such as atoms, cover the space and generate its σ-algebra, then every
  set of finite measure lies in the union of countably many of them.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
variable {T : X → Y} {μ : Measure X}

/-- **An a.e.-measurable map is a.e. constant on a measurable atom.** If `A` has positive finite
mass and every measurable subset of `A` has either zero or full mass, then a map from `A` into a
standard Borel space agrees almost everywhere with a constant. -/
theorem _root_.AEMeasurable.exists_ae_eq_const_restrict_of_atom
    {A : Set X} (hT : AEMeasurable T (μ.restrict A)) (hAfin : μ A ≠ ⊤)
    (hAatom : μ.IsAtom A) :
    ∃ y : Y, T =ᵐ[μ.restrict A] fun _ ↦ y := by
  let ρ : Measure X := (μ A)⁻¹ • μ.restrict A
  have hAne : μ A ≠ 0 := hAatom.measure_ne_zero
  have hInvne : (μ A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hAfin
  let _ : IsZeroOneMeasure ρ := ⟨by
    intro B hB
    simp only [ρ, _root_.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply hB]
    rcases hAatom.measure_eq_zero_or_eq (t := B ∩ A) Set.inter_subset_right with hzero | hfull
    · exact Or.inl (by simp [hzero])
    · exact Or.inr (by rw [hfull, ENNReal.inv_mul_cancel hAne hAfin])⟩
  have hρne : ρ ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero]
    simp only [ρ, _root_.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hAne hAfin]
    exact one_ne_zero
  let _ : NeZero ρ := ⟨hρne⟩
  have hTρ : AEMeasurable T ρ := (aemeasurable_smul_measure_iff hInvne).2 hT
  obtain ⟨y, hy⟩ := IsZeroOneMeasure.exists_ae_eq_const hTρ
  exact ⟨y, (Measure.ae_ennreal_smul_measure_iff hInvne).1 hy⟩

/-- **An a.e.-measurable map sends a measurable atom to a point mass.** If `A` has positive
finite mass and every measurable subset of `A` has either zero or full mass, then the image of
`μ.restrict A` under a map to a standard Borel space is `μ A` times a Dirac measure. -/
theorem _root_.AEMeasurable.exists_map_restrict_eq_smul_dirac_of_atom
    {A : Set X} (hT : AEMeasurable T (μ.restrict A)) (hAfin : μ A ≠ ⊤)
    (hAatom : μ.IsAtom A) :
    ∃ y : Y, Measure.map T (μ.restrict A) = μ A • Measure.dirac y := by
  obtain ⟨y, hy⟩ := hT.exists_ae_eq_const_restrict_of_atom hAfin hAatom
  refine ⟨y, ?_⟩
  calc
    Measure.map T (μ.restrict A) = Measure.map (fun _ ↦ y) (μ.restrict A) :=
      Measure.map_congr hy
    _ = μ.restrict A Set.univ • Measure.dirac y := Measure.map_const _ _
    _ = μ A • Measure.dirac y := by rw [Measure.restrict_apply_univ]

end

/-- **A finite measure proportional to each of its restrictions is a point mass.** On a standard
Borel space, if the restriction of a finite measure `ν` to every measurable set is a scalar
multiple of `ν`, then `ν` is its total mass times a Dirac measure.

This identifies the measures spanning extreme rays of the cone of finite measures as the positive
multiples of point masses; it is used to show that the extreme rays of the completely monotone
cone are exponentials. -/
theorem _root_.MeasureTheory.Measure.exists_eq_smul_dirac_of_forall_restrict_eq_smul
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (ν : Measure Z) [IsFiniteMeasure ν]
    (h : ∀ s, MeasurableSet s → ∃ c : ℝ≥0∞, ν.restrict s = c • ν) :
    ∃ z : Z, ν = ν Set.univ • Measure.dirac z := by
  rcases eq_or_ne ν 0 with rfl | hν
  · exact ⟨Classical.arbitrary Z, by simp⟩
  have hatom : ν.IsAtom Set.univ := by
    refine ⟨MeasurableSet.univ, Measure.measure_univ_pos.mpr hν, fun s _ hs => ?_⟩
    obtain ⟨c, hc⟩ := h s hs
    -- The restriction to `s` vanishes on `sᶜ`, so `c` or `ν sᶜ` is zero.
    have hcompl : c * ν sᶜ = 0 := by
      simpa [Measure.restrict_apply hs.compl] using (congrArg (· sᶜ) hc).symm
    rcases mul_eq_zero.mp hcompl with hc0 | hsc
    · left
      simpa [hc0] using congrArg (· Set.univ) hc
    · right
      rw [← measure_add_measure_compl hs, hsc, add_zero]
  obtain ⟨z, hz⟩ := aemeasurable_id.exists_map_restrict_eq_smul_dirac_of_atom
    (measure_ne_top ν Set.univ) hatom
  exact ⟨z, by simpa using hz⟩

/-- An almost-everywhere measurable map `f` along which every measurable set of the source
agrees `μ`-almost everywhere with the preimage of a measurable set sends a measure without atoms
to a measure without atoms. Adapted from Tau Ceti PR #55876 by elorist. -/
theorem _root_.AEMeasurable.noAtoms_map_of_forall_ae_eq_preimage
    {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} [NoAtoms μ] {f : α → β} (hf : AEMeasurable f μ)
    (h : ∀ t, MeasurableSet t → ∃ B, MeasurableSet B ∧ f ⁻¹' B =ᵐ[μ] t) :
    NoAtoms (Measure.map f μ) := by
  rw [Measure.map_congr hf.ae_eq_mk]
  -- An atom of the image pulls back along the measurable representative to an atom of μ.
  refine ⟨fun s hs => NoAtoms.not_isAtom (μ := μ) (hf.mk f ⁻¹' s)
    ⟨hf.measurable_mk hs.measurableSet, ?_, fun t hts ht => ?_⟩⟩
  · rw [← Measure.map_apply hf.measurable_mk hs.measurableSet]
    exact hs.pos
  obtain ⟨B, hB, hBt⟩ := h t ht
  have hBt' := (hf.ae_eq_mk.preimage B).symm.trans hBt
  have hμt : μ t = Measure.map (hf.mk f) μ (B ∩ s) := by
    rw [Measure.map_apply hf.measurable_mk (hB.inter hs.measurableSet), Set.preimage_inter,
      ← Set.inter_eq_left.mpr hts]
    exact measure_congr (hBt'.symm.inter Filter.EventuallyEqSet.rfl)
  rw [hμt, ← Measure.map_apply hf.measurable_mk hs.measurableSet]
  exact hs.measure_eq_zero_or_eq' _ inter_subset_right (hB.inter hs.measurableSet)

/-- A map `f` along which the σ-algebra of the target pulls back to the whole σ-algebra of the
source sends a measure without atoms to a measure without atoms. -/
theorem _root_.MeasureTheory.Measure.noAtoms_map_of_comap_eq
    {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} [NoAtoms μ] {f : α → β} (hf : mβ.comap f = mα) :
    NoAtoms (Measure.map f μ) :=
  (Measurable.of_comap_le hf.le).aemeasurable.noAtoms_map_of_forall_ae_eq_preimage fun _ ht => by
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hf.symm ▸ ht)
    exact ⟨B, hB, Filter.EventuallyEqSet.rfl⟩

end MeasureTheory

end TauCeti

namespace MeasureTheory.Measure

open Filter MeasurableSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An atom on which the measure is σ-finite has finite mass. -/
theorem IsAtom.measure_ne_top {s : Set X} [SigmaFinite (μ.restrict s)] (hs : μ.IsAtom s) :
    μ s ≠ ∞ := by
  obtain ⟨hsm, hpos, hs⟩ := hs
  obtain ⟨t, ht, hts, ht₀, htop⟩ :=
    exists_subset_measure_lt_top (μ := μ.restrict s) hsm (by rwa [restrict_apply_self])
  rw [restrict_apply ht, inter_eq_left.2 hts] at ht₀ htop
  exact (hs t hts ht).resolve_left ht₀.ne' ▸ htop.ne

/-- A set contained in `t` is an atom of the restriction `μ.restrict t` exactly when it is an atom
of `μ`. -/
theorem isAtom_restrict_iff_of_subset {s t : Set X} (hst : s ⊆ t) :
    (μ.restrict t).IsAtom s ↔ μ.IsAtom s := by
  simp only [isAtom_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [restrict_eq_self μ hst]
  refine and_congr_right fun _ ↦ forall₂_congr fun u hus ↦ imp_congr_right fun _ ↦ ?_
  rw [restrict_eq_self μ (hus.trans hst)]

/-- A measurable subset of positive mass of an atom is an atom. -/
theorem IsAtom.of_subset {s t : Set X} (hs : μ.IsAtom s) (hts : t ⊆ s) (ht : MeasurableSet t)
    (ht₀ : μ t ≠ 0) : μ.IsAtom t := by
  have hμ : μ t = μ s := (hs.measure_eq_zero_or_eq' t hts ht).resolve_left ht₀
  refine ⟨ht, hμ ▸ hs.pos, fun u hut hu ↦ ?_⟩
  rw [hμ]
  exact hs.measure_eq_zero_or_eq' u (hut.trans hts) hu

/-- If `s` is an atom of the restriction of `μ` to a measurable set `t`, then `s ∩ t` is an atom
of `μ`. -/
theorem IsAtom.inter_of_restrict {s t : Set X} (hs : (μ.restrict t).IsAtom s)
    (ht : MeasurableSet t) : μ.IsAtom (s ∩ t) := by
  refine (isAtom_restrict_iff_of_subset inter_subset_right).1
    (hs.of_subset inter_subset_left (hs.measurableSet.inter ht) ?_)
  rw [restrict_apply (hs.measurableSet.inter ht), inter_assoc, inter_self,
    ← restrict_apply hs.measurableSet]
  exact hs.measure_ne_zero

/-- **A finite-mass atom does not split a set.** Almost every point of a finite-mass atom `s` lies
in a given null-measurable set `U`, or almost every point of `s` lies outside `U`. -/
theorem IsAtom.ae_mem_or_ae_notMem_restrict {s U : Set X} (hs : μ.IsAtom s) (hfin : μ s ≠ ∞)
    (hU : NullMeasurableSet U (μ.restrict s)) :
    (∀ᵐ x ∂μ.restrict s, x ∈ U) ∨ ∀ᵐ x ∂μ.restrict s, x ∉ U := by
  have hUs : μ.restrict s U = μ (U ∩ s) := restrict_apply' hs.measurableSet
  rcases hs.measure_eq_zero_or_eq inter_subset_right with h0 | heq
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 (hUs.trans h0))
  · have := isFiniteMeasure_restrict.2 hfin
    exact Or.inl ((ae_mem_iff_measure_eq hU).2 (by rw [hUs, heq, restrict_apply_univ]))

/-- **Finite-mass atoms are points.** A finite-mass atom of a measure on a countably separated
measurable space is concentrated on one of its points. -/
theorem IsAtom.exists_measure_sdiff_singleton_eq_zero_of_measure_ne_top [CountablySeparated X]
    {s : Set X} (hs : μ.IsAtom s) (hfin : μ s ≠ ∞) : ∃ x ∈ s, μ (s \ {x}) = 0 := by
  have hl : ∀ U, MeasurableSet U → U ∈ ae (μ.restrict s) ∨ Uᶜ ∈ ae (μ.restrict s) :=
    fun U hU ↦ hs.ae_mem_or_ae_notMem_restrict hfin hU.nullMeasurableSet
  have : HasCountableSeparatingOn X MeasurableSet s :=
    HasCountableSeparatingOn.mono (fun _ h ↦ h) (subset_univ s)
  obtain ⟨x, hxs, hx⟩ := exists_mem_singleton_mem_of_mem_of_nonempty_of_forall_separating
    MeasurableSet (ae_restrict_mem hs.measurableSet) (nonempty_of_measure_ne_zero hs.pos.ne') hl
  refine ⟨x, hxs, ?_⟩
  rwa [mem_ae_iff, restrict_apply' hs.measurableSet, ← sdiff_eq_compl_inter] at hx

/-- **Atoms are points.** An atom of a measure on a countably separated measurable space, on which
the measure is σ-finite, is concentrated on one of its points. -/
theorem IsAtom.exists_measure_sdiff_singleton_eq_zero [CountablySeparated X] {s : Set X}
    [SigmaFinite (μ.restrict s)] (hs : μ.IsAtom s) : ∃ x ∈ s, μ (s \ {x}) = 0 :=
  hs.exists_measure_sdiff_singleton_eq_zero_of_measure_ne_top hs.measure_ne_top

/-- A measure on a countably separated measurable space with zero mass on every singleton has no
finite-mass atoms. -/
theorem not_isAtom_of_nullSingletonClass_of_measure_ne_top [CountablySeparated X]
    [NullSingletonClass μ] {s : Set X} (hfin : μ s ≠ ∞) : ¬ μ.IsAtom s := fun hs ↦ by
  obtain ⟨x, -, hx⟩ := hs.exists_measure_sdiff_singleton_eq_zero_of_measure_ne_top hfin
  exact hs.pos.ne'
    (measure_mono_null (subset_sdiff_union s {x}) (measure_union_null hx (measure_singleton x)))

/-- A measure on a countably separated measurable space with zero mass on every singleton has no
atoms on which the measure is σ-finite. -/
theorem not_isAtom_of_nullSingletonClass [CountablySeparated X] [NullSingletonClass μ] (s : Set X)
    [SigmaFinite (μ.restrict s)] : ¬ μ.IsAtom s := fun hs ↦
  not_isAtom_of_nullSingletonClass_of_measure_ne_top hs.measure_ne_top hs

/-- A σ-finite measure on a countably separated measurable space with zero mass on every singleton
has no atoms. For instance, the Lebesgue measure on the unit interval has no atoms.

This is not an instance, for the reason recorded at the converse
`MeasureTheory.NoAtoms.nullSingletonClass`. -/
theorem noAtoms_of_nullSingletonClass [CountablySeparated X] [NullSingletonClass μ]
    [SigmaFinite μ] : NoAtoms μ :=
  ⟨fun s ↦ not_isAtom_of_nullSingletonClass s⟩

end MeasureTheory.Measure

namespace TauCeti

open Measure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open Function in
/-- **Atom partitions generating the σ-algebra.** Let pairwise disjoint measurable sets `Aᵢ` of
positive measure cover `X` and generate its σ-algebra. Then every set of finite measure lies in the
union of countably many of the `Aᵢ`, even if there are uncountably many of them: each set of the
generated σ-algebra or its complement lies in countably many `Aᵢ`
(`MeasurableSet.exists_countable_subset_biUnion_or_compl_subset_biUnion`), and a set of finite
measure contains only countably many of the `Aᵢ`. -/
theorem exists_countable_subset_biUnion_of_le_generateFrom {ι : Type*} {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hA0 : ∀ i, μ (A i) ≠ 0) (hd : Pairwise (Disjoint on A))
    (hcov : ⋃ i, A i = univ) (hgen : ‹MeasurableSpace X› ≤ MeasurableSpace.generateFrom (range A))
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ∃ J : Set ι, J.Countable ∧ s ⊆ ⋃ i ∈ J, A i := by
  obtain h | ⟨J, hJ, hJs⟩ :=
    (hgen s hs).exists_countable_subset_biUnion_or_compl_subset_biUnion
  · exact h
  -- Only countably many `Aᵢ` meet `s` in positive measure; every `Aᵢ` with `i ∉ J` lies in `s`.
  have hK := countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ (fun i ↦ (hA i).inter hs)
    (fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left)
    (ne_top_of_le_ne_top hμs (measure_mono (iUnion_subset fun i ↦ inter_subset_right)))
  refine ⟨J ∪ {i | 0 < μ (A i ∩ s)}, hJ.union hK, fun x _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ i, A i)
  refine mem_biUnion ?_ hi
  by_cases hiJ : i ∈ J
  · exact .inl hiJ
  have hAs : A i ⊆ s := fun y hy ↦ by_contra fun hys ↦ by
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hJs hys)
    exact disjoint_left.1 (hd (by rintro rfl; exact hiJ hj)) hy hyj
  refine .inr ?_
  rw [mem_ofPred_eq, inter_eq_left.2 hAs]
  exact pos_iff_ne_zero.2 (hA0 i)

end TauCeti

namespace MeasureTheory

open Filter Measure TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **An a.e. strongly measurable map is a.e. constant when the measure splits no set.** If almost
every point lies in a given measurable set, or almost every point lies outside it, for every
measurable set, then a map into a nonempty metrizable space that is a.e. strongly measurable agrees
almost everywhere with a constant. The measure may be infinite: the hypothesis holds for the
restriction of `μ` to any set all of whose measurable subsets are null or co-null in it, even when
those subsets have infinite measure. The proof follows Mathlib's
`QuasiErgodic.ae_eq_const_of_ae_eq_comp_ae`, with the hypothesis in place of quasi-ergodicity. -/
theorem AEStronglyMeasurable.exists_ae_eq_const_of_forall_ae_mem_or_ae_notMem {Y : Type*}
    [TopologicalSpace Y] [MetrizableSpace Y] [Nonempty Y] {f : X → Y}
    (hf : AEStronglyMeasurable f μ)
    (h : ∀ U, MeasurableSet U → (∀ᵐ x ∂μ, x ∈ U) ∨ ∀ᵐ x ∂μ, x ∉ U) :
    ∃ y : Y, f =ᵐ[μ] fun _ ↦ y := by
  borelize Y
  obtain ⟨t, ht, hft⟩ := hf.isSeparable_ae_range
  have := ht.secondCountableTopology
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet hft
    fun U hU ↦ ?_
  -- Replace the null-measurable preimage by a measurable set equal to it almost everywhere.
  have hae := (hf.aemeasurable.nullMeasurable hU).toMeasurable_ae_eq
  refine (h _ (measurableSet_toMeasurable μ (f ⁻¹' U))).imp (fun h' ↦ ?_) fun h' ↦ ?_
  · filter_upwards [h', hae] with x hx hx' using hx'.1 hx
  · filter_upwards [h', hae] with x hx hx' using mt hx'.2 hx

/-- **An a.e. strongly measurable map is a.e. constant on a finite-mass atom.** A map into a
metrizable space that is a.e. strongly measurable on a measurable atom `A` of finite mass agrees
almost everywhere on `A` with a constant. Unlike `AEMeasurable.exists_ae_eq_const_restrict_of_atom`,
the target need not be a standard Borel space. This is the case of
`MeasureTheory.AEStronglyMeasurable.exists_ae_eq_const_of_forall_ae_mem_or_ae_notMem` given by the
atom dichotomy `IsAtom.ae_mem_or_ae_notMem_restrict`. -/
theorem AEStronglyMeasurable.exists_ae_eq_const_restrict_of_atom {Y : Type*} [TopologicalSpace Y]
    [MetrizableSpace Y] {f : X → Y} {A : Set X} (hf : AEStronglyMeasurable f (μ.restrict A))
    (hAfin : μ A ≠ ∞) (hAatom : μ.IsAtom A) : ∃ y : Y, f =ᵐ[μ.restrict A] fun _ ↦ y :=
  have : Nonempty Y := ⟨f hAatom.nonempty.some⟩
  hf.exists_ae_eq_const_of_forall_ae_mem_or_ae_notMem fun _ hU ↦
    hAatom.ae_mem_or_ae_notMem_restrict hAfin hU.nullMeasurableSet

end MeasureTheory
