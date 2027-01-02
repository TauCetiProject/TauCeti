/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.Measure.Cumulative
public import TauCeti.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.Topology.Connected.Basic

/-!
# Collapsing finitely many subintervals of the unit interval by length

Let `Icc (a i) (b i)` be finitely many pairwise disjoint subintervals of the unit interval, none
of them the whole interval. The map that sends `t` to the length of the part of `[0, t]` outside
these intervals, divided by the length of the part of `[0, 1]` outside them, is a continuous
monotone map of the unit interval onto itself that is constant on each of the intervals and
identifies no two points otherwise. It is the cumulative function of Lebesgue measure conditioned
on the complement of the intervals, and it is piecewise linear, with an explicit formula.

For infinite families `TauCeti.exists_collapsing` still gives a collapsing map, but not this one:
the complement of the intervals can be null, as it is for the closures of the middle thirds that
are removed in the construction of the Cantor set. What finiteness is used for is that a
nondegenerate interval not contained in one of the given ones contains a nonempty open set outside
all of them.

## Main results

* `TauCeti.unitInterval.volume_compl_iUnion_Icc_inter_Ioc_eq_zero_iff`: the null intervals of the
  complement.
* `TauCeti.unitInterval.isProbabilityMeasure_cond_compl_iUnion_Icc`: the complement has positive
  length, so that Lebesgue measure can be conditioned on it.
* `TauCeti.unitInterval.cumulative_cond_compl_iUnion_Icc_eq_iff`: the cumulative function of the
  conditioned measure collapses exactly the given intervals. It is a monotone quotient map by
  `MeasureTheory.Measure.monotone_cumulative` and
  `MeasureTheory.Measure.isQuotientMap_cumulative`.
* `TauCeti.unitInterval.coe_cumulative_cond_compl_iUnion_Icc`: the explicit formula.
-/

public section

open Set Function MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.unitInterval

variable {ι : Type*} {a b : ι → I}

/-- The cumulative function of Lebesgue measure on the unit interval is the identity. -/
@[simp]
theorem cumulative_volume : (volume : Measure I).cumulative = id :=
  funext fun t ↦ Subtype.ext <| by simp [measureReal_def, t.property.1]

section Finite

variable [Finite ι]

/-- Outside finitely many pairwise disjoint closed intervals, there is a set of positive length
between any two points that do not lie in a common interval of the family. -/
theorem volume_compl_iUnion_Icc_inter_Ioc_eq_zero_iff
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) {s t : I} (hst : s < t) :
    volume ((⋃ i, Icc (a i) (b i))ᶜ ∩ Ioc s t) = 0 ↔ ∃ i, a i ≤ s ∧ t ≤ b i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hs, ht⟩ ↦ ?_⟩
  · -- The open set `Ioo s t \ ⋃ i, Icc (a i) (b i)` is null, hence empty.
    have hU : IsOpen ((⋃ i, Icc (a i) (b i))ᶜ ∩ Ioo s t) :=
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc).isOpen_compl.inter isOpen_Ioo
    have hsub : Ioo s t ⊆ ⋃ i, Icc (a i) (b i) := by
      rw [← disjoint_compl_left_iff_subset, disjoint_iff_inter_eq_empty]
      exact hU.measure_eq_zero_iff volume |>.1 <|
        measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) h
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hst
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hm)
    have hIoo : Ioo s t ⊆ Icc (a i) (b i) :=
      isPreconnected_Ioo.subset_of_subset_iUnion_of_isClosed (locallyFinite_of_finite _)
        (fun _ ↦ isClosed_Icc) hd hsub ⟨m, hm, hi⟩
    have hIcc : Icc s t ⊆ Icc (a i) (b i) :=
      closure_Ioo hst.ne ▸ closure_minimal hIoo isClosed_Icc
    exact ⟨i, (Icc_subset_Icc_iff hst.le).1 hIcc⟩
  · have : (⋃ i, Icc (a i) (b i))ᶜ ∩ Ioc s t = ∅ :=
      disjoint_iff_inter_eq_empty.1 <| disjoint_compl_left_iff_subset.2 <|
        subset_iUnion_of_subset i (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht))
    rw [this, measure_empty]

/-- The complement of finitely many pairwise disjoint closed subintervals of the unit interval,
none of them the whole interval, has positive length. -/
theorem isProbabilityMeasure_cond_compl_iUnion_Icc
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hne : ∀ i, ¬ (a i = 0 ∧ b i = 1)) :
    IsProbabilityMeasure (volume : Measure I)[|(⋃ i, Icc (a i) (b i))ᶜ] := by
  refine cond_isProbabilityMeasure fun h ↦ ?_
  obtain ⟨i, hi, hi'⟩ := (volume_compl_iUnion_Icc_inter_Ioc_eq_zero_iff hd zero_lt_one).1
    (measure_mono_null inter_subset_left h)
  exact hne i ⟨le_antisymm hi nonneg', le_antisymm le_one' hi'⟩

/-- **Collapsing finitely many intervals by length.** The cumulative function of Lebesgue measure
conditioned on the complement of finitely many pairwise disjoint closed intervals identifies two
distinct points exactly when they lie in a common interval of the family. -/
theorem cumulative_cond_compl_iUnion_Icc_eq_iff
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i)))
    [IsProbabilityMeasure (volume : Measure I)[|(⋃ i, Icc (a i) (b i))ᶜ]] {s t : I}
    (hst : s < t) :
    (volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative s =
        (volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative t ↔ ∃ i, a i ≤ s ∧ t ≤ b i := by
  have hm : MeasurableSet (⋃ i, Icc (a i) (b i))ᶜ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).compl
  rw [Measure.cumulative_eq_cumulative_iff _ hst.le, cond_apply hm, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right (measure_ne_top _ _),
    volume_compl_iUnion_Icc_inter_Ioc_eq_zero_iff hd hst]

end Finite

/-- The part of `[0, t]` outside finitely many pairwise disjoint closed intervals has length `t`
minus the lengths of the parts of the intervals in `[0, t]`. -/
theorem volume_real_compl_iUnion_Icc_inter_Iic [Fintype ι]
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (t : I) :
    volume.real ((⋃ i, Icc (a i) (b i))ᶜ ∩ Iic t) =
      t - ∑ i, max (min (t : ℝ) (b i) - a i) 0 := by
  have hu : volume.real ((⋃ i, Icc (a i) (b i)) ∩ Iic t) =
      ∑ i, max (min (t : ℝ) (b i) - a i) 0 := by
    rw [iUnion_inter, measureReal_iUnion_fintype
      (fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left)
      fun i ↦ measurableSet_Icc.inter measurableSet_Iic]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : Icc (a i) (b i) ∩ Iic t = Icc (a i) (min t (b i)) := by
      ext x
      simp [and_assoc, and_comm]
    rw [h, measureReal_def, unitInterval.volume_Icc, ENNReal.toReal_ofReal', Icc.coe_inf]
  have h := measureReal_inter_add_sdiff (μ := volume) (s := Iic t)
    (MeasurableSet.iUnion fun i ↦ measurableSet_Icc (a := a i) (b := b i))
  rw [inter_comm, hu, Set.sdiff_eq, inter_comm (Iic t)] at h
  have ht : volume.real (Iic t) = t := by simp [measureReal_def, t.property.1]
  linarith

/-- The explicit formula for the map that collapses finitely many pairwise disjoint closed
intervals by length. -/
theorem coe_cumulative_cond_compl_iUnion_Icc [Fintype ι]
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hab : ∀ i, a i ≤ b i)
    [IsProbabilityMeasure (volume : Measure I)[|(⋃ i, Icc (a i) (b i))ᶜ]] (t : I) :
    ((volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative t : ℝ) =
      (t - ∑ i, max (min (t : ℝ) (b i) - a i) 0) / (1 - ∑ i, ((b i : ℝ) - a i)) := by
  have h1 := volume_real_compl_iUnion_Icc_inter_Iic hd 1
  have htop : IsTop (1 : I) := fun _ ↦ le_one'
  rw [htop.Iic_eq, inter_univ] at h1
  have hm : MeasurableSet (⋃ i, Icc (a i) (b i))ᶜ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).compl
  rw [Measure.coe_cumulative, cond_real_apply hm.nullMeasurableSet,
    volume_real_compl_iUnion_Icc_inter_Iic hd, h1]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Icc.coe_one, min_eq_right (b i).property.2,
    max_eq_left (sub_nonneg.2 (Subtype.coe_le_coe.2 (hab i)))]

end TauCeti.unitInterval
