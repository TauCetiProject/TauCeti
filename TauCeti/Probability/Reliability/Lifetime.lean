/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Reliability.AliveSet
public import TauCeti.Probability.Reliability.PathsAndCuts
import Mathlib.Data.Fintype.Order

/-!
# System lifetime and survival function

This module defines the lifetime of a system `W : Finset (Finset ι)` from component lifetimes
`x : ι → ℝ`, establishes its order, path, and cut representations, proves the event identity
connecting `lifetime W` to `aliveSet`, and computes the survival function and support of the
pushforward law `(Measure.pi ν).map (lifetime W)` for independent components.

* `lifetime W x` is `⨆ P : W, ⨅ i : (P : Finset ι), x i`, the largest over working sets of the
  smallest component lifetime in the set.

## Main definitions

* `TauCeti.Reliability.lifetime`: the system lifetime induced by component lifetimes `x : ι → ℝ`.

## Main statements

* `TauCeti.Reliability.lt_lifetime_iff`: for a nonempty system in which the empty set fails,
  `t < lifetime W x` exactly when some working set has all component lifetimes exceeding `t`.
* `TauCeti.Reliability.lt_lifetime_iff_aliveSet_mem`: for a monotone system `W`,
  `t < lifetime W x` exactly when `aliveSet t x ∈ W`.
* `TauCeti.Reliability.iInf_le_lifetime`, `TauCeti.Reliability.lifetime_le_iSup`: componentwise
  infimum and supremum bounds on `lifetime W x`.
* `TauCeti.Reliability.lifetime_eq_lifetime_minimalPaths`,
  `TauCeti.Reliability.lifetime_eq_iInf_minimalCuts`: the path and cut representations of the
  system lifetime.
* `TauCeti.Reliability.lifetime_singleton_univ`, `TauCeti.Reliability.lifetime_parallelSystem`:
  closed-form lifetimes of the series and parallel systems.
* `TauCeti.Reliability.measurable_lifetime`: `lifetime W` is measurable.
* `TauCeti.Reliability.measureReal_lt_lifetime`,
  `TauCeti.Reliability.measureReal_map_lifetime_Ioi`: for a monotone system of independent
  components of laws `ν i`, the survival function of the system lifetime is `reliability W`
  evaluated at the component survival probabilities.
* `TauCeti.Reliability.map_lifetime_Iio_eq_zero_of_mem`,
  `TauCeti.Reliability.map_lifetime_Iio_eq_zero`: lower-support preservation for independent
  component lifetimes.

## References

* P. Y. Mteza, *Bounds for the reliability of binary coherent systems*, MSc dissertation,
  University of the Witwatersrand, 2013, http://hdl.handle.net/10539/13430:
  Sections 2.4 and 2.9.
* J. Enger, *Om IFRA-fördelningar*, course note, Matematisk statistik, KTH (SF2937),
  https://www.math.kth.se/matstat/gru/sf2937/ifra.pdf: Sats 4.
-/

public section

open Finset MeasureTheory Set

namespace TauCeti.Reliability

variable {ι : Type*}

/-! ### System lifetime and order characterizations -/

/-- The lifetime of the system `W` when component `i` has lifetime `x i`: the largest over working
sets of the smallest component lifetime in the set. -/
noncomputable def lifetime (W : Finset (Finset ι)) (x : ι → ℝ) : ℝ :=
  ⨆ P : W, ⨅ i : (P : Finset ι), x i

/-- Unfolding lemma for `lifetime`. -/
theorem lifetime_def (W : Finset (Finset ι)) (x : ι → ℝ) :
    lifetime W x = ⨆ P : W, ⨅ i : (P : Finset ι), x i :=
  (rfl)

/-- The empty system has lifetime `0`. -/
@[simp]
theorem lifetime_empty (x : ι → ℝ) : lifetime (∅ : Finset (Finset ι)) x = 0 := by
  rw [lifetime_def, Real.iSup_of_isEmpty]

/-- The lifetime of a singleton family `{s}` is the infimum of the component lifetimes in `s`. -/
theorem lifetime_singleton (s : Finset ι) (x : ι → ℝ) :
    lifetime ({s} : Finset (Finset ι)) x = ⨅ i : s, x i := by
  rw [lifetime_def]
  exact ciSup_unique (s := fun P : ({s} : Finset (Finset ι)) ↦ ⨅ i : (P : Finset ι), x i)

/-- The system lifetime is at least the minimum component lifetime of any working set. -/
theorem iInf_le_lifetime_of_mem {W : Finset (Finset ι)} {P : Finset ι} (hPW : P ∈ W) (x : ι → ℝ) :
    (⨅ i : P, x i) ≤ lifetime W x := by
  rw [lifetime_def]
  exact le_ciSup (f := fun Q : W ↦ ⨅ i : (Q : Finset ι), x i)
    (Set.finite_range _).bddAbove ⟨P, hPW⟩

/-- For a nonempty system in which the empty set fails, `t < lifetime W x` exactly when some
working set has all of its component lifetimes exceeding `t`. -/
theorem lt_lifetime_iff {W : Finset (Finset ι)} (hW : W.Nonempty) (h0 : ∅ ∉ W) {t : ℝ}
    {x : ι → ℝ} :
    t < lifetime W x ↔ ∃ P ∈ W, ∀ i ∈ P, t < x i := by
  have : Nonempty W := hW.coe_sort
  rw [lifetime_def, lt_ciSup_iff (Set.finite_range _).bddAbove]
  constructor
  · rintro ⟨P, hP⟩
    have : Nonempty (P : Finset ι) :=
      (Finset.ne_empty_iff_nonempty.mp fun h ↦ h0 (h ▸ P.prop)).coe_sort
    exact ⟨P.val, P.prop, fun i hi ↦ Finite.lt_ciInf_iff.mp hP ⟨i, hi⟩⟩
  · rintro ⟨P, hPW, hP⟩
    have : Nonempty P := (Finset.ne_empty_iff_nonempty.mp fun h ↦ h0 (h ▸ hPW)).coe_sort
    exact ⟨⟨P, hPW⟩, Finite.lt_ciInf_iff.mpr fun i ↦ hP i.val i.prop⟩

/-- **Lifetime event identity.** For a monotone system, the system lifetime exceeds `t` exactly
when the set of components alive at `t` is a working set. -/
theorem lt_lifetime_iff_aliveSet_mem [Fintype ι] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W)
    {t : ℝ} {x : ι → ℝ} :
    t < lifetime W x ↔ aliveSet t x ∈ W := by
  rw [lt_lifetime_iff ⟨Finset.univ, hW.univ_mem⟩ hW.empty_notMem]
  constructor
  · rintro ⟨P, hPW, hP⟩
    have hsub : P ⊆ aliveSet t x := fun i hi ↦ mem_aliveSet.mpr (hP i hi)
    exact mem_coe.mp (hW.isUpperSet hsub (mem_coe.mpr hPW))
  · intro halive
    exact ⟨aliveSet t x, halive, fun _ hi ↦ mem_aliveSet.mp hi⟩

/-- If `W` contains a nonempty working set, the system lifetime is at least the infimum of the
component lifetimes. -/
theorem iInf_le_lifetime [Finite ι] {W : Finset (Finset ι)} (hW : ∃ P ∈ W, P.Nonempty)
    (x : ι → ℝ) :
    (⨅ i, x i) ≤ lifetime W x := by
  obtain ⟨P, hPW, hP⟩ := hW
  have : Nonempty P := hP.coe_sort
  exact (le_ciInf fun (i : P) ↦ ciInf_le (Set.finite_range x).bddBelow i.val).trans
    (iInf_le_lifetime_of_mem hPW x)

/-- If `W` is nonempty and the empty set fails, the system lifetime is at most the supremum of the
component lifetimes. -/
theorem lifetime_le_iSup [Finite ι] {W : Finset (Finset ι)} (hW : W.Nonempty) (h0 : ∅ ∉ W)
    (x : ι → ℝ) :
    lifetime W x ≤ ⨆ i, x i := by
  have : Nonempty W := hW.coe_sort
  rw [lifetime_def]
  refine ciSup_le fun P ↦ ?_
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp fun h ↦ h0 (h ▸ P.prop)
  exact (ciInf_le (Set.finite_range _).bddBelow (⟨i, hi⟩ : (P : Finset ι))).trans
    (le_ciSup (Set.finite_range x).bddAbove i)

/-! ### Path, cut, series, and parallel lifetime representations -/

/-- **Path representation of the system lifetime.** Whenever the empty set fails, the system
lifetime equals the supremum over minimal path sets of the minimum component lifetime in the
path. -/
theorem lifetime_eq_lifetime_minimalPaths [DecidableEq ι] {W : Finset (Finset ι)} (h0 : ∅ ∉ W)
    (x : ι → ℝ) :
    lifetime W x = lifetime (minimalPaths W) x := by
  by_cases hW : W.Nonempty
  · have hmp : (minimalPaths W).Nonempty := minimalPaths_nonempty_iff.mpr hW
    have h0' : ∅ ∉ minimalPaths W := fun h ↦ h0 (minimalPaths_subset W h)
    refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [lt_lifetime_iff hW h0, lt_lifetime_iff hmp h0']
    constructor
    · rintro ⟨Q, hQW, hQ⟩
      obtain ⟨P, hP, hPQ⟩ := exists_minimalPath_subset hQW
      exact ⟨P, hP, fun i hi ↦ hQ i (hPQ hi)⟩
    · rintro ⟨P, hP, hPt⟩
      exact ⟨P, minimalPaths_subset W hP, hPt⟩
  · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    subst hWe
    simp only [minimalPaths_empty]

/-- **Cut representation of the system lifetime.** For a system closed upwards in which the empty
set fails, the system lifetime equals the infimum over minimal cut sets of the maximum component
lifetime in the cut. -/
theorem lifetime_eq_iInf_minimalCuts [Fintype ι] [DecidableEq ι] {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) (h0 : ∅ ∉ W) (x : ι → ℝ) :
    lifetime W x = ⨅ K : minimalCuts W, ⨆ i : (K : Finset ι), x i := by
  by_cases hne : W.Nonempty
  · obtain ⟨s, hs⟩ := hne
    have huniv : Finset.univ ∈ W :=
      mem_coe.mp (hW (Finset.subset_univ s) (mem_coe.mpr hs))
    have hM : IsMonotoneSystem W := isMonotoneSystem_iff.mpr ⟨hW, h0, huniv⟩
    have : Nonempty (minimalCuts W) :=
      ((minimalCuts_nonempty_iff (W := W)).mpr fun h ↦ h0 (h.symm ▸ Finset.mem_univ _)).coe_sort
    have hKne : ∀ K : minimalCuts W, Nonempty (K : Finset ι) := fun K ↦
      (Finset.ne_empty_iff_nonempty.mp fun h ↦
        (mem_minimalCuts.mp K.prop).left (by simpa [h] using huniv)).coe_sort
    refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [lt_lifetime_iff_aliveSet_mem hM, mem_iff_forall_minimalCut_nonempty_inter hW,
      Finite.lt_ciInf_iff]
    constructor
    · intro hall K
      have : Nonempty (K : Finset ι) := hKne K
      obtain ⟨i, hi⟩ := hall K.val K.prop
      obtain ⟨hiK, hia⟩ := Finset.mem_inter.mp hi
      exact (lt_ciSup_iff (Set.finite_range _).bddAbove).mpr ⟨⟨i, hiK⟩, mem_aliveSet.mp hia⟩
    · intro hall K hK
      have : Nonempty (⟨K, hK⟩ : minimalCuts W).val := hKne ⟨K, hK⟩
      obtain ⟨i, hi⟩ := (lt_ciSup_iff (Set.finite_range _).bddAbove).mp (hall ⟨K, hK⟩)
      exact ⟨i.val, Finset.mem_inter.mpr ⟨i.prop, mem_aliveSet.mpr hi⟩⟩
  · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hWe
    have hdef : (default : ({∅} : Finset (Finset ι))).val = ∅ :=
      Finset.mem_singleton.mp (default : ({∅} : Finset (Finset ι))).prop
    rw [lifetime_empty, minimalCuts_empty,
      ciInf_unique (s := fun K : ({∅} : Finset (Finset ι)) ↦ ⨆ i : (K : Finset ι), x i),
      hdef, Real.iSup_of_isEmpty]

/-- The lifetime of the series system `{Finset.univ}` is the infimum of the component lifetimes. -/
@[simp]
theorem lifetime_singleton_univ [Fintype ι] (x : ι → ℝ) :
    lifetime ({Finset.univ} : Finset (Finset ι)) x = ⨅ i, x i := by
  rw [lifetime_singleton]
  exact (Equiv.subtypeUnivEquiv Finset.mem_univ).iInf_comp (g := x)

/-- The lifetime of the parallel system is the supremum of the component lifetimes. -/
@[simp]
theorem lifetime_parallelSystem [Fintype ι] (x : ι → ℝ) :
    lifetime (parallelSystem ι) x = ⨆ i, x i := by
  by_cases hne : Nonempty ι
  · refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [lt_lifetime_iff_aliveSet_mem isMonotoneSystem_parallelSystem, mem_parallelSystem,
      lt_ciSup_iff (Set.finite_range _).bddAbove]
    simp [Finset.Nonempty]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hpe : parallelSystem ι = ∅ := by
      ext s
      simp [Finset.eq_empty_of_isEmpty s]
    rw [hpe, lifetime_empty, Real.iSup_of_isEmpty]

/-! ### Measurability, survival function, and support -/

/-- The system lifetime `lifetime W` is measurable for every family `W`. -/
@[fun_prop]
theorem measurable_lifetime (W : Finset (Finset ι)) : Measurable (lifetime W) := by
  refine Measurable.iSup fun P ↦ Measurable.iInf fun i ↦ measurable_pi_apply i.val

/-- With independent component lifetimes of laws `ν i`, the probability that the lifetime of a
monotone system exceeds `t` is the reliability function at the component survival probabilities. -/
theorem measureReal_lt_lifetime [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W) (t : ℝ) :
    (Measure.pi ν).real {x | t < lifetime W x} =
      reliability W fun i ↦ (ν i).real (Ioi t) := by
  simp_rw [lt_lifetime_iff_aliveSet_mem hW]
  exact measureReal_aliveSet_mem ν W t

/-- The survival function of the pushforward law `(Measure.pi ν).map (lifetime W)` of a monotone
system of independent components equals `reliability W` at the component survival functions. -/
theorem measureReal_map_lifetime_Ioi [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W) (t : ℝ) :
    ((Measure.pi ν).map (lifetime W)).real (Ioi t) =
      reliability W fun i ↦ (ν i).real (Ioi t) := by
  rw [map_measureReal_apply (measurable_lifetime W) measurableSet_Ioi]
  exact measureReal_lt_lifetime ν hW t

/-- For independent σ-finite measures on a nonempty finite type, the survival function of the
series system lifetime equals `∏ i, (ν i).real (Ioi t)`. -/
theorem measureReal_map_lifetime_singleton_univ_Ioi [Fintype ι] [Nonempty ι]
    (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)] (t : ℝ) :
    ((Measure.pi ν).map (lifetime ({Finset.univ} : Finset (Finset ι)))).real (Ioi t) =
      ∏ i, (ν i).real (Ioi t) := by
  rw [map_measureReal_apply (measurable_lifetime _) measurableSet_Ioi]
  have hpre : lifetime ({Finset.univ} : Finset (Finset ι)) ⁻¹' Ioi t =
      Set.univ.pi fun _ ↦ Ioi t := by
    ext x
    simp [Finite.lt_ciInf_iff]
  rw [hpre, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]

/-- For independent component lifetimes on a nonempty finite type, the survival function of the
parallel system lifetime equals `1 - ∏ i, (1 - (ν i).real (Ioi t))`. -/
theorem measureReal_map_lifetime_parallelSystem_Ioi [Fintype ι] [Nonempty ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℝ) :
    ((Measure.pi ν).map (lifetime (parallelSystem ι))).real (Ioi t) =
      1 - ∏ i, (1 - (ν i).real (Ioi t)) := by
  classical
  rw [measureReal_map_lifetime_Ioi ν isMonotoneSystem_parallelSystem t, reliability_parallelSystem]

/-- If `P ∈ W` is a nonempty working set and every component `i ∈ P` has lifetime supported on
`[t, ∞)`, then so does the system lifetime. -/
theorem map_lifetime_Iio_eq_zero_of_mem [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] {W : Finset (Finset ι)} {P : Finset ι} (hPW : P ∈ W)
    (hP : P.Nonempty) {t : ℝ} (hν : ∀ i ∈ P, ν i (Iio t) = 0) :
    ((Measure.pi ν).map (lifetime W)) (Iio t) = 0 := by
  rw [Measure.map_apply (measurable_lifetime W) measurableSet_Iio]
  have : Nonempty P := hP.coe_sort
  have hsub : lifetime W ⁻¹' Iio t ⊆ ⋃ i : P, Function.eval i.val ⁻¹' Iio t := by
    intro x hx
    have hinf : (⨅ i : P, x i) < t := (iInf_le_lifetime_of_mem hPW x).trans_lt hx
    obtain ⟨i, hi⟩ := (ciInf_lt_iff (Set.finite_range _).bddBelow).mp hinf
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact measure_mono_null hsub
    (measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null ν (hν i.val i.prop))

/-- If `W` contains a nonempty working set and every component lifetime is supported on `[t, ∞)`,
then so is the system lifetime. -/
theorem map_lifetime_Iio_eq_zero [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] {W : Finset (Finset ι)} (hW : ∃ P ∈ W, P.Nonempty) {t : ℝ}
    (hν : ∀ i, ν i (Iio t) = 0) :
    ((Measure.pi ν).map (lifetime W)) (Iio t) = 0 := by
  obtain ⟨P, hPW, hP⟩ := hW
  exact map_lifetime_Iio_eq_zero_of_mem ν hPW hP fun i _ ↦ hν i

/-! ### Sharpness checks -/

section Examples

/-- Sharpness of `IsUpperSet` in `lt_lifetime_iff_aliveSet_mem`: on `Fin 3`, the family
`W = {{0}, Finset.univ}` satisfies `∅ ∉ W` and `Finset.univ ∈ W` (not `IsUpperSet`), and at
`x = (2, 2, 0)` and `t = 1`, `1 < lifetime W x` holds while `aliveSet 1 x = {0, 1} ∉ W`. -/
example :
    let W : Finset (Finset (Fin 3)) := {{0}, Finset.univ}
    let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 2
    ∅ ∉ W ∧ Finset.univ ∈ W ∧ (1 : ℝ) < lifetime W x ∧ aliveSet 1 x ∉ W := by
  intro W x
  have h1 : (∅ : Finset (Fin 3)) ∉ W := by decide
  have h2 : Finset.univ ∈ W := by decide
  have hlt : (1 : ℝ) < lifetime W x := by
    rw [lt_lifetime_iff ⟨Finset.univ, h2⟩ h1]
    refine ⟨{0}, by decide, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    simp [x]
  have halive : aliveSet 1 x = {0, 1} := by
    ext i
    fin_cases i <;> simp [x]
  exact ⟨h1, h2, hlt, by rw [halive]; decide⟩

/-- Sharpness of `∅ ∉ W` in `lt_lifetime_iff_aliveSet_mem`: on `Fin 1`, `W = Finset.univ` is
closed upwards with `Finset.univ ∈ W`, yet at `x = fun _ ↦ -1` and `t = 1`, `aliveSet 1 x ∈ W`
while `¬ (1 < lifetime W x)`. -/
example :
    let W : Finset (Finset (Fin 1)) := Finset.univ
    let x : Fin 1 → ℝ := fun _ ↦ -1
    IsUpperSet (W : Set (Finset (Fin 1))) ∧ Finset.univ ∈ W ∧
      aliveSet 1 x ∈ W ∧ ¬ ((1 : ℝ) < lifetime W x) := by
  intro W x
  refine ⟨by intro s t _ _; simp [W], by simp [W], by simp [W], ?_⟩
  have : Nonempty W := ⟨⟨Finset.univ, by simp [W]⟩⟩
  rw [lifetime_def, lt_ciSup_iff (Set.finite_range _).bddAbove]
  rintro ⟨⟨P, _⟩, hP⟩
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp at hP
    linarith
  · have : Nonempty P := hPne.coe_sort
    obtain ⟨i, hi⟩ := hPne
    have := Finite.lt_ciInf_iff.mp hP ⟨i, hi⟩
    simp [x] at this
    linarith

/-- Sharpness of `Finset.univ ∈ W` in `lt_lifetime_iff_aliveSet_mem`: on `Fin 1`, `W = ∅` is
closed upwards with `∅ ∉ W`, yet at `x = fun _ ↦ 0` and `t = -1`, `-1 < lifetime W x` while
`aliveSet (-1) x ∉ W`. -/
example :
    let W : Finset (Finset (Fin 1)) := ∅
    let x : Fin 1 → ℝ := fun _ ↦ 0
    IsUpperSet (W : Set (Finset (Fin 1))) ∧ ∅ ∉ W ∧
      (-1 : ℝ) < lifetime W x ∧ aliveSet (-1) x ∉ W := by
  intro W x
  refine ⟨by intro s t _ hs; simp [W] at hs, by simp [W], ?_, by simp [W]⟩
  rw [lifetime_empty]
  norm_num

/-- Sharpness of `∅ ∉ W` in `lifetime_eq_lifetime_minimalPaths` and `lifetime_eq_iInf_minimalCuts`:
on `Fin 1`, `W = Finset.univ` is closed upwards with `Finset.univ ∈ W`, yet at `x = fun _ ↦ 2`,
`lifetime W x = 2` while both `lifetime (minimalPaths W) x` and the infimum over `minimalCuts W`
equal `0`. -/
example :
    let W : Finset (Finset (Fin 1)) := Finset.univ
    let x : Fin 1 → ℝ := fun _ ↦ 2
    lifetime W x ≠ lifetime (minimalPaths W) x ∧
      lifetime W x ≠ ⨅ K : minimalCuts W, ⨆ i : (K : Finset (Fin 1)), x i := by
  intro W x
  have hge : (2 : ℝ) ≤ lifetime W x := by
    have hinf : (⨅ i : Fin 1, x i) = 2 := by simp [x]
    exact hinf ▸ iInf_le_lifetime ⟨Finset.univ, Finset.mem_univ _, Finset.univ_nonempty⟩ x
  have hpath0 : lifetime (minimalPaths W) x = 0 := by
    rw [minimalPaths_univ, lifetime_singleton]
    simp
  have hcut0 : (⨅ K : minimalCuts W, ⨆ i : (K : Finset (Fin 1)), x i) = 0 := by
    have : IsEmpty (minimalCuts W) := Finset.isEmpty_coe_sort.mpr minimalCuts_univ
    rw [Real.iInf_of_isEmpty]
  exact ⟨by linarith, by linarith⟩

end Examples

end TauCeti.Reliability
