/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Exploration measure operations: top height, erasure, and concatenation

Duquesne and Le Gall's exploration process of a spectrally positive Lévy process takes values in
finite measures on `[0, ∞)` and satisfies a strong Markov identity expressed through three
measure operations (Duquesne–Le Gall, *Random Trees, Lévy Processes and Spatial Branching
Processes*, §1.2, pp. 26–29):

* `MeasureTheory.Measure.topHeight`: for a measure `μ` on `ℝ`, the least nonnegative cutoff `h ≥ 0`
  with a null upper tail `μ (Ioi h) = 0` (implemented as `(essSup ENNReal.ofReal μ).toReal`), with
  fallback value `0` when no such cutoff exists;
* `MeasureTheory.Measure.killTop`: the erasure operator `k_a μ` which, for a finite measure `μ` and
  `a : ℝ`, removes mass `min (μ univ) (ENNReal.ofReal a)` from the top of `μ`, leaving total mass
  `μ univ - ENNReal.ofReal a` (and returning `0` on infinite measures for `a > 0`), characterized by
  `killTop a μ (Iic x) = min (μ (Iic x)) (μ univ - ENNReal.ofReal a)`;
* `MeasureTheory.Measure.concatMeasure`: for measures `μ, ν` on `ℝ`, translation of `ν` by
  `topHeight μ` followed by addition: `[μ, ν] = μ + ν.map (· + topHeight μ)`. When `μ` has a null
  upper tail and `ν` is carried by `[0, ∞)` (`ν (Iio 0) = 0`), this stacks `ν` on top of `μ`.

## Main results

* `MeasureTheory.Measure.measure_Ioi_topHeight` and `MeasureTheory.Measure.topHeight_le_iff`: when
  `μ` has a null upper tail, `topHeight μ` is the least nonnegative height above which `μ` vanishes.
* `MeasureTheory.Measure.topHeight_add` and `MeasureTheory.Measure.topHeight_map_add_const`:
  behavior of `topHeight` under addition and nonnegative translation.
* `MeasureTheory.Measure.killTop_apply_Iic` and `MeasureTheory.Measure.killTop_apply_univ`: for a
  finite measure `μ`, the defining cumulative-mass identity and total mass
  `μ univ - ENNReal.ofReal a` of `killTop`.
* `MeasureTheory.Measure.killTop_le`: for an arbitrary measure `μ`, erasure is dominated by `μ`.
* `MeasureTheory.Measure.killTop_killTop`: the semigroup property
  `killTop b (killTop a μ) = killTop (a + b) μ` for `0 ≤ a` and `0 ≤ b`.
* `MeasureTheory.Measure.concatMeasure_apply_Ioi_topHeight_add_eq_zero`,
  `MeasureTheory.Measure.topHeight_concatMeasure`, and `MeasureTheory.Measure.concatMeasure_assoc`:
  when `μ` and `ν` have null upper tails, `concatMeasure μ ν` vanishes above
  `topHeight μ + topHeight ν`, `topHeight` is additive, and `concatMeasure` is associative for
  arbitrary `ρ`.
* `MeasureTheory.Measure.killTop_concatMeasure_of_le` and
  `MeasureTheory.Measure.killTop_concatMeasure_of_ge`: erasure on a concatenation of two finite
  measures, with `μ` having a null upper tail and `ν` carried by `[0, ∞)`.

## References

* T. Duquesne and J.-F. Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*,
  Astérisque 281 (2002), §1.2, pp. 26–29.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-! ### Top height -/

/-- For a measure `μ` on `ℝ`, the least nonnegative cutoff `h ≥ 0` with `μ (Ioi h) = 0`, defined as
`(essSup ENNReal.ofReal μ).toReal`. Returns `0` for the zero measure and as a fallback value if
`μ (Ioi h) ≠ 0` for all `h ≥ 0`. -/
def topHeight (μ : Measure ℝ) : ℝ :=
  (essSup ENNReal.ofReal μ).toReal

/-- Defining equation of `topHeight`. -/
theorem topHeight_def (μ : Measure ℝ) :
    topHeight μ = (essSup ENNReal.ofReal μ).toReal := (rfl)

/-- The top height is always nonnegative. -/
theorem topHeight_nonneg (μ : Measure ℝ) : 0 ≤ topHeight μ :=
  ENNReal.toReal_nonneg

/-- The top height of the zero measure is `0`. -/
@[simp]
theorem topHeight_zero : topHeight 0 = 0 := by
  simp [topHeight_def]

/-- Any nonnegative cutoff with a null upper tail bounds `topHeight μ` from above. -/
theorem topHeight_le {μ : Measure ℝ} {h : ℝ} (hh : 0 ≤ h) (hμ : μ (Ioi h) = 0) :
    topHeight μ ≤ h :=
  ENNReal.toReal_le_of_le_ofReal hh ((essSup_ofReal_le_ofReal_iff μ hh).2 hμ)

/-- If `μ` vanishes above some height, then it vanishes above `topHeight μ`. -/
theorem measure_Ioi_topHeight {μ : Measure ℝ} (hμ : ∃ h, μ (Ioi h) = 0) :
    μ (Ioi (topHeight μ)) = 0 := by
  rw [← essSup_ofReal_le_ofReal_iff μ (topHeight_nonneg μ), topHeight_def,
    ENNReal.ofReal_toReal (essSup_ofReal_ne_top hμ)]

/-- Characterization of `topHeight μ ≤ x` for `0 ≤ x` when `μ` vanishes above some height. -/
theorem topHeight_le_iff {μ : Measure ℝ} (hμ : ∃ h, μ (Ioi h) = 0) {x : ℝ} (hx : 0 ≤ x) :
    topHeight μ ≤ x ↔ μ (Ioi x) = 0 :=
  ⟨fun h ↦ measure_mono_null (Ioi_subset_Ioi h) (measure_Ioi_topHeight hμ), topHeight_le hx⟩

/-- If `μ` has no null upper tail, then `topHeight μ = 0` (the fallback value). -/
theorem topHeight_of_forall_measure_Ioi_ne_zero {μ : Measure ℝ} (h : ∀ r, μ (Ioi r) ≠ 0) :
    topHeight μ = 0 := by
  have htop : essSup ENNReal.ofReal μ = ⊤ := by
    by_contra hne
    have hle : essSup ENNReal.ofReal μ ≤ ENNReal.ofReal (essSup ENNReal.ofReal μ).toReal := by
      rw [ENNReal.ofReal_toReal hne]
    exact h _ ((essSup_ofReal_le_ofReal_iff μ ENNReal.toReal_nonneg).1 hle)
  rw [topHeight_def, htop, ENNReal.toReal_top]

/-- `topHeight μ` equals `sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0}` unconditionally. -/
theorem topHeight_eq_sInf (μ : Measure ℝ) :
    topHeight μ = sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0} := by
  by_cases hμ : ∃ h, μ (Ioi h) = 0
  · refine le_antisymm
      (le_csInf ⟨topHeight μ, topHeight_nonneg μ, measure_Ioi_topHeight hμ⟩
        fun h hh ↦ topHeight_le hh.1 hh.2)
      (csInf_le ⟨0, fun _ hh ↦ hh.1⟩ ⟨topHeight_nonneg μ, measure_Ioi_topHeight hμ⟩)
  · have hall : ∀ r, μ (Ioi r) ≠ 0 := fun r hr ↦ hμ ⟨r, hr⟩
    have hempty : {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun r hr ↦ hall r hr.2
    rw [topHeight_of_forall_measure_Ioi_ne_zero hall, hempty, Real.sInf_empty]

/-- Scaling a measure by a nonzero constant preserves its `topHeight`. -/
theorem topHeight_smul {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure ℝ) :
    topHeight (c • μ) = topHeight μ := by
  simp only [topHeight_def, essSup_ennreal_smul_measure hc]

/-- The top height of a Dirac mass at `x` is `max x 0`. -/
@[simp]
theorem topHeight_dirac (x : ℝ) : topHeight (Measure.dirac x) = max x 0 := by
  rw [topHeight_def, essSup_dirac, ENNReal.toReal_ofReal']

/-- `topHeight` is monotone on measures with a null upper tail. -/
theorem topHeight_mono {μ ν : Measure ℝ} (h : μ ≤ ν) (hν : ∃ r, ν (Ioi r) = 0) :
    topHeight μ ≤ topHeight ν :=
  ENNReal.toReal_mono (essSup_ofReal_ne_top hν) (essSup_mono_measure' h)

/-- The top height of a sum of measures with null upper tails is the maximum of their top
heights. -/
theorem topHeight_add {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) :
    topHeight (μ + ν) = max (topHeight μ) (topHeight ν) := by
  have h := eLpNormEssSup_add_measure (f := ENNReal.ofReal) (μ := μ) (ν := ν)
  simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self] at h
  rw [topHeight_def, topHeight_def, topHeight_def, h,
    ENNReal.toReal_max (essSup_ofReal_ne_top hμ) (essSup_ofReal_ne_top hν)]

/-- Translating a measure with positive mass on `[0, ∞)` and a null upper tail by `c ≥ 0` shifts
its top height by `c`. -/
theorem topHeight_map_add_const {μ : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hμ0 : μ (Ici 0) ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) :
    topHeight (μ.map (· + c)) = topHeight μ + c := by
  have hupper : μ.map (· + c) (Ioi (topHeight μ + c)) = 0 := by
    rw [map_add_const_apply_Ioi, add_sub_cancel_right]
    exact measure_Ioi_topHeight hμ
  refine le_antisymm (topHeight_le (add_nonneg (topHeight_nonneg μ) hc) hupper) ?_
  have hnull : μ (Ioi (topHeight (μ.map (· + c)) - c)) = 0 := by
    rw [← map_add_const_apply_Ioi]
    exact measure_Ioi_topHeight ⟨_, hupper⟩
  have hch : c ≤ topHeight (μ.map (· + c)) := by
    by_contra hlt
    push Not at hlt
    exact hμ0 (measure_mono_null (fun x hx ↦ lt_of_lt_of_le (sub_neg.mpr hlt) hx) hnull)
  linarith [topHeight_le (sub_nonneg.mpr hch) hnull]

/-! ### Erasure (`killTop`) -/

/-- The quantile cut point at which `killTop a μ` truncates a finite measure `μ` when removing
mass `a`. -/
def killTopCut (a : ℝ) (μ : Measure ℝ) : ℝ :=
  ((μ univ)⁻¹ • μ).quantile ((μ.real univ - a) / μ.real univ)

/-- Defining equation of `killTopCut`. -/
theorem killTopCut_def (a : ℝ) (μ : Measure ℝ) :
    killTopCut a μ = ((μ univ)⁻¹ • μ).quantile ((μ.real univ - a) / μ.real univ) := (rfl)

/-- The erasure operator `k_a μ` of Duquesne–Le Gall (p. 28). For a finite measure `μ` and
`a : ℝ`, it removes mass `min (μ univ) (ENNReal.ofReal a)` from the top of `μ`, leaving total mass
`μ univ - ENNReal.ofReal a` (in particular, `0` when `μ univ ≤ ENNReal.ofReal a`). For `a ≤ 0` it
returns `μ`; for a measure with `μ univ = ⊤`, every `a > 0` returns `0`. -/
def killTop (a : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  if a ≤ 0 then μ
  else if μ.real univ - a ≤ 0 then 0
  else μ.restrict (Iio (killTopCut a μ)) +
    ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) •
      Measure.dirac (killTopCut a μ)

/-- Defining equation of `killTop`. -/
theorem killTop_def (a : ℝ) (μ : Measure ℝ) :
    killTop a μ =
      if a ≤ 0 then μ
      else if μ.real univ - a ≤ 0 then 0
      else μ.restrict (Iio (killTopCut a μ)) +
        ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) •
          Measure.dirac (killTopCut a μ) := (rfl)

/-- Erasing a nonpositive mass leaves the measure unchanged. -/
@[simp]
theorem killTop_of_nonpos {a : ℝ} (ha : a ≤ 0) (μ : Measure ℝ) : killTop a μ = μ := by
  rw [killTop_def, ite_eq_left ha]

/-- Erasing zero mass leaves the measure unchanged. -/
theorem killTop_zero (μ : Measure ℝ) : killTop 0 μ = μ :=
  killTop_of_nonpos le_rfl μ

/-- Erasing a positive mass at least `μ.real univ` annihilates `μ`. -/
@[simp]
theorem killTop_eq_zero_of_measureReal_univ_le {a : ℝ} {μ : Measure ℝ}
    (ha : 0 < a) (h : μ.real univ ≤ a) :
    killTop a μ = 0 := by
  rw [killTop_def, ite_eq_right ha.not_ge, ite_eq_left (sub_nonpos.mpr h)]

/-- Erasing any mass from the zero measure yields the zero measure. -/
@[simp]
theorem killTop_measure_zero (a : ℝ) : killTop a 0 = 0 := by
  rcases le_or_gt a 0 with ha | ha
  · exact killTop_of_nonpos ha 0
  · exact killTop_eq_zero_of_measureReal_univ_le ha (by simp [ha.le])

/-- Erasing any positive mass from an infinite measure returns `0`. -/
theorem killTop_of_measure_univ_eq_top {a : ℝ} {μ : Measure ℝ}
    (ha : 0 < a) (hμ : μ univ = ⊤) : killTop a μ = 0 :=
  killTop_eq_zero_of_measureReal_univ_le ha (by simp [measureReal_def, hμ, ha.le])

/-- Explicit formula for `killTop a μ` when `0 < a` and `0 < μ.real univ - a`. -/
theorem killTop_of_pos {a : ℝ} {μ : Measure ℝ} (ha : 0 < a) (hm : 0 < μ.real univ - a) :
    killTop a μ =
      μ.restrict (Iio (killTopCut a μ)) +
        ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) •
          Measure.dirac (killTopCut a μ) := by
  rw [killTop_def, ite_eq_right ha.not_ge, ite_eq_right hm.not_ge]

private lemma killTopCut_bounds {a : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : 0 < a) (hm : 0 < μ.real univ - a) :
    μ.real (Iio (killTopCut a μ)) ≤ μ.real univ - a ∧
      μ.real univ - a ≤ μ.real (Iic (killTopCut a μ)) ∧
      ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) ≤
        μ {killTopCut a μ} := by
  have hm1 : μ.real univ - a < μ.real univ := by linarith
  have hIio : μ.real (Iio (killTopCut a μ)) ≤ μ.real univ - a :=
    measureReal_Iio_quantile_inv_univ_smul_le hm hm1
  have hIic : μ.real univ - a ≤ μ.real (Iic (killTopCut a μ)) :=
    le_measureReal_Iic_quantile_inv_univ_smul hm hm1
  refine ⟨hIio, hIic, ?_⟩
  have hsplit : μ.real (Iic (killTopCut a μ)) =
      μ.real (Iio (killTopCut a μ)) + μ.real {killTopCut a μ} := by
    rw [← measureReal_union (disjoint_singleton_right.mpr (lt_irrefl _))
      (measurableSet_singleton _), Iio_union_right]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).2
    (by rw [← measureReal_def]; linarith)

/-- Defining cumulative-mass identity for `killTop` (Duquesne–Le Gall, p. 28): for every finite
measure `μ` and every `a, x : ℝ`,
`killTop a μ (Iic x) = min (μ (Iic x)) (μ univ - ENNReal.ofReal a)`. -/
@[simp]
theorem killTop_apply_Iic (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    killTop a μ (Iic x) = min (μ (Iic x)) (μ univ - ENNReal.ofReal a) := by
  by_cases ha : a ≤ 0
  · rw [killTop_of_nonpos ha, ENNReal.ofReal_eq_zero.mpr ha, tsub_zero,
      min_eq_left (measure_mono (subset_univ _))]
  have ha' : 0 < a := not_le.mp ha
  by_cases hm : μ.real univ - a ≤ 0
  · have hle : μ univ ≤ ENNReal.ofReal a :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ univ) ha'.le).2 (sub_nonpos.mp hm)
    simp [killTop_eq_zero_of_measureReal_univ_le ha' (sub_nonpos.mp hm), tsub_eq_zero_of_le hle]
  have hm0 : 0 < μ.real univ - a := not_le.mp hm
  have hm_eq : μ univ - ENNReal.ofReal a = ENNReal.ofReal (μ.real univ - a) := by
    rw [← ofReal_measureReal (μ := μ) (s := univ), ← ENNReal.ofReal_sub _ ha'.le]
  rw [killTop_of_pos ha' hm0, hm_eq]
  by_cases hxr : x < killTopCut a μ
  · have hle : μ (Iic x) ≤ ENNReal.ofReal (μ.real univ - a) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hm0.le).2
        (measureReal_Iic_lt_of_lt_quantile_inv_univ_smul hm0 (by linarith) hxr).le
    simp [Measure.restrict_apply measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iio.mpr hxr), not_le.mpr hxr, hle]
  · have hrx : killTopCut a μ ≤ x := not_lt.mp hxr
    obtain ⟨hIio, hIic, _⟩ := killTopCut_bounds ha' hm0
    have hsum : μ (Iio (killTopCut a μ)) +
        ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) =
        ENNReal.ofReal (μ.real univ - a) := by
      rw [← ofReal_measureReal (μ := μ) (s := Iio (killTopCut a μ)),
        ← ENNReal.ofReal_add measureReal_nonneg (sub_nonneg.mpr hIio), add_sub_cancel]
    have hle : ENNReal.ofReal (μ.real univ - a) ≤ μ (Iic x) :=
      ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).2 hIic).trans
        (measure_mono (Iic_subset_Iic.mpr hrx))
    simp [Measure.restrict_apply measurableSet_Iic, hrx, hsum, hle]

/-- Erasure never increases the measure, for any measure `μ` and any `a : ℝ`. -/
theorem killTop_le (a : ℝ) (μ : Measure ℝ) : killTop a μ ≤ μ := by
  by_cases ha : a ≤ 0
  · rw [killTop_of_nonpos ha]
  have ha' : 0 < a := not_le.mp ha
  by_cases hfin : μ univ = ⊤
  · rw [killTop_of_measure_univ_eq_top ha' hfin]
    exact Measure.zero_le μ
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  by_cases hm : μ.real univ - a ≤ 0
  · rw [killTop_eq_zero_of_measureReal_univ_le ha' (sub_nonpos.mp hm)]
    exact Measure.zero_le μ
  have hm0 : 0 < μ.real univ - a := not_le.mp hm
  obtain ⟨_, _, hatom⟩ := killTopCut_bounds ha' hm0
  rw [killTop_of_pos ha' hm0]
  have hdirac : ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) •
      Measure.dirac (killTopCut a μ) ≤ μ.restrict {killTopCut a μ} := by
    rw [Measure.restrict_singleton]
    gcongr
  calc μ.restrict (Iio (killTopCut a μ)) +
        ENNReal.ofReal ((μ.real univ - a) - μ.real (Iio (killTopCut a μ))) •
          Measure.dirac (killTopCut a μ)
      ≤ μ.restrict (Iio (killTopCut a μ)) + μ.restrict {killTopCut a μ} :=
        add_le_add_right hdirac _
    _ = μ.restrict (Iic (killTopCut a μ)) := by
        rw [← Measure.restrict_union (disjoint_singleton_right.mpr (lt_irrefl _))
          (measurableSet_singleton _), Iio_union_right]
    _ ≤ μ := Measure.restrict_le_self

/-- Erasure preserves finiteness of a measure. -/
instance isFiniteMeasure_killTop (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (killTop a μ) :=
  isFiniteMeasure_of_le μ (killTop_le a μ)

/-- Total mass after erasing `a` from a finite measure `μ`. -/
@[simp]
theorem killTop_apply_univ (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    killTop a μ univ = μ univ - ENNReal.ofReal a := by
  have ht₁ := tendsto_measure_Iic_atTop (killTop a μ)
  have ht₂ := (tendsto_measure_Iic_atTop μ).min
    (tendsto_const_nhds (x := μ univ - ENNReal.ofReal a))
  simp_rw [← killTop_apply_Iic a μ] at ht₂
  rw [tendsto_nhds_unique ht₁ ht₂, min_eq_right tsub_le_self]

/-- Semigroup property of erasure (Duquesne–Le Gall, p. 28): erasing `a ≥ 0` and then `b ≥ 0`
equals erasing `a + b`. -/
theorem killTop_killTop {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (μ : Measure ℝ) :
    killTop b (killTop a μ) = killTop (a + b) μ := by
  by_cases hfin : μ univ = ⊤
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp
    · rw [killTop_of_measure_univ_eq_top ha' hfin, killTop_measure_zero,
        killTop_of_measure_univ_eq_top (add_pos_of_pos_of_nonneg ha' hb) hfin]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hle : μ univ - ENNReal.ofReal (a + b) ≤ μ univ - ENNReal.ofReal a :=
    tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hb)) _
  simp [tsub_tsub, ← ENNReal.ofReal_add ha hb, min_assoc, min_eq_right hle]

/-- Erasing mass does not increase `topHeight` when `μ` has a null upper tail. -/
theorem topHeight_killTop_le (a : ℝ) {μ : Measure ℝ} (hμ : ∃ r, μ (Ioi r) = 0) :
    topHeight (killTop a μ) ≤ topHeight μ :=
  topHeight_mono (killTop_le a μ) hμ

/-! ### Concatenation (`concatMeasure`) -/

/-- The concatenation `[μ, ν] = μ + ν.map (· + topHeight μ)` of two measures on `ℝ`
(Duquesne–Le Gall, p. 28): translates `ν` by `topHeight μ` and adds it to `μ`. When `μ` has a null
upper tail and `ν (Iio 0) = 0`, this stacks `ν` on top of `μ`. -/
def concatMeasure (μ ν : Measure ℝ) : Measure ℝ :=
  μ + ν.map (· + topHeight μ)

/-- Defining equation of `concatMeasure`. -/
theorem concatMeasure_def (μ ν : Measure ℝ) :
    concatMeasure μ ν = μ + ν.map (· + topHeight μ) := (rfl)

/-- Concatenating the zero measure on the left returns the right measure. -/
@[simp]
theorem concatMeasure_zero_left (ν : Measure ℝ) : concatMeasure 0 ν = ν := by
  simp [concatMeasure_def]

/-- Concatenating the zero measure on the right returns the left measure. -/
@[simp]
theorem concatMeasure_zero_right (μ : Measure ℝ) : concatMeasure μ 0 = μ := by
  simp [concatMeasure_def]

/-- Total mass is additive under concatenation. -/
@[simp]
theorem concatMeasure_apply_univ (μ ν : Measure ℝ) :
    concatMeasure μ ν univ = μ univ + ν univ := by
  simp [concatMeasure_def, Measure.map_apply (measurable_add_const _) MeasurableSet.univ]

/-- Cumulative mass of a concatenation on `(-∞, x]`. -/
@[simp]
theorem concatMeasure_apply_Iic (μ ν : Measure ℝ) (x : ℝ) :
    concatMeasure μ ν (Iic x) = μ (Iic x) + ν (Iic (x - topHeight μ)) := by
  rw [concatMeasure_def, add_apply, map_add_const_apply_Iic]

/-- Concatenation preserves finiteness of measures. -/
instance isFiniteMeasure_concatMeasure (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (concatMeasure μ ν) := by
  rw [concatMeasure_def]
  infer_instance

/-- When `μ` and `ν` both have null upper tails, `concatMeasure μ ν` vanishes above
`topHeight μ + topHeight ν`. -/
theorem concatMeasure_apply_Ioi_topHeight_add_eq_zero {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) :
    concatMeasure μ ν (Ioi (topHeight μ + topHeight ν)) = 0 := by
  rw [concatMeasure_def, add_apply, map_add_const_apply_Ioi, add_sub_cancel_left,
    measure_mono_null (Ioi_subset_Ioi (le_add_of_nonneg_right (topHeight_nonneg ν)))
      (measure_Ioi_topHeight hμ),
    measure_Ioi_topHeight hν, add_zero]

/-- Top height is additive under concatenation when both `μ` and `ν` have null upper tails. -/
theorem topHeight_concatMeasure {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) :
    topHeight (concatMeasure μ ν) = topHeight μ + topHeight ν := by
  have hle : topHeight (concatMeasure μ ν) ≤ topHeight μ + topHeight ν :=
    topHeight_le (add_nonneg (topHeight_nonneg μ) (topHeight_nonneg ν))
      (concatMeasure_apply_Ioi_topHeight_add_eq_zero hμ hν)
  have htail : ∃ r, concatMeasure μ ν (Ioi r) = 0 :=
    ⟨topHeight μ + topHeight ν, concatMeasure_apply_Ioi_topHeight_add_eq_zero hμ hν⟩
  refine le_antisymm hle ?_
  by_cases hν0 : ν (Ici 0) = 0
  · have hν_zero : topHeight ν = 0 :=
      le_antisymm (topHeight_le le_rfl (measure_mono_null Ioi_subset_Ici_self hν0))
        (topHeight_nonneg ν)
    rw [hν_zero, add_zero]
    exact topHeight_mono (concatMeasure_def μ ν ▸ Measure.le_add_right le_rfl) htail
  · have hmap : topHeight (ν.map (· + topHeight μ)) = topHeight μ + topHeight ν := by
      rw [topHeight_map_add_const hν hν0 (topHeight_nonneg μ), add_comm]
    rw [← hmap]
    exact topHeight_mono (concatMeasure_def μ ν ▸ Measure.le_add_left le_rfl) htail

/-- Concatenation is associative when `μ` and `ν` have null upper tails (for arbitrary `ρ`). -/
theorem concatMeasure_assoc {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) (ρ : Measure ℝ) :
    concatMeasure (concatMeasure μ ν) ρ = concatMeasure μ (concatMeasure ν ρ) := by
  rw [concatMeasure_def (concatMeasure μ ν), topHeight_concatMeasure hμ hν]
  simp only [concatMeasure_def, Measure.map_add _ _ (measurable_add_const _),
    Measure.map_map (measurable_add_const _) (measurable_add_const _), add_assoc]
  congr 2
  exact congrArg (fun f ↦ ρ.map f) (funext fun x ↦ by simp only [Function.comp_apply]; ring)

private lemma concatMeasure_apply_Iic_of_lt {μ ν : Measure ℝ} (hν0 : ν (Iio 0) = 0)
    {x : ℝ} (hlt : x < topHeight μ) :
    concatMeasure μ ν (Iic x) = μ (Iic x) := by
  rw [concatMeasure_apply_Iic,
    measure_mono_null (Iic_subset_Iio.mpr (sub_neg.mpr hlt)) hν0, add_zero]

private lemma concatMeasure_apply_Iic_of_ge {μ ν : Measure ℝ} (hμ : ∃ r, μ (Ioi r) = 0)
    {x : ℝ} (hge : topHeight μ ≤ x) :
    concatMeasure μ ν (Iic x) = μ univ + ν (Iic (x - topHeight μ)) := by
  have hcompl : μ (Iic x)ᶜ = 0 := by
    rw [compl_Iic]
    exact measure_mono_null (Ioi_subset_Ioi hge) (measure_Ioi_topHeight hμ)
  rw [concatMeasure_apply_Iic, measure_of_measure_compl_eq_zero hcompl]

/-- For finite measures `μ` (with a null upper tail) and `ν` (carried by `[0, ∞)`), erasing at
most `ν univ` from `concatMeasure μ ν` erases solely from the upper measure `ν`. -/
theorem killTop_concatMeasure_of_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ r, μ (Ioi r) = 0) (hν0 : ν (Iio 0) = 0)
    {a : ℝ} (ha : ENNReal.ofReal a ≤ ν univ) :
    killTop a (concatMeasure μ ν) = concatMeasure μ (killTop a ν) := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hsub : μ univ + ν univ - ENNReal.ofReal a = μ univ + (ν univ - ENNReal.ofReal a) :=
    (ENNReal.addLECancellable_iff_ne_top.mpr ENNReal.ofReal_ne_top).add_tsub_assoc_of_le ha (μ univ)
  rcases lt_or_ge x (topHeight μ) with hlt | hge
  · have hνx : ν (Iic (x - topHeight μ)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr (sub_neg.mpr hlt)) hν0
    rw [killTop_apply_Iic, concatMeasure_apply_univ, concatMeasure_apply_Iic_of_lt hν0 hlt,
      concatMeasure_apply_Iic, killTop_apply_Iic, hνx, min_eq_left zero_le, add_zero, hsub,
      min_eq_left ((measure_mono (subset_univ _)).trans le_self_add)]
  · rw [killTop_apply_Iic, concatMeasure_apply_univ, concatMeasure_apply_Iic_of_ge hμ hge,
      concatMeasure_apply_Iic_of_ge hμ hge, killTop_apply_Iic, hsub, min_add_add_left]

/-- For finite measures `μ` (with a null upper tail) and `ν` (carried by `[0, ∞)`), erasing at
least `ν univ` from `concatMeasure μ ν` removes `ν` completely and yields
`killTop (a - ν.real univ) μ`. -/
theorem killTop_concatMeasure_of_ge {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ r, μ (Ioi r) = 0) (hν0 : ν (Iio 0) = 0)
    {a : ℝ} (ha : ν univ ≤ ENNReal.ofReal a) :
    killTop a (concatMeasure μ ν) = killTop (a - ν.real univ) μ := by
  by_cases hν : ν = 0
  · simp [hν]
  have hb_pos : 0 < ν.real univ :=
    ENNReal.toReal_pos (measure_univ_ne_zero.mpr hν) (measure_ne_top ν univ)
  have hba : ν.real univ ≤ a := by
    by_contra hlt
    push Not at hlt
    have h1 : ENNReal.ofReal a < ν univ := by
      rw [← ofReal_measureReal (μ := ν) (s := univ)]
      exact ENNReal.ofReal_lt_ofReal_iff hb_pos |>.2 hlt
    exact h1.not_ge ha
  calc killTop a (concatMeasure μ ν)
      = killTop (ν.real univ + (a - ν.real univ)) (concatMeasure μ ν) := by rw [add_sub_cancel]
    _ = killTop (a - ν.real univ) (killTop (ν.real univ) (concatMeasure μ ν)) :=
          (killTop_killTop hb_pos.le (sub_nonneg.mpr hba) _).symm
    _ = killTop (a - ν.real univ) μ := by
          rw [killTop_concatMeasure_of_le hμ hν0 (by rw [ofReal_measureReal]),
            killTop_eq_zero_of_measureReal_univ_le hb_pos le_rfl, concatMeasure_zero_right]

end MeasureTheory.Measure
