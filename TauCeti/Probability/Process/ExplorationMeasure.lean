/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.CDF

/-!
# Exploration measure operations: top height, erasure, and concatenation

Duquesne and Le Gall's exploration process of a spectrally positive Lévy process takes values in
finite measures on `[0, ∞)` and satisfies a strong Markov identity expressed through three
measure operations (Duquesne–Le Gall, *Random Trees, Lévy Processes and Spatial Branching
Processes*, §1.2, pp. 26–28):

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
* `MeasureTheory.Measure.killTop_apply_Iic`: the defining cumulative-mass identity of `killTop`.
* `MeasureTheory.Measure.killTop_le` and `MeasureTheory.Measure.killTop_apply_univ`: erasure is
  dominated by the original measure and leaves total mass `μ univ - ENNReal.ofReal a`.
* `MeasureTheory.Measure.killTop_killTop`: the semigroup property
  `killTop b (killTop a μ) = killTop (a + b) μ` for `0 ≤ a` and `0 ≤ b`.
* `MeasureTheory.Measure.measure_Ioi_concatMeasure_topHeight`,
  `MeasureTheory.Measure.topHeight_concatMeasure`, and `MeasureTheory.Measure.concatMeasure_assoc`:
  when `μ` and `ν` have null upper tails, `concatMeasure μ ν` vanishes above
  `topHeight μ + topHeight ν`, `topHeight` is additive, and `concatMeasure` is associative for
  arbitrary `ρ`.
* `MeasureTheory.Measure.killTop_concatMeasure_of_le` and
  `MeasureTheory.Measure.killTop_concatMeasure_of_ge`: erasure on a concatenation of finite
  measures supported on `[0, topHeight μ]` and `[0, ∞)`.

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

private lemma essSup_ofReal_le_ofReal_iff (μ : Measure ℝ) {h : ℝ} (hh : 0 ≤ h) :
    essSup ENNReal.ofReal μ ≤ ENNReal.ofReal h ↔ μ (Ioi h) = 0 := by
  have h1 : essSup ENNReal.ofReal μ ≤ ENNReal.ofReal h ↔
      ∀ᵐ x ∂μ, ENNReal.ofReal x ≤ ENNReal.ofReal h :=
    ⟨fun hle ↦ (ae_le_essSup (μ := μ) (f := ENNReal.ofReal)).mono fun _ hx ↦ hx.trans hle,
      essSup_le_of_ae_le _⟩
  rw [h1, ae_iff]
  have hset : {x : ℝ | ¬ ENNReal.ofReal x ≤ ENNReal.ofReal h} = Ioi h := by
    ext x
    simp only [mem_ofPred_eq, not_le, mem_Ioi, ENNReal.ofReal_le_ofReal_iff hh]
  rw [hset]

private lemma essSup_ofReal_ne_top {μ : Measure ℝ} (hμ : ∃ h, μ (Ioi h) = 0) :
    essSup ENNReal.ofReal μ ≠ ⊤ := by
  obtain ⟨h, hh⟩ := hμ
  have hle : essSup ENNReal.ofReal μ ≤ ENNReal.ofReal (max h 0) :=
    (essSup_ofReal_le_ofReal_iff μ (le_max_right h 0)).2
      (measure_mono_null (Ioi_subset_Ioi (le_max_left h 0)) hh)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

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

/-- Scaling a measure by a nonzero constant preserves its `topHeight`. -/
theorem topHeight_smul {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure ℝ) :
    topHeight (c • μ) = topHeight μ := by
  have hae : ae (c • μ) = ae μ := by
    ext s
    simp [mem_ae_iff, hc]
  rw [topHeight_def, topHeight_def, essSup, essSup, hae]

/-- The top height of a Dirac mass at `x` is `max x 0`. -/
@[simp]
theorem topHeight_dirac (x : ℝ) : topHeight (Measure.dirac x) = max x 0 := by
  rw [topHeight_def, essSup_dirac, ENNReal.toReal_ofReal']

/-- `topHeight` is monotone on measures with a null upper tail. -/
theorem topHeight_mono {μ ν : Measure ℝ} (h : μ ≤ ν) (hν : ∃ r, ν (Ioi r) = 0) :
    topHeight μ ≤ topHeight ν :=
  topHeight_le (topHeight_nonneg ν)
    (le_antisymm ((h (Ioi (topHeight ν))).trans_eq (measure_Ioi_topHeight hν)) zero_le)

/-- The top height of a sum of measures with null upper tails is the maximum of their top
heights. -/
theorem topHeight_add {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) :
    topHeight (μ + ν) = max (topHeight μ) (topHeight ν) := by
  have hμν : (μ + ν) (Ioi (max (topHeight μ) (topHeight ν))) = 0 := by
    rw [add_apply,
      measure_mono_null (Ioi_subset_Ioi (le_max_left _ _)) (measure_Ioi_topHeight hμ),
      measure_mono_null (Ioi_subset_Ioi (le_max_right _ _)) (measure_Ioi_topHeight hν), add_zero]
  refine le_antisymm (topHeight_le (le_max_of_le_left (topHeight_nonneg μ)) hμν) ?_
  have hex : ∃ r, (μ + ν) (Ioi r) = 0 := ⟨_, hμν⟩
  exact max_le (topHeight_mono (Measure.le_add_right le_rfl) hex)
    (topHeight_mono (Measure.le_add_left le_rfl) hex)

private lemma map_add_const_apply_Ioi (μ : Measure ℝ) (c h : ℝ) :
    μ.map (· + c) (Ioi h) = μ (Ioi (h - c)) := by
  rw [Measure.map_apply (measurable_add_const c) measurableSet_Ioi, Set.preimage_add_const_Ioi]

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

/-- The erasure operator `k_a μ` of Duquesne–Le Gall (p. 28). For a finite measure `μ` and
`a : ℝ`, it removes mass `min (μ univ) (ENNReal.ofReal a)` from the top of `μ`, leaving total mass
`μ univ - ENNReal.ofReal a` (in particular, `0` when `μ univ ≤ ENNReal.ofReal a`). For `a ≤ 0` it
returns `μ`; for an infinite measure `μ` (`μ.real univ = 0`), every `a > 0` returns `0`. -/
def killTop (a : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  let m := μ.real univ - a
  let ν := (μ univ)⁻¹ • μ
  let r := ν.quantile (m / μ.real univ)
  if a ≤ 0 then μ else if m ≤ 0 then 0 else
    μ.restrict (Iio r) + ENNReal.ofReal (m - μ.real (Iio r)) • Measure.dirac r

/-- Defining equation of `killTop`. -/
theorem killTop_def (a : ℝ) (μ : Measure ℝ) :
    killTop a μ =
      let m := μ.real univ - a
      let ν := (μ univ)⁻¹ • μ
      let r := ν.quantile (m / μ.real univ)
      if a ≤ 0 then μ else if m ≤ 0 then 0 else
        μ.restrict (Iio r) + ENNReal.ofReal (m - μ.real (Iio r)) • Measure.dirac r := (rfl)

/-- Erasing a nonpositive mass leaves the measure unchanged. -/
theorem killTop_of_nonpos {a : ℝ} (ha : a ≤ 0) (μ : Measure ℝ) : killTop a μ = μ := by
  rw [killTop_def, ite_eq_left ha]

/-- Erasing zero mass leaves the measure unchanged. -/
@[simp]
theorem killTop_zero (μ : Measure ℝ) : killTop 0 μ = μ :=
  killTop_of_nonpos le_rfl μ

/-- Erasing any mass from the zero measure yields the zero measure. -/
@[simp]
theorem killTop_measure_zero (a : ℝ) : killTop a 0 = 0 := by
  by_cases ha : a ≤ 0
  · exact killTop_of_nonpos ha 0
  · rw [killTop_def, ite_eq_right ha, ite_eq_left (by simp; linarith)]

/-- Erasing a positive mass at least `μ.real univ` annihilates `μ`. -/
theorem killTop_eq_zero_of_measureReal_univ_le {a : ℝ} {μ : Measure ℝ}
    (ha : 0 < a) (h : μ.real univ ≤ a) :
    killTop a μ = 0 := by
  rw [killTop_def, ite_eq_right ha.not_ge, ite_eq_left (sub_nonpos.mpr h)]

private lemma isProbabilityMeasure_normalize {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h0 : μ univ ≠ 0) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)]⟩

private lemma normalize_real_apply {μ : Measure ℝ} [IsFiniteMeasure μ] (s : Set ℝ) :
    ((μ univ)⁻¹ • μ).real s = μ.real s / μ.real univ := by
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, measureReal_def, measureReal_def]

private lemma killTop_cut_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < μ.real univ) :
    let ν := (μ univ)⁻¹ • μ
    let r := ν.quantile (m / μ.real univ)
    μ.real (Iio r) ≤ m ∧ m ≤ μ.real (Iic r) ∧ ∀ x < r, μ.real (Iic x) < m := by
  have htot_pos : 0 < μ.real univ := hm0.trans hm1
  have hμ0 : μ univ ≠ 0 := fun h ↦ by simp [measureReal_def, h] at htot_pos
  have : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := isProbabilityMeasure_normalize hμ0
  set ν := (μ univ)⁻¹ • μ
  set t := m / μ.real univ
  have ht0 : 0 < t := div_pos hm0 htot_pos
  have ht1 : t < 1 := (div_lt_one htot_pos).2 hm1
  have hIio : μ.real (Iio (ν.quantile t)) ≤ m := by
    have h := ν.measureReal_Iio_quantile_le ht0
    rw [normalize_real_apply, div_le_div_iff_of_pos_right htot_pos] at h
    exact h
  have hIic : m ≤ μ.real (Iic (ν.quantile t)) := by
    have h := ν.le_cdf_quantile ht1
    rw [cdf_eq_real, normalize_real_apply, div_le_div_iff_of_pos_right htot_pos] at h
    exact h
  have hlt : ∀ x < ν.quantile t, μ.real (Iic x) < m := fun x hx ↦ by
    have h := (ν.lt_quantile_iff ht0 ht1).1 hx
    rw [cdf_eq_real, normalize_real_apply, div_lt_div_iff_of_pos_right htot_pos] at h
    exact h
  exact ⟨hIio, hIic, hlt⟩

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
  set m := μ.real univ - a
  by_cases hm : m ≤ 0
  · rw [killTop_eq_zero_of_measureReal_univ_le ha' (sub_nonpos.mp hm), FunLike.coe_zero,
      Pi.zero_apply]
    have hle : μ univ ≤ ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      exact ENNReal.ofReal_le_ofReal (sub_nonpos.mp hm)
    rw [tsub_eq_zero_of_le hle, min_eq_right zero_le]
  have hm0 : 0 < m := not_le.mp hm
  have hm1 : m < μ.real univ := by linarith
  obtain ⟨hIio, hIic, hlt_m⟩ := killTop_cut_bounds hm0 hm1
  set r := ((μ univ)⁻¹ • μ).quantile (m / μ.real univ)
  have hm_eq : μ univ - ENNReal.ofReal a = ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ENNReal.ofReal_sub _ ha'.le]
    rfl
  rw [killTop_def, ite_eq_right ha, ite_eq_right hm, hm_eq]
  simp only [add_apply, Measure.restrict_apply measurableSet_Iic, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic]
  by_cases hxr : x < r
  · have hinter : Iic x ∩ Iio r = Iic x := inter_eq_left.mpr (Iic_subset_Iio.mpr hxr)
    rw [hinter, indicator_of_notMem (not_le.mpr hxr), mul_zero, add_zero, min_eq_left]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x))]
    exact ENNReal.ofReal_le_ofReal (hlt_m x hxr).le
  · have hrx : r ≤ x := not_lt.mp hxr
    have hinter : Iic x ∩ Iio r = Iio r :=
      inter_eq_right.mpr (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hrx))
    have hsum : μ (Iio r) + ENNReal.ofReal (m - μ.real (Iio r)) = ENNReal.ofReal m := by
      nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top μ (Iio r))]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hIio),
        measureReal_def, add_sub_cancel]
    rw [hinter, indicator_of_mem hrx, Pi.one_apply, mul_one, hsum, min_eq_right]
    calc ENNReal.ofReal m ≤ μ (Iic r) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic r))]
          exact ENNReal.ofReal_le_ofReal hIic
      _ ≤ μ (Iic x) := measure_mono (Iic_subset_Iic.mpr hrx)

/-- Erasure never increases the measure, for any measure `μ` and any `a : ℝ`. -/
theorem killTop_le (a : ℝ) (μ : Measure ℝ) : killTop a μ ≤ μ := by
  by_cases ha : a ≤ 0
  · rw [killTop_of_nonpos ha]
  have ha' : 0 < a := not_le.mp ha
  by_cases hfin : μ univ = ⊤
  · rw [killTop_eq_zero_of_measureReal_univ_le ha' (by simp [measureReal_def, hfin, ha'.le])]
    exact Measure.zero_le μ
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  set m := μ.real univ - a
  by_cases hm : m ≤ 0
  · rw [killTop_eq_zero_of_measureReal_univ_le ha' (sub_nonpos.mp hm)]
    exact Measure.zero_le μ
  obtain ⟨_, hIic, _⟩ := killTop_cut_bounds (not_le.mp hm) (by linarith)
  set r := ((μ univ)⁻¹ • μ).quantile (m / μ.real univ)
  have hatom : ENNReal.ofReal (m - μ.real (Iio r)) ≤ μ {r} := by
    have hsplit : μ (Iic r) = μ (Iio r) + μ {r} := by
      have hdisj : Disjoint (Iio r) {r} := disjoint_singleton_right.mpr (lt_irrefl r)
      rw [← measure_union hdisj (measurableSet_singleton r), Iio_union_right]
    have hsplit_real : μ.real (Iic r) = μ.real (Iio r) + μ.real {r} := by
      simp only [measureReal_def, hsplit,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {r}), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [killTop_def, ite_eq_right ha, ite_eq_right hm]
  have hdirac : ENNReal.ofReal (m - μ.real (Iio r)) • Measure.dirac r ≤ μ.restrict {r} := by
    rw [Measure.restrict_singleton]
    exact Measure.le_iff.mpr fun s _ ↦ by
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_left hatom _
  calc μ.restrict (Iio r) + ENNReal.ofReal (m - μ.real (Iio r)) • Measure.dirac r
      ≤ μ.restrict (Iio r) + μ.restrict {r} := add_le_add_right hdirac _
    _ = μ.restrict (Iic r) := by
        rw [← Measure.restrict_union (disjoint_singleton_right.mpr (lt_irrefl r))
          (measurableSet_singleton r), Iio_union_right]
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
    · rw [killTop_eq_zero_of_measureReal_univ_le ha' (by simp [measureReal_def, hfin, ha'.le]),
        killTop_measure_zero,
        killTop_eq_zero_of_measureReal_univ_le (add_pos_of_pos_of_nonneg ha' hb)
          (by simp [measureReal_def, hfin]; linarith)]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [killTop_apply_Iic, killTop_apply_Iic, killTop_apply_univ, killTop_apply_Iic, tsub_tsub,
    ← ENNReal.ofReal_add ha hb, min_assoc,
    min_eq_right (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hb)) _)]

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

/-- Concatenation preserves finiteness of measures. -/
instance isFiniteMeasure_concatMeasure (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (concatMeasure μ ν) := by
  rw [concatMeasure_def]
  infer_instance

/-- When `μ` and `ν` both have null upper tails, `concatMeasure μ ν` vanishes above
`topHeight μ + topHeight ν`. -/
theorem measure_Ioi_concatMeasure_topHeight {μ ν : Measure ℝ}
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
  have hν_map : ∃ s, ν.map (· + topHeight μ) (Ioi s) = 0 :=
    ⟨topHeight ν + topHeight μ, by
      rw [map_add_const_apply_Ioi, add_sub_cancel_right]
      exact measure_Ioi_topHeight hν⟩
  rw [concatMeasure_def, topHeight_add hμ hν_map]
  by_cases hν0 : ν (Ici 0) = 0
  · have hν_zero : topHeight ν = 0 :=
      le_antisymm (topHeight_le le_rfl (measure_mono_null Ioi_subset_Ici_self hν0))
        (topHeight_nonneg ν)
    have hle : topHeight (ν.map (· + topHeight μ)) ≤ topHeight μ := by
      refine topHeight_le (topHeight_nonneg μ) ?_
      rw [map_add_const_apply_Ioi, sub_self]
      exact measure_mono_null Ioi_subset_Ici_self hν0
    rw [hν_zero, add_zero, max_eq_left hle]
  · rw [topHeight_map_add_const hν hν0 (topHeight_nonneg μ), add_comm (topHeight ν),
      max_eq_right (le_add_of_nonneg_right (topHeight_nonneg ν))]

/-- Concatenation is associative when `μ` and `ν` have null upper tails (for arbitrary `ρ`). -/
theorem concatMeasure_assoc {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) (ρ : Measure ℝ) :
    concatMeasure (concatMeasure μ ν) ρ = concatMeasure μ (concatMeasure ν ρ) := by
  have hm₁ : Measurable (fun x : ℝ ↦ x + topHeight μ) := measurable_add_const _
  have hm₂ : Measurable (fun x : ℝ ↦ x + topHeight ν) := measurable_add_const _
  rw [concatMeasure_def (concatMeasure μ ν) ρ, topHeight_concatMeasure hμ hν,
    concatMeasure_def μ ν, concatMeasure_def μ (concatMeasure ν ρ), concatMeasure_def ν ρ,
    Measure.map_add _ _ hm₁, Measure.map_map hm₁ hm₂, add_assoc]
  have hcomp : (fun x : ℝ ↦ x + (topHeight μ + topHeight ν)) =
      (fun x : ℝ ↦ x + topHeight μ) ∘ (fun x : ℝ ↦ x + topHeight ν) := by
    ext x
    simp only [Function.comp_apply]
    linarith
  rw [hcomp]

private lemma concatMeasure_apply_Iic (μ ν : Measure ℝ) (x : ℝ) :
    concatMeasure μ ν (Iic x) = μ (Iic x) + ν (Iic (x - topHeight μ)) := by
  rw [concatMeasure_def, add_apply, Measure.map_apply (measurable_add_const _) measurableSet_Iic,
    Set.preimage_add_const_Iic]

/-- Erasing at most `ν univ` from `concatMeasure μ ν` erases solely from the upper measure `ν`
(when `μ` has a null upper tail and `ν` is carried by `[0, ∞)`). -/
theorem killTop_concatMeasure_of_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ r, μ (Ioi r) = 0) (hν0 : ν (Iio 0) = 0)
    {a : ℝ} (ha : ENNReal.ofReal a ≤ ν univ) :
    killTop a (concatMeasure μ ν) = concatMeasure μ (killTop a ν) := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hsub : μ univ + ν univ - ENNReal.ofReal a = μ univ + (ν univ - ENNReal.ofReal a) := by
    calc μ univ + ν univ - ENNReal.ofReal a
        = μ univ + (ν univ - ENNReal.ofReal a) + ENNReal.ofReal a - ENNReal.ofReal a := by
          rw [add_assoc, tsub_add_cancel_of_le ha]
      _ = μ univ + (ν univ - ENNReal.ofReal a) :=
          ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top
  rw [killTop_apply_Iic, concatMeasure_apply_univ, concatMeasure_apply_Iic,
    concatMeasure_apply_Iic, killTop_apply_Iic, hsub]
  rcases lt_or_ge x (topHeight μ) with hlt | hge
  · have hνx : ν (Iic (x - topHeight μ)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr (sub_neg.mpr hlt)) hν0
    rw [hνx, add_zero, min_eq_left zero_le, add_zero,
      min_eq_left ((measure_mono (subset_univ _)).trans le_self_add)]
  · have hμx : μ (Iic x) = μ univ := by
      have hcompl : μ (Iic x)ᶜ = 0 := by
        rw [compl_Iic]
        exact measure_mono_null (Ioi_subset_Ioi hge) (measure_Ioi_topHeight hμ)
      rw [← measure_add_measure_compl measurableSet_Iic, hcompl, add_zero]
    rw [hμx, min_add_add_left]

/-- Erasing at least `ν univ` from `concatMeasure μ ν` removes `ν` completely and erases the
excess `a - ν.real univ` from `μ` (when `μ` has a null upper tail and `ν` is carried by `[0, ∞)`).
-/
theorem killTop_concatMeasure_of_ge {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ r, μ (Ioi r) = 0) (hν0 : ν (Iio 0) = 0)
    {a : ℝ} (ha : ν univ ≤ ENNReal.ofReal a) :
    killTop a (concatMeasure μ ν) = killTop (a - ν.real univ) μ := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [killTop_apply_Iic, concatMeasure_apply_univ, concatMeasure_apply_Iic, killTop_apply_Iic]
  have hsub : μ univ + ν univ - ENNReal.ofReal a = μ univ - ENNReal.ofReal (a - ν.real univ) := by
    rcases le_or_gt 0 a with _ | ha0
    · have heq : ENNReal.ofReal a = ν univ + ENNReal.ofReal (a - ν.real univ) := by
        rw [measureReal_def, ENNReal.ofReal_sub a ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top ν univ), add_tsub_cancel_of_le ha]
      rw [heq, ← tsub_tsub, ENNReal.add_sub_cancel_right (measure_ne_top ν univ)]
    · have hνzero : ν univ = 0 :=
        le_antisymm (ha.trans_eq (ENNReal.ofReal_eq_zero.mpr ha0.le)) zero_le
      simp [measureReal_def, hνzero, ENNReal.ofReal_eq_zero.mpr ha0.le]
  rw [hsub]
  rcases lt_or_ge x (topHeight μ) with hlt | hge
  · have hνx : ν (Iic (x - topHeight μ)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr (sub_neg.mpr hlt)) hν0
    rw [hνx, add_zero]
  · have hμx : μ (Iic x) = μ univ := by
      have hcompl : μ (Iic x)ᶜ = 0 := by
        rw [compl_Iic]
        exact measure_mono_null (Ioi_subset_Ioi hge) (measure_Ioi_topHeight hμ)
      rw [← measure_add_measure_compl measurableSet_Iic, hcompl, add_zero]
    rw [hμx, min_eq_right (tsub_le_self.trans le_self_add), min_eq_right tsub_le_self]

end MeasureTheory.Measure
