/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Exploration measure operations: top height, erasure, and concatenation

Duquesne and Le Gall's exploration process of a spectrally positive Lévy process takes values in
finite measures on `[0, ∞)` and satisfies a strong Markov identity expressed through three
measure operations (Duquesne–Le Gall, *Random Trees, Lévy Processes and Spatial Branching
Processes*, §1.2, pp. 26–28):

* `MeasureTheory.Measure.topHeight`: the supremum of the support of a measure on `[0, ∞)`, defined
  as `sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0}`, with `topHeight 0 = 0` and junk value `0` if no
  upper tail is null;
* `MeasureTheory.Measure.killTop`: the erasure operator `k_a μ` removing total mass `a` from the
  top of a finite measure `μ` (returning `0` on infinite measures for `a > 0`), characterized for
  every finite measure `μ` and every `a : ℝ` by
  `killTop a μ (Iic x) = min (μ (Iic x)) (μ univ - ENNReal.ofReal a)`;
* `MeasureTheory.Measure.concatMeasure`: concatenation `[μ, ν] = μ + ν.map (· + topHeight μ)`
  shifting `ν` on top of `μ`.

## Main results

* `MeasureTheory.Measure.measure_Ioi_topHeight` and `MeasureTheory.Measure.topHeight_le_iff`: when
  `μ` has a null upper tail, `topHeight μ` is the least nonnegative height above which `μ` vanishes.
* `MeasureTheory.Measure.topHeight_add` and `MeasureTheory.Measure.topHeight_map_add_const`:
  behavior of `topHeight` under addition and nonnegative translation.
* `MeasureTheory.Measure.nonempty_and_bddBelow_le_toReal_Iic`,
  `MeasureTheory.Measure.toReal_Iio_sInf_le`, and `MeasureTheory.Measure.le_toReal_Iic_sInf`:
  quantile cut-point bounds for finite measures on `ℝ`.
* `MeasureTheory.Measure.killTop_Iic`: the defining cumulative-mass identity of `killTop`.
* `MeasureTheory.Measure.killTop_le` and `MeasureTheory.Measure.killTop_univ`: erasure is dominated
  by the original measure and reduces total mass by `ENNReal.ofReal a`.
* `MeasureTheory.Measure.killTop_killTop`: the semigroup property
  `killTop b (killTop a μ) = killTop (a + b) μ` for `0 ≤ a` and `0 ≤ b`.
* `MeasureTheory.Measure.topHeight_concatMeasure` and `MeasureTheory.Measure.concatMeasure_assoc`:
  additivity of `topHeight` under concatenation and associativity of `concatMeasure`.

## References

* T. Duquesne and J.-F. Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*,
  Astérisque 281 (2002), §1.2, pp. 26–29.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-! ### Top height -/

/-- The top height `H(μ) = inf {h ≥ 0 | μ (h, ∞) = 0}` of a measure on `[0, ∞)`.
Returns `0` for the zero measure (and as a junk value if `μ (h, ∞) ≠ 0` for all `h ≥ 0`). -/
def topHeight (μ : Measure ℝ) : ℝ :=
  sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0}

/-- Defining equation of `topHeight`. -/
theorem topHeight_def (μ : Measure ℝ) :
    topHeight μ = sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0} := (rfl)

/-- The top height is always nonnegative. -/
theorem topHeight_nonneg (μ : Measure ℝ) : 0 ≤ topHeight μ :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- The top height of the zero measure is `0`. -/
@[simp]
theorem topHeight_zero : topHeight 0 = 0 := by
  have hset : {h : ℝ | 0 ≤ h ∧ (0 : Measure ℝ) (Ioi h) = 0} = Ici 0 := by
    ext h; simp
  rw [topHeight_def, hset, csInf_Ici]

/-- Any nonnegative upper bound on the support bounds `topHeight μ` from above. -/
theorem topHeight_le {μ : Measure ℝ} {h : ℝ} (hh : 0 ≤ h) (hμ : μ (Ioi h) = 0) :
    topHeight μ ≤ h :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hh, hμ⟩

/-- If `μ` vanishes above some height, then it vanishes above `topHeight μ`. -/
theorem measure_Ioi_topHeight {μ : Measure ℝ} (hμ : ∃ h, μ (Ioi h) = 0) :
    μ (Ioi (topHeight μ)) = 0 := by
  obtain ⟨h₀, hh₀⟩ := hμ
  have hne : {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0}.Nonempty :=
    ⟨max h₀ 0, le_max_right _ _, measure_mono_null (Ioi_subset_Ioi (le_max_left _ _)) hh₀⟩
  have hunion : Ioi (topHeight μ) = ⋃ n : ℕ, Ioi (topHeight μ + 1 / (n + 1 : ℝ)) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  obtain ⟨h, hh, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (topHeight μ) hpos)
  exact measure_mono_null (Ioi_subset_Ioi hlt.le) hh.2

/-- Characterization of `topHeight μ ≤ x` for `0 ≤ x` when `μ` vanishes above some height. -/
theorem topHeight_le_iff {μ : Measure ℝ} (hμ : ∃ h, μ (Ioi h) = 0) {x : ℝ} (hx : 0 ≤ x) :
    topHeight μ ≤ x ↔ μ (Ioi x) = 0 :=
  ⟨fun h ↦ measure_mono_null (Ioi_subset_Ioi h) (measure_Ioi_topHeight hμ), topHeight_le hx⟩

/-- Scaling a measure by a nonzero constant preserves its `topHeight`. -/
theorem topHeight_smul {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure ℝ) :
    topHeight (c • μ) = topHeight μ := by
  simp only [topHeight_def, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

/-- The top height of a Dirac mass at `x` is `max x 0`. -/
@[simp]
theorem topHeight_dirac (x : ℝ) : topHeight (Measure.dirac x) = max x 0 := by
  have hset : {h : ℝ | 0 ≤ h ∧ Measure.dirac x (Ioi h) = 0} = Ici (max x 0) := by
    ext h
    simp [Measure.dirac_apply' _ measurableSet_Ioi, max_le_iff, and_comm]
  rw [topHeight_def, hset, csInf_Ici]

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

/-- Translating a measure with positive mass on `[0, ∞)` and a null upper tail by `c ≥ 0` shifts
its top height by `c`. -/
theorem topHeight_map_add_const {μ : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hμ0 : μ (Ici 0) ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) :
    topHeight (μ.map (· + c)) = topHeight μ + c := by
  have hpre : ∀ h : ℝ, (· + c) ⁻¹' Ioi h = Ioi (h - c) := fun h ↦ by
    ext x; simp
  have hmap : ∀ h : ℝ, μ.map (· + c) (Ioi h) = μ (Ioi (h - c)) := fun h ↦ by
    rw [Measure.map_apply (measurable_add_const c) measurableSet_Ioi, hpre]
  have hupper : μ.map (· + c) (Ioi (topHeight μ + c)) = 0 := by
    rw [hmap, add_sub_cancel_right]
    exact measure_Ioi_topHeight hμ
  refine le_antisymm (topHeight_le (add_nonneg (topHeight_nonneg μ) hc) hupper) ?_
  refine le_csInf ⟨topHeight μ + c, add_nonneg (topHeight_nonneg μ) hc, hupper⟩ ?_
  rintro h ⟨_, hh⟩
  rw [hmap] at hh
  have hch : c ≤ h := by
    by_contra hlt
    push Not at hlt
    exact hμ0 (measure_mono_null (fun x hx ↦ lt_of_lt_of_le (sub_neg.mpr hlt) hx) hh)
  linarith [topHeight_le (sub_nonneg.mpr hch) hh]

/-! ### Erasure (`killTop`) -/

/-- The erasure operator `k_a μ` of Duquesne–Le Gall (p. 28). For a finite measure `μ` and `a > 0`,
it removes mass `a` from the top of `μ` (returning `0` if `μ univ ≤ ENNReal.ofReal a`). The branch
`a ≤ 0` returns `μ` so that arbitrary measures are preserved at `a = 0`, while for an infinite
measure `μ` (`(μ univ).toReal = 0`) every `a > 0` returns `0`. -/
def killTop (a : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  let m := (μ univ).toReal - a
  let r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
  if a ≤ 0 then μ else if m ≤ 0 then 0 else
    μ.restrict (Iio r) + ENNReal.ofReal (m - (μ (Iio r)).toReal) • Measure.dirac r

/-- Defining equation of `killTop`. -/
theorem killTop_def (a : ℝ) (μ : Measure ℝ) :
    killTop a μ =
      let m := (μ univ).toReal - a
      let r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
      if a ≤ 0 then μ else if m ≤ 0 then 0 else
        μ.restrict (Iio r) + ENNReal.ofReal (m - (μ (Iio r)).toReal) • Measure.dirac r := (rfl)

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

/-- Erasing a positive mass at least `(μ univ).toReal` annihilates `μ`. -/
theorem killTop_of_mass_le {a : ℝ} {μ : Measure ℝ} (ha : 0 < a) (h : (μ univ).toReal ≤ a) :
    killTop a μ = 0 := by
  rw [killTop_def, ite_eq_right ha.not_ge, ite_eq_left (sub_nonpos.mpr h)]

/-- For a measure `μ` on `ℝ` and a threshold `0 < m < (μ univ).toReal`, the upper level set
`{r | m ≤ (μ (Iic r)).toReal}` is nonempty and bounded below. -/
theorem nonempty_and_bddBelow_le_toReal_Iic {μ : Measure ℝ} {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < (μ univ).toReal) :
    {r : ℝ | m ≤ (μ (Iic r)).toReal}.Nonempty ∧
      BddBelow {r : ℝ | m ≤ (μ (Iic r)).toReal} := by
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr fun h ↦ by simp [h] at hm1; linarith⟩
  have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge x
  have htend_top : Tendsto (fun n : ℕ ↦ μ (Iic (n : ℝ))) atTop (𝓝 (μ univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop (fun _ _ h ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr h))
  have hne : {r : ℝ | m ≤ (μ (Iic r)).toReal}.Nonempty := by
    have hlt : ENNReal.ofReal m < μ univ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      exact (ENNReal.ofReal_lt_ofReal_iff (hm0.trans hm1)).mpr hm1
    obtain ⟨n, hn⟩ := (htend_top.eventually (eventually_gt_nhds hlt)).exists
    refine ⟨(n : ℝ), ?_⟩
    simp only [mem_ofPred_eq]
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact hn.le
  have hinter : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  have htend_bot : Tendsto (fun n : ℕ ↦ μ (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ), ← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun _ _ h ↦ Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr h)))
      ⟨0, measure_ne_top μ _⟩
  have hbdd : BddBelow {r : ℝ | m ≤ (μ (Iic r)).toReal} := by
    obtain ⟨n, hn⟩ :=
      (htend_bot.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hm0))).exists
    refine ⟨-(n : ℝ), fun x hx ↦ ?_⟩
    by_contra hlt
    have hle : μ (Iic x) ≤ μ (Iic (-(n : ℝ))) :=
      measure_mono (Iic_subset_Iic.mpr (not_le.mp hlt).le)
    have hmx : ENNReal.ofReal m ≤ μ (Iic x) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x))]
      exact ENNReal.ofReal_le_ofReal hx
    exact (hmx.trans hle).not_gt hn
  exact ⟨hne, hbdd⟩

/-- At the quantile cut point `r = sInf {r | m ≤ (μ (Iic r)).toReal}` for `0 < m < (μ univ).toReal`,
the strict left ray has mass `(μ (Iio r)).toReal ≤ m` and every `x < r` has
`(μ (Iic x)).toReal < m`. -/
theorem toReal_Iio_sInf_le {μ : Measure ℝ} {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < (μ univ).toReal) :
    let r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
    (μ (Iio r)).toReal ≤ m ∧ ∀ x < r, (μ (Iic x)).toReal < m := by
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr fun h ↦ by simp [h] at hm1; linarith⟩
  obtain ⟨_, hbdd⟩ := nonempty_and_bddBelow_le_toReal_Iic hm0 hm1
  set r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
  have hlt_m : ∀ x < r, (μ (Iic x)).toReal < m := fun x hx ↦
    not_le.mp fun hmx ↦ (csInf_le hbdd hmx).not_gt hx
  have hunion : Iio r = ⋃ n : ℕ, Iic (r - 1 / (n + 1 : ℝ)) := by
    ext x; simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  have htend :
      Tendsto (fun n : ℕ ↦ μ (Iic (r - 1 / (n + 1 : ℝ)))) atTop (𝓝 (μ (Iio r))) := by
    rw [hunion]
    refine tendsto_measure_iUnion_atTop fun i j hij ↦ Iic_subset_Iic.mpr ?_
    have hcast : (i + 1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
    have hdiv : 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hcast
    linarith
  have hle : μ (Iio r) ≤ ENNReal.ofReal m :=
    le_of_tendsto htend <| Eventually.of_forall fun n ↦ by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hlt_m _ (by linarith)).le
  refine ⟨?_, hlt_m⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hm0.le, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- At the quantile cut point `r = sInf {r | m ≤ (μ (Iic r)).toReal}` for `0 < m < (μ univ).toReal`,
the closed left ray achieves the threshold: `m ≤ (μ (Iic r)).toReal`. -/
theorem le_toReal_Iic_sInf {μ : Measure ℝ} {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < (μ univ).toReal) :
    m ≤ (μ (Iic (sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}))).toReal := by
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr fun h ↦ by simp [h] at hm1; linarith⟩
  obtain ⟨hne, _⟩ := nonempty_and_bddBelow_le_toReal_Iic hm0 hm1
  set r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
  have hinter : Iic r = ⋂ n : ℕ, Iic (r + 1 / (n + 1 : ℝ)) := by
    ext x; simp only [mem_Iic, mem_iInter]
    constructor
    · intro hx n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · intro hx
      by_contra hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt))
      linarith [hx n]
  have htend :
      Tendsto (fun n : ℕ ↦ μ (Iic (r + 1 / (n + 1 : ℝ)))) atTop (𝓝 (μ (Iic r))) := by
    rw [hinter]
    refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun i j hij ↦ Iic_subset_Iic.mpr ?_) ⟨0, measure_ne_top μ _⟩
    have hcast : (i + 1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
    have hdiv : 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hcast
    linarith
  have hge : ENNReal.ofReal m ≤ μ (Iic r) :=
    ge_of_tendsto htend <| Eventually.of_forall fun n ↦ by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right r hpos)
      calc ENNReal.ofReal m ≤ μ (Iic y) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
            exact ENNReal.ofReal_le_ofReal hy
        _ ≤ μ (Iic (r + 1 / (n + 1 : ℝ))) := measure_mono (Iic_subset_Iic.mpr hylt.le)
  rwa [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Defining cumulative-mass identity for `killTop` (Duquesne–Le Gall, p. 28): for every finite
measure `μ` and every `a, x : ℝ`,
`killTop a μ (Iic x) = min (μ (Iic x)) (μ univ - ENNReal.ofReal a)`. -/
theorem killTop_Iic (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    killTop a μ (Iic x) = min (μ (Iic x)) (μ univ - ENNReal.ofReal a) := by
  by_cases ha : a ≤ 0
  · rw [killTop_of_nonpos ha, ENNReal.ofReal_eq_zero.mpr ha, tsub_zero,
      min_eq_left (measure_mono (subset_univ _))]
  have ha' : 0 < a := not_le.mp ha
  set m := (μ univ).toReal - a
  by_cases hm : m ≤ 0
  · rw [killTop_of_mass_le ha' (sub_nonpos.mp hm), FunLike.coe_zero, Pi.zero_apply]
    have hle : μ univ ≤ ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      exact ENNReal.ofReal_le_ofReal (sub_nonpos.mp hm)
    rw [tsub_eq_zero_of_le hle, min_eq_right zero_le]
  have hm0 : 0 < m := not_le.mp hm
  have hm1 : m < (μ univ).toReal := by linarith
  obtain ⟨hIio, hlt_m⟩ := toReal_Iio_sInf_le hm0 hm1
  have hIic := le_toReal_Iic_sInf hm0 hm1
  set r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
  have hm_eq : μ univ - ENNReal.ofReal a = ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ENNReal.ofReal_sub _ ha'.le]
  rw [killTop_def, ite_eq_right ha, ite_eq_right hm, add_apply,
    Measure.restrict_apply measurableSet_Iic, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, hm_eq]
  by_cases hxr : x < r
  · have hinter : Iic x ∩ Iio r = Iic x := inter_eq_left.mpr (Iic_subset_Iio.mpr hxr)
    rw [hinter, indicator_of_notMem (not_le.mpr hxr), mul_zero, add_zero, min_eq_left]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x))]
    exact ENNReal.ofReal_le_ofReal (hlt_m x hxr).le
  · have hrx : r ≤ x := not_lt.mp hxr
    have hinter : Iic x ∩ Iio r = Iio r :=
      inter_eq_right.mpr (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hrx))
    have hsum : μ (Iio r) + ENNReal.ofReal (m - (μ (Iio r)).toReal) = ENNReal.ofReal m := by
      nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top μ (Iio r))]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hIio), add_sub_cancel]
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
  · rw [killTop_of_mass_le ha' (by simp [hfin, ha'.le])]
    exact Measure.zero_le μ
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  set m := (μ univ).toReal - a
  by_cases hm : m ≤ 0
  · rw [killTop_of_mass_le ha' (sub_nonpos.mp hm)]
    exact Measure.zero_le μ
  have hIic := le_toReal_Iic_sInf (not_le.mp hm) (by linarith)
  set r := sInf {r : ℝ | m ≤ (μ (Iic r)).toReal}
  have hatom : ENNReal.ofReal (m - (μ (Iio r)).toReal) ≤ μ {r} := by
    have hsplit : μ (Iic r) = μ (Iio r) + μ {r} := by
      have hdisj : Disjoint (Iio r) {r} := disjoint_singleton_right.mpr (lt_irrefl r)
      rw [← measure_union hdisj (measurableSet_singleton r), Iio_union_right]
    have hsplit_real : (μ (Iic r)).toReal = (μ (Iio r)).toReal + (μ {r}).toReal := by
      rw [hsplit, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {r})]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [killTop_def, ite_eq_right ha, ite_eq_right hm]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [add_apply, Measure.restrict_apply hs, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hrs : r ∈ s
  · rw [indicator_of_mem hrs, Pi.one_apply, mul_one]
    have hdisj : Disjoint (s ∩ Iio r) {r} :=
      disjoint_singleton_right.mpr fun h ↦ lt_irrefl r h.2
    calc μ (s ∩ Iio r) + ENNReal.ofReal (m - (μ (Iio r)).toReal)
        ≤ μ (s ∩ Iio r) + μ {r} := add_le_add_right hatom _
      _ = μ (s ∩ Iio r ∪ {r}) := (measure_union hdisj (measurableSet_singleton r)).symm
      _ ≤ μ s := measure_mono (union_subset inter_subset_left (singleton_subset_iff.mpr hrs))
  · rw [indicator_of_notMem hrs, mul_zero, add_zero]
    exact measure_mono inter_subset_left

/-- Erasure preserves finiteness of a measure. -/
instance isFiniteMeasure_killTop (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (killTop a μ) :=
  isFiniteMeasure_of_le μ (killTop_le a μ)

/-- Total mass after erasing `a` from a finite measure `μ`. -/
theorem killTop_univ (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    killTop a μ univ = μ univ - ENNReal.ofReal a := by
  have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge x
  have hmono : Monotone fun n : ℕ ↦ Iic (n : ℝ) :=
    fun _ _ h ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
  have ht₁ : Tendsto (fun n : ℕ ↦ killTop a μ (Iic (n : ℝ))) atTop (𝓝 (killTop a μ univ)) := by
    rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
  have ht₂ : Tendsto (fun n : ℕ ↦ μ (Iic (n : ℝ))) atTop (𝓝 (μ univ)) := by
    rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
  have ht₃ : Tendsto (fun n : ℕ ↦ min (μ (Iic (n : ℝ))) (μ univ - ENNReal.ofReal a)) atTop
      (𝓝 (min (μ univ) (μ univ - ENNReal.ofReal a))) :=
    ht₂.min tendsto_const_nhds
  simp_rw [← killTop_Iic a μ] at ht₃
  rw [tendsto_nhds_unique ht₁ ht₃, min_eq_right tsub_le_self]

/-- Semigroup property of erasure (Duquesne–Le Gall, p. 28): erasing `a ≥ 0` and then `b ≥ 0`
equals erasing `a + b`. -/
theorem killTop_killTop {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (μ : Measure ℝ) :
    killTop b (killTop a μ) = killTop (a + b) μ := by
  by_cases hfin : μ univ = ⊤
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp
    · rw [killTop_of_mass_le ha' (by simp [hfin, ha'.le]), killTop_measure_zero,
        killTop_of_mass_le (add_pos_of_pos_of_nonneg ha' hb) (by simp [hfin]; linarith)]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [killTop_Iic, killTop_Iic, killTop_univ, killTop_Iic, tsub_tsub,
    ← ENNReal.ofReal_add ha hb, min_assoc,
    min_eq_right (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hb)) _)]

/-- Erasing mass does not increase `topHeight` when `μ` has a null upper tail. -/
theorem topHeight_killTop_le (a : ℝ) {μ : Measure ℝ} (hμ : ∃ r, μ (Ioi r) = 0) :
    topHeight (killTop a μ) ≤ topHeight μ :=
  topHeight_mono (killTop_le a μ) hμ

/-! ### Concatenation (`concatMeasure`) -/

/-- The concatenation `[μ, ν] = μ + ν(· - H(μ))` of two exploration measures
(Duquesne–Le Gall, p. 28). -/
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
theorem concatMeasure_univ (μ ν : Measure ℝ) :
    concatMeasure μ ν univ = μ univ + ν univ := by
  simp [concatMeasure_def, Measure.map_apply (measurable_add_const _) MeasurableSet.univ]

/-- Concatenation preserves finiteness of measures. -/
instance isFiniteMeasure_concatMeasure (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (concatMeasure μ ν) := by
  refine ⟨?_⟩
  rw [concatMeasure_univ]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, measure_lt_top ν univ⟩

/-- Top height is additive under concatenation of measures with null upper tails. -/
theorem topHeight_concatMeasure {μ ν : Measure ℝ}
    (hμ : ∃ r, μ (Ioi r) = 0) (hν : ∃ r, ν (Ioi r) = 0) :
    topHeight (concatMeasure μ ν) = topHeight μ + topHeight ν := by
  obtain ⟨r, hr⟩ := hν
  have hν_map : ∃ s, ν.map (· + topHeight μ) (Ioi s) = 0 := by
    refine ⟨r + topHeight μ, ?_⟩
    rw [Measure.map_apply (measurable_add_const _) measurableSet_Ioi]
    have hpre : (· + topHeight μ) ⁻¹' Ioi (r + topHeight μ) = Ioi r := by
      ext x; simp
    rw [hpre, hr]
  rw [concatMeasure_def, topHeight_add hμ hν_map]
  by_cases hν0 : ν (Ici 0) = 0
  · have hν_zero : topHeight ν = 0 :=
      le_antisymm (topHeight_le le_rfl (measure_mono_null Ioi_subset_Ici_self hν0))
        (topHeight_nonneg ν)
    have hle : topHeight (ν.map (· + topHeight μ)) ≤ topHeight μ := by
      refine topHeight_le (topHeight_nonneg μ) ?_
      rw [Measure.map_apply (measurable_add_const _) measurableSet_Ioi]
      have hpre : (· + topHeight μ) ⁻¹' Ioi (topHeight μ) = Ioi 0 := by
        ext x; simp
      rw [hpre]
      exact measure_mono_null Ioi_subset_Ici_self hν0
    rw [hν_zero, add_zero, max_eq_left hle]
  · rw [topHeight_map_add_const ⟨r, hr⟩ hν0 (topHeight_nonneg μ), add_comm (topHeight ν),
      max_eq_right (le_add_of_nonneg_right (topHeight_nonneg ν))]

/-- Concatenation is associative on measures with null upper tails. -/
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

end MeasureTheory.Measure
