/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AddCircle
public import TauCeti.Probability.Cdf
import TauCeti.Algebra.AddCircle

/-!
# Cumulative distribution functions of circle laws in half-open charts

Reading a probability measure `μ` on `AddCircle p` (`p > 0`) in the chart `[a, a + p)` via
`AddCircle.equivIco p a` produces a probability measure on `ℝ` supported on `[a, a + p)`. Its
cumulative distribution function vanishes strictly below `a`, equals `1` on `[a + p, ∞)`, and has
left limit `1` at every point `t ≥ a + p`.

When the cut point moves from `a` to `b ∈ [a, a + p]`, the chart CDF transforms by subtracting the
mass `F_a(b⁻)` of `[a, b)` on `[b, a + p)` and adding `1 - F_a(b⁻)` to `F_a(s - p)` on the
wrapped segment `[a + p, b + p)`. These change-of-cut-point identities hold for every probability
measure on `AddCircle p` (atoms allowed).

## Main results

* `MeasureTheory.Measure.cdf_map_coe_equivIco_of_lt`: the chart CDF vanishes strictly below `a`.
* `MeasureTheory.Measure.cdf_map_coe_equivIco_of_add_le`: the chart CDF equals `1` at every
  `t ≥ a + p`.
* `MeasureTheory.Measure.leftLim_cdf_map_coe_equivIco_of_add_le`: the left limit of the chart CDF
  equals `1` at every `t ≥ a + p`.
* `MeasureTheory.Measure.cdf_map_coe_equivIco_of_mem_Ico`: change of cut point on `[b, a + p)`.
* `MeasureTheory.Measure.cdf_map_coe_equivIco_of_mem_Ico_add`: change of cut point on the wrapped
  interval `[a + p, b + p)`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {p : ℝ} [Fact (0 < p)]

/-- The cumulative distribution function of a probability law on `AddCircle p` read in the chart
`[a, a + p)` vanishes strictly below `a`. -/
theorem cdf_map_coe_equivIco_of_lt (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ]
    (a : ℝ) {t : ℝ} (ht : t < a) :
    cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) t = 0 :=
  cdf_eq_zero_of_ae_lt _ <|
    (ae_map_iff (AddCircle.measurable_coe_equivIco a).aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mpr
      (ae_of_all _ fun z ↦ ht.trans_le (AddCircle.equivIco p a z).property.left)

/-- The cumulative distribution function of a probability law on `AddCircle p` read in the chart
`[a, a + p)` equals `1` at every `t ≥ a + p`. -/
theorem cdf_map_coe_equivIco_of_add_le (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ]
    (a : ℝ) {t : ℝ} (ht : a + p ≤ t) :
    cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) t = 1 :=
  cdf_eq_one_of_ae_le _ <|
    (ae_map_iff (AddCircle.measurable_coe_equivIco a).aemeasurable
      (measurableSet_le measurable_id measurable_const)).mpr
      (ae_of_all _ fun z ↦ (AddCircle.equivIco p a z).property.right.le.trans ht)

/-- The left limit of the chart CDF of a probability law on `AddCircle p` equals `1` at every
`t ≥ a + p`. -/
theorem leftLim_cdf_map_coe_equivIco_of_add_le (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ]
    (a : ℝ) {t : ℝ} (ht : a + p ≤ t) :
    leftLim (cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ))) t = 1 := by
  rw [leftLim_cdf, measureReal_def, AddCircle.map_coe_equivIco_Iio_of_add_le μ ht, measure_univ,
    ENNReal.toReal_one]

/-- **Change of cut point on `[b, a + p)`.** For a probability measure `μ` on `AddCircle p` (atoms
allowed) and `a ≤ b`, on `s ∈ [b, a + p)` the chart CDF based at `b` differs from that based at `a`
by subtracting the open-ray mass below `b`. -/
theorem cdf_map_coe_equivIco_of_mem_Ico (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ]
    {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Ico b (a + p)) :
    cdf (μ.map fun z ↦ (AddCircle.equivIco p b z : ℝ)) s =
      cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) s -
        (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)).real (Iio b) := by
  have hbp : b ≤ a + p := (hs.left.trans_lt hs.right).le
  rw [cdf_eq_real, cdf_eq_real,
    ← measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hs.left)) measurableSet_Iio,
    map_measureReal_apply (AddCircle.measurable_coe_equivIco b) measurableSet_Iic,
    map_measureReal_apply (AddCircle.measurable_coe_equivIco a)
      (measurableSet_Iic.diff measurableSet_Iio)]
  congr 1; ext z
  simp only [mem_preimage, mem_Iic, Set.mem_sdiff, mem_Iio, not_lt, and_comm]
  rw [AddCircle.coe_equivIco_shift hab hbp z]; split_ifs with h
  · exact ⟨fun h1 ↦ ⟨h, h1⟩, fun h1 ↦ h1.right⟩
  · exact ⟨fun h1 ↦ False.elim (by linarith [(AddCircle.equivIco p a z).property.left, hs.right]),
      fun h1 ↦ False.elim (h h1.left)⟩

/-- **Change of cut point on the wrapped interval `[a + p, b + p)`.** For a probability measure `μ`
on `AddCircle p` (atoms allowed) and `b ≤ a + p`, on `s ∈ [a + p, b + p)` the chart CDF based at
`b` equals `1 - F_a(b⁻) + F_a(s - p)`. -/
theorem cdf_map_coe_equivIco_of_mem_Ico_add (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ]
    {a b s : ℝ} (hbp : b ≤ a + p) (hs : s ∈ Ico (a + p) (b + p)) :
    cdf (μ.map fun z ↦ (AddCircle.equivIco p b z : ℝ)) s =
      1 - (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)).real (Iio b) +
        cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) (s - p) := by
  have hab : a ≤ b := by linarith [hs.left, hs.right]
  have hdisj : Disjoint (Iio b)ᶜ (Iic (s - p)) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy1 (hy2.trans_lt (by linarith [hs.right]))
  rw [cdf_eq_real, cdf_eq_real,
    ← probReal_compl_eq_one_sub (μ := μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
      measurableSet_Iio, ← measureReal_union hdisj measurableSet_Iic,
    map_measureReal_apply (AddCircle.measurable_coe_equivIco b) measurableSet_Iic,
    map_measureReal_apply (AddCircle.measurable_coe_equivIco a)
      (measurableSet_Iio.compl.union measurableSet_Iic)]
  congr 1; ext z
  simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_Iio, not_lt]
  rw [AddCircle.coe_equivIco_shift hab hbp z]; split_ifs with h
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ (AddCircle.equivIco p a z).property.right.le.trans hs.left⟩
  · exact ⟨fun h1 ↦ Or.inr (by linarith),
      fun h1 ↦ h1.elim (fun h2 ↦ False.elim (h h2)) (fun h2 ↦ by linarith)⟩

end MeasureTheory.Measure
