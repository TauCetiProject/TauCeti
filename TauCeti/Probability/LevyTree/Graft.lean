/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.RunningMin
public import TauCeti.Topology.MetricSpace.CodedTree
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Excursion grafts along an ancestral line

For a continuous height path `g : C(ℝ≥0, ℝ)` coding a real tree, the branch height between two
times `s` and `u` is `TauCeti.codingMin g s u = sInf (g '' Set.uIcc s u)`. Fixing a marked time
`s`, for continuous `g ≥ 0` with `g 0 = 0` and `g = 0` on `[ζ, ∞)`, the past and future paths
`r ↦ g (s - r)` and `r ↦ g (s + r)` decompose the complement of the ancestral line (the spine
`{u ∈ (0, ζ) | g u = codingMin g s u}`) into their excursions above their running minima
(`TauCeti.runMin`, `TauCeti.IsExcursionInterval`, and `TauCeti.excursionAbove` in
`TauCeti.Probability.Process.RunningMin`).

Following Duquesne–Le Gall (*Probabilistic and fractal aspects of Lévy trees*, Probab. Theory
Relat. Fields 131 (2005), §4.2, (31)), we package the excursions of a path `k : ℝ≥0 → ℝ` as the
point measure `graftPointMeasure k` on `ℝ × C(ℝ≥0, ℝ)`, prove
`lintegral_graftPointMeasure_excursion` (for continuous `k` with `k = runMin k` on `[T, ∞)`)
identifying the Lebesgue integral over all excursions with the integral of
`(runMin k r, k r - runMin k r)` over `{r ∈ (0, T) | runMin k r < k r}`, define the combined graft
measure `markedGrafts` at a mark `s`, and prove `lintegral_branchHeight_eq`: for continuous `g ≥ 0`
with `g 0 = 0` and `g = 0` on `[ζ, ∞)`, the Lebesgue integral of any nonnegative function of
`(codingMin g s u, g u - codingMin g s u)` over `(0, ζ)` splits into the spine integral plus the
sum over all grafted excursions.

## Main definitions and results

* `TauCeti.LevyTree.codingMin_nonneg`, `TauCeti.LevyTree.codingMin_eq_runMin_sub`,
  `TauCeti.LevyTree.codingMin_eq_runMin_add`, `TauCeti.LevyTree.continuous_codingMin_right`,
  `TauCeti.LevyTree.measurableSet_codingMin_lt`, `TauCeti.LevyTree.measurableSet_eq_codingMin`:
  running-minimum, continuity, and measurability properties of `TauCeti.codingMin` on `ℝ≥0`.
* `TauCeti.LevyTree.graftPointMeasure`, `TauCeti.LevyTree.graftPointMeasure_def`,
  `TauCeti.LevyTree.lintegral_graftPointMeasure`,
  `TauCeti.LevyTree.lintegral_graftPointMeasure_excursion`: the excursion point measure
  `∑ δ_{(k a, excursionAbove k a b)}` and its integration identity.
* `TauCeti.LevyTree.markedGrafts`, `TauCeti.LevyTree.lintegral_markedGrafts`: the sum of
  `graftPointMeasure` for the past and future paths, and its integration identity.
* `TauCeti.LevyTree.lintegral_graftPointMeasure_past`,
  `TauCeti.LevyTree.lintegral_graftPointMeasure_future`: integral identities for the past and
  future paths.
* `TauCeti.LevyTree.lintegral_branchHeight_eq`: the spine-plus-grafts decomposition of `(0, ζ)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TauCeti.LevyTree

/-! ### Branch height (`TauCeti.codingMin` on `ℝ≥0`) -/

private lemma continuous_past (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (fun r : ℝ≥0 ↦ g (s - r)) :=
  g.continuous.comp (continuous_const.sub continuous_id)

private lemma continuous_future (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (fun r : ℝ≥0 ↦ g (s + r)) :=
  g.continuous.comp (continuous_const.add continuous_id)

private lemma toNNReal_coe_add (a : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    ((a : ℝ) + v).toNNReal = a + v.toNNReal := by
  rw [Real.toNNReal_add a.coe_nonneg hv, Real.toNNReal_coe]

private lemma setLIntegral_eq_of_add_left {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (c : ℝ) {f₁ f₂ : ℝ → ℝ≥0∞}
    (hiff : ∀ x, x ∈ S₁ ↔ c + x ∈ S₂) (hf : ∀ x ∈ S₁, f₁ x = f₂ (c + x)) :
    ∫⁻ x in S₁, f₁ x = ∫⁻ y in S₂, f₂ y := by
  rw [← lintegral_indicator hS₁, ← lintegral_indicator hS₂]
  conv_rhs => rw [← lintegral_add_left_eq_self _ c]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S₁
  · simp only [indicator_of_mem hx, indicator_of_mem ((hiff x).mp hx), hf x hx]
  · simp only [indicator_of_notMem hx, indicator_of_notMem (mt (hiff x).mpr hx)]

private lemma setLIntegral_eq_of_sub_left {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (c : ℝ) {f₁ f₂ : ℝ → ℝ≥0∞}
    (hiff : ∀ x, x ∈ S₂ ↔ c - x ∈ S₁) (hf : ∀ x ∈ S₂, f₁ (c - x) = f₂ x) :
    ∫⁻ y in S₁, f₁ y = ∫⁻ x in S₂, f₂ x := by
  rw [← lintegral_indicator hS₁, ← lintegral_indicator hS₂]
  conv_lhs => rw [← lintegral_sub_left_eq_self _ c]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S₂
  · simp only [indicator_of_mem hx, indicator_of_mem ((hiff x).mp hx), hf x hx]
  · simp only [indicator_of_notMem hx, indicator_of_notMem (mt (hiff x).mpr hx)]

/-- If `g` is everywhere nonnegative, then `codingMin g s u ≥ 0`. -/
theorem codingMin_nonneg {g : C(ℝ≥0, ℝ)} (hnn : ∀ u, 0 ≤ g u) (s u : ℝ≥0) :
    0 ≤ codingMin g s u := by
  obtain ⟨r, _, hgr⟩ := exists_mem_uIcc_eq_codingMin g s u
  exact hgr ▸ hnn r

/-- For `u ≤ s`, `codingMin g s u` equals the running minimum of the past path `r ↦ g (s - r)`
at time `s - u`. -/
theorem codingMin_eq_runMin_sub (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hus : u ≤ s) :
    codingMin g s u = runMin (fun r ↦ g (s - r)) (s - u) := by
  refine le_antisymm ?_ ?_
  · refine le_runMin fun r hr ↦ codingMin_le g ?_
    rw [Set.uIcc_of_ge hus]
    exact ⟨le_tsub_of_add_le_left
      (by rw [add_comm]; exact add_le_of_le_tsub_left_of_le hus hr), tsub_le_self⟩
  · obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s u
    rw [Set.uIcc_of_ge hus] at hr
    rw [← hgr]
    simpa [tsub_tsub_cancel_of_le hr.2] using
      runMin_le (k := fun r ↦ g (s - r)) (continuous_past g s) (tsub_le_tsub_left hr.1 s)

/-- For `s ≤ u`, `codingMin g s u` equals the running minimum of the future path `r ↦ g (s + r)`
at time `u - s`. -/
theorem codingMin_eq_runMin_add (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hsu : s ≤ u) :
    codingMin g s u = runMin (fun r ↦ g (s + r)) (u - s) := by
  refine le_antisymm ?_ ?_
  · refine le_runMin fun r hr ↦ codingMin_le g ?_
    rw [Set.uIcc_of_le hsu]
    exact ⟨le_self_add, add_le_of_le_tsub_left_of_le hsu hr⟩
  · obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s u
    rw [Set.uIcc_of_le hsu] at hr
    rw [← hgr]
    simpa [add_tsub_cancel_of_le hr.1] using
      runMin_le (k := fun r ↦ g (s + r)) (continuous_future g s) (tsub_le_tsub_right hr.2 s)

/-- `u ↦ codingMin g s u` is continuous. -/
theorem continuous_codingMin_right (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (codingMin g s) := by
  have h1 : Continuous (fun u : ℝ≥0 ↦ runMin (fun r ↦ g (s - r)) (s - u)) :=
    (continuous_runMin (continuous_past g s)).comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun u : ℝ≥0 ↦ runMin (fun r ↦ g (s + r)) (u - s)) :=
    (continuous_runMin (continuous_future g s)).comp (continuous_id.sub continuous_const)
  have heq : codingMin g s = fun u ↦
      if u ≤ s then runMin (fun r ↦ g (s - r)) (s - u)
      else runMin (fun r ↦ g (s + r)) (u - s) := by
    ext u
    split_ifs with h
    · exact codingMin_eq_runMin_sub g h
    · exact codingMin_eq_runMin_add g (le_of_not_ge h)
  rw [heq]
  exact Continuous.if_le h1 h2 continuous_id continuous_const fun u hu ↦ by simp [hu]

/-- For a continuous path `g` and mark `s`, the off-spine set
`{u : ℝ | codingMin g s u.toNNReal < g u.toNNReal}` is measurable. -/
theorem measurableSet_codingMin_lt (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    MeasurableSet {u : ℝ | codingMin g s u.toNNReal < g u.toNNReal} :=
  (isOpen_lt ((continuous_codingMin_right g s).comp continuous_real_toNNReal)
    (g.continuous.comp continuous_real_toNNReal)).measurableSet

/-- For a continuous path `g` and mark `s`, the spine set
`{u : ℝ | g u.toNNReal = codingMin g s u.toNNReal}` is measurable. -/
theorem measurableSet_eq_codingMin (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    MeasurableSet {u : ℝ | g u.toNNReal = codingMin g s u.toNNReal} :=
  (isClosed_eq (g.continuous.comp continuous_real_toNNReal)
    ((continuous_codingMin_right g s).comp continuous_real_toNNReal)).measurableSet

/-! ### Graft point measure -/

/-- The point measure `P^k = ∑ δ_{(k a, excursionAbove k a b)}` on `ℝ × C(ℝ≥0, ℝ)` over the
excursion intervals `(a, b)` of `k` above its running minimum (Duquesne–Le Gall 2005, §4.2,
(31)). -/
def graftPointMeasure (k : ℝ≥0 → ℝ) : Measure (ℝ × C(ℝ≥0, ℝ)) :=
  Measure.sum fun i : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} ↦
    Measure.dirac (k i.val.1, excursionAbove k i.val.1 i.val.2)

/-- Defining equation for `graftPointMeasure`. -/
theorem graftPointMeasure_def (k : ℝ≥0 → ℝ) :
    graftPointMeasure k =
      Measure.sum fun i : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} ↦
        Measure.dirac (k i.val.1, excursionAbove k i.val.1 i.val.2) := by
  rfl

/-- Integration against `graftPointMeasure k` sums over all excursion intervals of `k`. -/
theorem lintegral_graftPointMeasure (k : ℝ≥0 → ℝ) (F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂graftPointMeasure k =
      ∑' i : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2},
        F (k i.val.1, excursionAbove k i.val.1 i.val.2) := by
  rw [graftPointMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun i ↦ lintegral_dirac _ F

/-- Integrating a functional of `(height, excursion value)` against `graftPointMeasure k` equals
the Lebesgue integral of `(runMin k r, k r - runMin k r)` over `{r ∈ (0, T) | runMin k r < k r}`,
for any continuous `k` that coincides with `runMin k` on `[T, ∞)`. -/
theorem lintegral_graftPointMeasure_excursion {k : ℝ≥0 → ℝ} (hk : Continuous k)
    {T : ℝ≥0} (hT : ∀ u, T ≤ u → k u = runMin k u) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
        (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
        ∂graftPointMeasure k =
      ∫⁻ r in {r : ℝ | r ∈ Ioo 0 (T : ℝ) ∧ runMin k r.toNNReal < k r.toNNReal},
        G (runMin k r.toNNReal, k r.toNNReal - runMin k r.toNNReal) := by
  rw [lintegral_graftPointMeasure]
  have hterm : ∀ i : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2},
      (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < excursionAbove k i.val.1 i.val.2 v.toNNReal},
        G (k i.val.1, excursionAbove k i.val.1 i.val.2 v.toNNReal) ∂volume) =
      ∫⁻ r in Ioo (i.val.1 : ℝ) (i.val.2 : ℝ),
        G (runMin k r.toNNReal, k r.toNNReal - runMin k r.toNNReal) := by
    intro ⟨⟨a, b⟩, hi⟩
    rw [hi.setOf_excursionAbove_pos_eq_Ioo hk]
    refine setLIntegral_eq_of_add_left measurableSet_Ioo measurableSet_Ioo (a : ℝ)
      (fun v ↦ ⟨fun hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩,
        fun hm ↦ ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩)
      fun v hv ↦ ?_
    have hnn := toNNReal_coe_add a hv.1.le
    have hav : a < a + v.toNNReal := lt_add_of_pos_right a (Real.toNNReal_pos.mpr hv.1)
    have havb : a + v.toNNReal < b :=
      hnn ▸ (Real.toNNReal_lt_iff_lt_coe (add_nonneg a.coe_nonneg hv.1.le)).mpr
        (by linarith [hv.2])
    simp only [excursionAbove_apply_of_continuous hk, min_eq_left (le_of_lt havb), hnn,
      hi.runMin_eq hk (le_of_lt hav) (le_of_lt havb)]
  simp_rw [hterm]
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioo)
    (fun i j hij ↦ i.property.disjoint j.property (fun h ↦ hij (Subtype.ext h))),
    iUnion_isExcursionInterval hk hT]

/-! ### Marked grafts and spine-plus-grafts decomposition -/

/-- The subtrees grafted on the ancestral line of `s`, coded by the excursions of the past path
`r ↦ g (s - r)` and the future path `r ↦ g (s + r)` (Duquesne–Le Gall 2005, (31)). -/
def markedGrafts (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) : Measure (ℝ × C(ℝ≥0, ℝ)) :=
  graftPointMeasure (fun r ↦ g (s - r)) + graftPointMeasure (fun r ↦ g (s + r))

/-- Defining equation for `markedGrafts`. -/
theorem markedGrafts_def (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    markedGrafts g s =
      graftPointMeasure (fun r ↦ g (s - r)) + graftPointMeasure (fun r ↦ g (s + r)) := by
  rfl

/-- Integration against `markedGrafts g s` splits into the sum of integrals against the past and
future graft point measures. -/
theorem lintegral_markedGrafts (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) (F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂markedGrafts g s =
      (∫⁻ p, F p ∂graftPointMeasure (fun r ↦ g (s - r))) +
        ∫⁻ p, F p ∂graftPointMeasure (fun r ↦ g (s + r)) := by
  rw [markedGrafts_def, lintegral_add_measure]

/-- Integral of `(height, excursion value)` against `graftPointMeasure` of the past path
`r ↦ g (s - r)`: it equals the integral over `{u ∈ (0, s) | codingMin g s u < g u}`. -/
theorem lintegral_graftPointMeasure_past {g : C(ℝ≥0, ℝ)} {s : ℝ≥0} (hg0 : g 0 = 0)
    (hnn : ∀ u : ℝ≥0, 0 ≤ g u) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
        (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
        ∂graftPointMeasure (fun r ↦ g (s - r)) =
      ∫⁻ u in {u : ℝ | u ∈ Ioo (0 : ℝ) (s : ℝ) ∧
          codingMin g s u.toNNReal < g u.toNNReal},
        G (codingMin g s u.toNNReal, g u.toNNReal - codingMin g s u.toNNReal) := by
  let kL : ℝ≥0 → ℝ := fun r ↦ g (s - r)
  have hkL : Continuous kL := continuous_past g s
  have hTL : ∀ r, s ≤ r → kL r = runMin kL r := fun r hr ↦
    eq_runMin_of_forall_le fun x _ ↦ by
      simp [kL, tsub_eq_zero_of_le hr, hg0, hnn (s - x)]
  rw [lintegral_graftPointMeasure_excursion hkL hTL]
  have hsub_of : ∀ {u : ℝ}, 0 < u → u < (s : ℝ) →
      u.toNNReal ≤ s ∧ ((s : ℝ) - u).toNNReal = s - u.toNNReal := fun {u} hu0 hus ↦ by
    have hus' : u.toNNReal ≤ s :=
      NNReal.coe_le_coe.mp ((Real.coe_toNNReal u hu0.le).trans_le hus.le)
    exact ⟨hus', NNReal.eq <| by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hus.le), NNReal.coe_sub hus',
        Real.coe_toNNReal _ hu0.le]⟩
  refine setLIntegral_eq_of_sub_left
    (measurableSet_Ioo.inter (measurableSet_runMin_lt hkL))
    (measurableSet_Ioo.inter (measurableSet_codingMin_lt g s)) (s : ℝ)
    (fun u ↦ ⟨fun ⟨⟨hu0, hus⟩, hlt⟩ ↦ by
      obtain ⟨hus', hsub⟩ := hsub_of hu0 hus
      refine ⟨⟨sub_pos.mpr hus, sub_lt_self _ hu0⟩, ?_⟩
      simp only [mem_ofPred_eq] at hlt ⊢
      rw [hsub, ← codingMin_eq_runMin_sub g hus']
      simpa [kL, tsub_tsub_cancel_of_le hus'] using hlt,
      fun ⟨⟨h1, h2⟩, hlt⟩ ↦ by
      have hu0 : 0 < u := by linarith
      have hus : u < (s : ℝ) := by linarith
      obtain ⟨hus', hsub⟩ := hsub_of hu0 hus
      simp only [mem_ofPred_eq] at hlt ⊢
      rw [hsub, ← codingMin_eq_runMin_sub g hus'] at hlt
      exact ⟨⟨hu0, hus⟩, by simpa [kL, tsub_tsub_cancel_of_le hus'] using hlt⟩⟩)
    fun u ⟨⟨hu0, hus⟩, _⟩ ↦ by
      obtain ⟨hus', hsub⟩ := hsub_of hu0 hus
      simp only [hsub, ← codingMin_eq_runMin_sub g hus', kL, tsub_tsub_cancel_of_le hus']

/-- Integral of `(height, excursion value)` against `graftPointMeasure` of the future path
`r ↦ g (s + r)`: it equals the integral over `{u ∈ (s, ζ) | codingMin g s u < g u}`. -/
theorem lintegral_graftPointMeasure_future {g : C(ℝ≥0, ℝ)} {ζ s : ℝ≥0}
    (hnn : ∀ u : ℝ≥0, 0 ≤ g u) (hζ : ∀ u : ℝ≥0, ζ ≤ u → g u = 0) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
        (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
        ∂graftPointMeasure (fun r ↦ g (s + r)) =
      ∫⁻ u in {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ codingMin g s u.toNNReal < g u.toNNReal},
        G (codingMin g s u.toNNReal, g u.toNNReal - codingMin g s u.toNNReal) := by
  let kR : ℝ≥0 → ℝ := fun r ↦ g (s + r)
  have hkR : Continuous kR := continuous_future g s
  have hTR : ∀ r, ζ - s ≤ r → kR r = runMin kR r := fun r hr ↦
    eq_runMin_of_forall_le fun x _ ↦ by
      have hz : g (s + r) = 0 := hζ (s + r) <| by
        rcases le_total s ζ with hs | hs
        · exact (add_tsub_cancel_of_le hs) ▸ add_le_add_right hr s
        · exact hs.trans le_self_add
      simp only [kR, hz]
      exact hnn (s + x)
  rw [lintegral_graftPointMeasure_excursion hkR hTR]
  have hIoo : ∀ r : ℝ, r ∈ Ioo 0 ((ζ - s : ℝ≥0) : ℝ) ↔ (s : ℝ) + r ∈ Ioo (s : ℝ) (ζ : ℝ) := by
    intro r
    constructor
    · rintro ⟨hr0, hrζ⟩
      have hsζ : s ≤ ζ := by
        by_contra h
        have : ((ζ - s : ℝ≥0) : ℝ) = 0 := by simp [tsub_eq_zero_of_le (le_of_lt (not_le.mp h))]
        linarith
      rw [NNReal.coe_sub hsζ] at hrζ
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hsζ : s ≤ ζ := by exact_mod_cast (by linarith : (s : ℝ) ≤ (ζ : ℝ))
      rw [NNReal.coe_sub hsζ]
      exact ⟨by linarith, by linarith⟩
  refine setLIntegral_eq_of_add_left
    (measurableSet_Ioo.inter (measurableSet_runMin_lt hkR))
    (measurableSet_Ioo.inter (measurableSet_codingMin_lt g s)) (s : ℝ)
    (fun r ↦ ⟨fun ⟨h1, hlt⟩ ↦ ⟨(hIoo r).mp h1, by
      simp only [mem_ofPred_eq] at hlt ⊢
      rw [toNNReal_coe_add s h1.1.le, codingMin_eq_runMin_add g le_self_add, add_tsub_cancel_left]
      exact hlt⟩,
      fun ⟨h2, hlt⟩ ↦ by
      have h1 := (hIoo r).mpr h2
      simp only [mem_ofPred_eq] at hlt ⊢
      rw [toNNReal_coe_add s h1.1.le, codingMin_eq_runMin_add g le_self_add,
        add_tsub_cancel_left] at hlt
      exact ⟨h1, hlt⟩⟩)
    fun r ⟨h1, _⟩ ↦ by
      simp only [toNNReal_coe_add s h1.1.le, codingMin_eq_runMin_add g le_self_add,
        add_tsub_cancel_left, kR]

/-- **Spine-plus-grafts decomposition of the Lebesgue integral** (Duquesne–Le Gall 2005, §4.2,
(31)): for a continuous nonnegative height path `g` with `g 0 = 0` and `g = 0` on `[ζ, ∞)`, the
integral of `G (codingMin g s u, g u - codingMin g s u)` over `(0, ζ)` decomposes into the
integral over the ancestral spine `{u ∈ (0, ζ) | g u = codingMin g s u}` plus the sum over the
grafted excursions in `markedGrafts g s`. -/
theorem lintegral_branchHeight_eq {g : C(ℝ≥0, ℝ)} {ζ s : ℝ≥0} (hg0 : g 0 = 0)
    (hnn : ∀ u : ℝ≥0, 0 ≤ g u) (hζ : ∀ u : ℝ≥0, ζ ≤ u → g u = 0) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo 0 (ζ : ℝ), G (codingMin g s u.toNNReal,
        g u.toNNReal - codingMin g s u.toNNReal) =
      (∫⁻ u in {u : ℝ | u ∈ Ioo 0 (ζ : ℝ) ∧ g u.toNNReal = codingMin g s u.toNNReal},
          G (g u.toNNReal, 0)) +
        ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
          (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
          ∂markedGrafts g s := by
  rw [lintegral_markedGrafts,
    lintegral_graftPointMeasure_past hg0 hnn, lintegral_graftPointMeasure_future hnn hζ]
  let A := {u : ℝ | u ∈ Ioo 0 (ζ : ℝ) ∧ g u.toNNReal = codingMin g s u.toNNReal}
  let B := {u : ℝ | u ∈ Ioo (0 : ℝ) (min (s : ℝ) (ζ : ℝ)) ∧
    codingMin g s u.toNNReal < g u.toNNReal}
  let C := {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ codingMin g s u.toNNReal < g u.toNNReal}
  have hB_eq : {u : ℝ | u ∈ Ioo (0 : ℝ) (s : ℝ) ∧ codingMin g s u.toNNReal < g u.toNNReal} = B := by
    ext u
    refine ⟨fun ⟨⟨hu0, hus⟩, hlt⟩ ↦ ⟨⟨hu0, lt_min hus ?_⟩, hlt⟩,
      fun ⟨⟨hu0, hm⟩, hlt⟩ ↦ ⟨⟨hu0, lt_of_lt_of_le hm (min_le_left _ _)⟩, hlt⟩⟩
    by_contra hge
    have hge' : ζ ≤ u.toNNReal :=
      NNReal.coe_le_coe.mp ((not_lt.mp hge).trans_eq (Real.coe_toNNReal u hu0.le).symm)
    linarith [hζ _ hge', codingMin_nonneg hnn s u.toNNReal]
  rw [hB_eq]
  have hmeasB : MeasurableSet B := measurableSet_Ioo.inter (measurableSet_codingMin_lt g s)
  have hmeasC : MeasurableSet C := measurableSet_Ioo.inter (measurableSet_codingMin_lt g s)
  have hdisjBC : Disjoint B C := Set.disjoint_left.mpr fun _ hB hC ↦ by
    linarith [lt_of_lt_of_le hB.1.2 (min_le_left _ _), hC.1.1]
  have hdisjA : Disjoint A (B ∪ C) := Set.disjoint_left.mpr fun _ hA hBC ↦ by
    rcases hBC with h | h <;> linarith [hA.2, h.2]
  have hunion : Ioo 0 (ζ : ℝ) = A ∪ (B ∪ C) := by
    ext u
    simp only [mem_union, A, B, C, mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨hu0, huζ⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_eq_of_le (codingMin_le g (right_mem_uIcc : u.toNNReal ∈ uIcc s u.toNNReal))
        with hlt | heq
      · rcases lt_trichotomy u (s : ℝ) with hus | rfl | hsu
        · exact Or.inr (Or.inl ⟨⟨hu0, lt_min hus huζ⟩, hlt⟩)
        · exact absurd hlt (by simp [Real.toNNReal_coe])
        · exact Or.inr (Or.inr ⟨⟨hsu, huζ⟩, hlt⟩)
      · exact Or.inl ⟨⟨hu0, huζ⟩, heq.symm⟩
    · rcases h with ⟨h, _⟩ | ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
      · exact h
      · exact ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩
      · exact ⟨lt_of_le_of_lt s.coe_nonneg h1, h2⟩
  have hAeq :
      (∫⁻ u in A, G (codingMin g s u.toNNReal, g u.toNNReal - codingMin g s u.toNNReal)) =
        ∫⁻ u in A, G (g u.toNNReal, 0) :=
    setLIntegral_congr_fun (measurableSet_Ioo.inter (measurableSet_eq_codingMin g s))
      fun _ hu ↦ by simp [hu.2]
  conv_lhs => rw [hunion]
  rw [lintegral_union (hmeasB.union hmeasC) hdisjA, lintegral_union hmeasC hdisjBC, hAeq]

end TauCeti.LevyTree
