/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.RunningMin
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Excursion grafts along an ancestral line

For a continuous height path `g : C(ℝ≥0, ℝ)` coding a real tree, the branch height between two
times `s` and `u` is `branchHeight g s u = sInf (g '' Set.uIcc s u)`. Fixing a marked time `s`, the
past and future paths `r ↦ g (s - r)` and `r ↦ g (s + r)` decompose the complement of the ancestral
line (the spine `{u | g u = branchHeight g s u}`) into their excursions above their running minima
(`TauCeti.runMin`, `TauCeti.IsExcursionInterval`, and `TauCeti.excursionAbove` in
`TauCeti.Probability.Process.RunningMin`).

Following Duquesne–Le Gall (*Probabilistic and fractal aspects of Lévy trees*, Probab. Theory
Relat. Fields 131 (2005), §4.2, (31)), we package the excursions of a path `k : ℝ≥0 → ℝ` as the
point measure `graftPointMeasure k` on `ℝ × C(ℝ≥0, ℝ)`, prove
`lintegral_graftPointMeasure_excursion` identifying the Lebesgue integral over all excursions with
the integral of `(runMin k r, k r - runMin k r)` over `{r ∈ (0, T) | runMin k r < k r}`, define the
combined graft measure `markedGrafts` at a mark `s`, and prove `lintegral_branchHeight_eq`: the
Lebesgue integral of any nonnegative function of `(branchHeight g s u, g u - branchHeight g s u)`
over `(0, ζ)` splits into the spine integral plus the sum over all grafted excursions.

## Main definitions and results

* `TauCeti.LevyTree.branchHeight`: `inf_{[s ∧ u, s ∨ u]} g`, the height of the branch point.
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

/-! ### Branch height -/

/-- The height `inf_{[s ∧ u, s ∨ u]} g` of the branch point of `s` and `u` in the tree coded
by `g`. -/
def branchHeight (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) : ℝ :=
  sInf (g '' Set.uIcc s u)

/-- Defining equation for `branchHeight`. -/
theorem branchHeight_def (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u = sInf (g '' Set.uIcc s u) := by
  rfl

private lemma continuous_past (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (fun r : ℝ≥0 ↦ g (s - r)) :=
  g.continuous.comp (continuous_const.sub continuous_id)

private lemma continuous_future (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (fun r : ℝ≥0 ↦ g (s + r)) :=
  g.continuous.comp (continuous_const.add continuous_id)

/-- `branchHeight g s u` is symmetric in `s` and `u`. -/
theorem branchHeight_symm (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u = branchHeight g u s := by
  rw [branchHeight_def, branchHeight_def, Set.uIcc_comm]

/-- `branchHeight g s s = g s`. -/
@[simp]
theorem branchHeight_self (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    branchHeight g s s = g s := by
  simp [branchHeight_def]

/-- `c ≤ branchHeight g s u` if and only if `c ≤ g r` for all `r ∈ Set.uIcc s u`. -/
theorem le_branchHeight_iff (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) {c : ℝ} :
    c ≤ branchHeight g s u ↔ ∀ r ∈ Set.uIcc s u, c ≤ g r := by
  rw [branchHeight_def]
  have hbdd : BddBelow (g '' Set.uIcc s u) :=
    isCompact_uIcc.bddBelow_image g.continuous.continuousOn
  have hne : (g '' Set.uIcc s u).Nonempty := ⟨g s, s, Set.left_mem_uIcc, rfl⟩
  exact ⟨fun hc r hr ↦ hc.trans (csInf_le hbdd ⟨r, hr, rfl⟩),
    fun hc ↦ le_csInf hne (by rintro _ ⟨r, hr, rfl⟩; exact hc r hr)⟩

/-- `branchHeight g s u ≤ g r` for every `r ∈ Set.uIcc s u`. -/
theorem branchHeight_le_of_mem_uIcc (g : C(ℝ≥0, ℝ)) {s u r : ℝ≥0} (hr : r ∈ Set.uIcc s u) :
    branchHeight g s u ≤ g r :=
  csInf_le (isCompact_uIcc.bddBelow_image g.continuous.continuousOn) ⟨r, hr, rfl⟩

/-- `branchHeight g s u ≤ g u`. -/
theorem branchHeight_le_right (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u ≤ g u :=
  branchHeight_le_of_mem_uIcc g Set.right_mem_uIcc

/-- If `g` is everywhere nonnegative, then `branchHeight g s u ≥ 0`. -/
theorem branchHeight_nonneg {g : C(ℝ≥0, ℝ)} (hnn : ∀ u, 0 ≤ g u) (s u : ℝ≥0) :
    0 ≤ branchHeight g s u :=
  (le_branchHeight_iff g s u).mpr fun r _ ↦ hnn r

private lemma sInf_uIcc_eq_runMin {g : C(ℝ≥0, ℝ)} {s u t : ℝ≥0}
    {φ ψ : ℝ≥0 → ℝ≥0} (hφ_cont : Continuous φ)
    (hφ : ∀ r ≤ t, φ r ∈ Set.uIcc s u) (hψ : ∀ r ∈ Set.uIcc s u, ψ r ≤ t ∧ φ (ψ r) = r) :
    branchHeight g s u = runMin (fun r ↦ g (φ r)) t := by
  refine le_antisymm ?_ ?_
  · exact le_runMin fun r hr ↦ branchHeight_le_of_mem_uIcc g (hφ r hr)
  · refine (le_branchHeight_iff g s u).mpr fun r hr ↦ ?_
    obtain ⟨hmem, hinv⟩ := hψ r hr
    simpa [hinv] using runMin_le (k := fun r ↦ g (φ r)) (g.continuous.comp hφ_cont) hmem

/-- For `u ≤ s`, `branchHeight g s u` equals the running minimum of the past path `r ↦ g (s - r)`
at time `s - u`. -/
theorem branchHeight_eq_runMin_sub (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hus : u ≤ s) :
    branchHeight g s u = runMin (fun r ↦ g (s - r)) (s - u) :=
  sInf_uIcc_eq_runMin (continuous_const.sub continuous_id)
    (fun r hr ↦ by
      rw [Set.uIcc_of_ge hus]
      exact ⟨le_tsub_of_add_le_left
        (by rw [add_comm]; exact add_le_of_le_tsub_left_of_le hus hr), tsub_le_self⟩)
    (fun r hr ↦ by
      rw [Set.uIcc_of_ge hus] at hr
      exact ⟨tsub_le_tsub_left hr.1 s, tsub_tsub_cancel_of_le hr.2⟩)

/-- For `s ≤ u`, `branchHeight g s u` equals the running minimum of the future path `r ↦ g (s + r)`
at time `u - s`. -/
theorem branchHeight_eq_runMin_add (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hsu : s ≤ u) :
    branchHeight g s u = runMin (fun r ↦ g (s + r)) (u - s) :=
  sInf_uIcc_eq_runMin (continuous_const.add continuous_id)
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hsu]
      exact ⟨le_self_add, add_le_of_le_tsub_left_of_le hsu hr⟩)
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hsu] at hr
      exact ⟨tsub_le_tsub_right hr.2 s, add_tsub_cancel_of_le hr.1⟩)

/-- `u ↦ branchHeight g s u` is continuous. -/
theorem continuous_branchHeight_right (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (branchHeight g s) := by
  have h1 : Continuous (fun u : ℝ≥0 ↦ runMin (fun r ↦ g (s - r)) (s - u)) :=
    (continuous_runMin (continuous_past g s)).comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun u : ℝ≥0 ↦ runMin (fun r ↦ g (s + r)) (u - s)) :=
    (continuous_runMin (continuous_future g s)).comp (continuous_id.sub continuous_const)
  have heq : branchHeight g s = fun u ↦
      if u ≤ s then runMin (fun r ↦ g (s - r)) (s - u)
      else runMin (fun r ↦ g (s + r)) (u - s) := by
    ext u
    split_ifs with h
    · exact branchHeight_eq_runMin_sub g h
    · exact branchHeight_eq_runMin_add g (le_of_not_ge h)
  rw [heq]
  exact Continuous.if_le h1 h2 continuous_id continuous_const fun u hu ↦ by
    simp [hu]

private lemma measurableSet_branchHeight_lt (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    MeasurableSet {u : ℝ | branchHeight g s u.toNNReal < g u.toNNReal} :=
  (isOpen_lt ((continuous_branchHeight_right g s).comp continuous_real_toNNReal)
    (g.continuous.comp continuous_real_toNNReal)).measurableSet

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
    rw [hi.setOf_excursionAbove_pos_eq_Ioo hk, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    conv_rhs => rw [← lintegral_add_left_eq_self _ (a : ℝ)]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ Ioo (0 : ℝ) ((b : ℝ) - (a : ℝ))
    · have hmem : (a : ℝ) + v ∈ Ioo (a : ℝ) (b : ℝ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hnn : ((a : ℝ) + v).toNNReal = a + v.toNNReal := by
        rw [Real.toNNReal_add a.coe_nonneg hv.1.le, Real.toNNReal_coe]
      have hav : a < a + v.toNNReal := lt_add_of_pos_right a (Real.toNNReal_pos.mpr hv.1)
      have havb : a + v.toNNReal < b :=
        hnn ▸ (Real.toNNReal_lt_iff_lt_coe (add_nonneg a.coe_nonneg hv.1.le)).mpr hmem.2
      simp only [indicator_of_mem hv, indicator_of_mem hmem,
        excursionAbove_apply_of_continuous hk, min_eq_left (le_of_lt havb), hnn,
        hi.runMin_eq hk (le_of_lt hav) (le_of_lt havb)]
    · have hnot : (a : ℝ) + v ∉ Ioo (a : ℝ) (b : ℝ) := fun hm ↦
        hv ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [indicator_of_notMem hv, indicator_of_notMem hnot]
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
`r ↦ g (s - r)`: it equals the integral over `{u ∈ (0, min s ζ) | branchHeight g s u < g u}`. -/
theorem lintegral_graftPointMeasure_past {g : C(ℝ≥0, ℝ)} {ζ s : ℝ≥0} (hg0 : g 0 = 0)
    (hnn : ∀ u : ℝ≥0, 0 ≤ g u) (hζ : ∀ u : ℝ≥0, ζ ≤ u → g u = 0) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
        (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
        ∂graftPointMeasure (fun r ↦ g (s - r)) =
      ∫⁻ u in {u : ℝ | u ∈ Ioo (0 : ℝ) (min (s : ℝ) (ζ : ℝ)) ∧
          branchHeight g s u.toNNReal < g u.toNNReal},
        G (branchHeight g s u.toNNReal, g u.toNNReal - branchHeight g s u.toNNReal) := by
  let kL : ℝ≥0 → ℝ := fun r ↦ g (s - r)
  have hkL : Continuous kL := continuous_past g s
  have hTL : ∀ r, s ≤ r → kL r = runMin kL r := fun r hr ↦
    eq_runMin_of_forall_le fun x _ ↦ by
      simp [kL, tsub_eq_zero_of_le hr, hg0, hnn (s - x)]
  rw [lintegral_graftPointMeasure_excursion hkL hTL]
  let S₁ := {r : ℝ | r ∈ Ioo 0 (s : ℝ) ∧ runMin kL r.toNNReal < kL r.toNNReal}
  let S₂ := {u : ℝ | u ∈ Ioo (0 : ℝ) (min (s : ℝ) (ζ : ℝ)) ∧
    branchHeight g s u.toNNReal < g u.toNNReal}
  have hmeas1 : MeasurableSet S₁ := measurableSet_Ioo.inter (measurableSet_runMin_lt hkL)
  have hmeas2 : MeasurableSet S₂ := measurableSet_Ioo.inter (measurableSet_branchHeight_lt g s)
  rw [← lintegral_indicator hmeas1, ← lintegral_indicator hmeas2]
  conv_lhs => rw [← lintegral_sub_left_eq_self _ (s : ℝ)]
  refine lintegral_congr fun u ↦ ?_
  have hsub_of : 0 < u → u < (s : ℝ) →
      u.toNNReal ≤ s ∧ ((s : ℝ) - u).toNNReal = s - u.toNNReal := fun hu0 hus ↦ by
    have hus' : u.toNNReal ≤ s :=
      NNReal.coe_le_coe.mp ((Real.coe_toNNReal u (le_of_lt hu0)).trans_le (le_of_lt hus))
    exact ⟨hus', NNReal.eq <| by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (le_of_lt hus)),
        NNReal.coe_sub hus', Real.coe_toNNReal _ (le_of_lt hu0)]⟩
  by_cases hu : u ∈ S₂
  · have hus : u < (s : ℝ) := lt_of_lt_of_le hu.1.2 (min_le_left _ _)
    obtain ⟨hus', hsub⟩ := hsub_of hu.1.1 hus
    have hmem : (s : ℝ) - u ∈ S₁ := by
      refine ⟨⟨sub_pos.mpr hus, sub_lt_self _ hu.1.1⟩, ?_⟩
      rw [hsub, ← branchHeight_eq_runMin_sub g hus']
      simpa [kL, tsub_tsub_cancel_of_le hus'] using hu.2
    simp only [indicator_of_mem hu, indicator_of_mem hmem, hsub,
      ← branchHeight_eq_runMin_sub g hus', kL, tsub_tsub_cancel_of_le hus']
  · have hnot : (s : ℝ) - u ∉ S₁ := by
      rintro ⟨⟨h1, h2⟩, hlt⟩
      have hu0 : 0 < u := by linarith
      have hus : u < (s : ℝ) := by linarith
      obtain ⟨hus', hsub⟩ := hsub_of hu0 hus
      rw [hsub, ← branchHeight_eq_runMin_sub g hus'] at hlt
      have hlt' : branchHeight g s u.toNNReal < g u.toNNReal := by
        simpa [kL, tsub_tsub_cancel_of_le hus'] using hlt
      have huζ : u < (ζ : ℝ) := by
        by_contra hge
        have hge' : ζ ≤ u.toNNReal :=
          NNReal.coe_le_coe.mp ((not_lt.mp hge).trans_eq (Real.coe_toNNReal u (le_of_lt hu0)).symm)
        linarith [hζ _ hge', branchHeight_nonneg hnn s u.toNNReal]
      exact hu ⟨⟨hu0, lt_min hus huζ⟩, hlt'⟩
    rw [indicator_of_notMem hu, indicator_of_notMem hnot]

/-- Integral of `(height, excursion value)` against `graftPointMeasure` of the future path
`r ↦ g (s + r)`: it equals the integral over `{u ∈ (s, ζ) | branchHeight g s u < g u}`. -/
theorem lintegral_graftPointMeasure_future {g : C(ℝ≥0, ℝ)} {ζ s : ℝ≥0}
    (hnn : ∀ u : ℝ≥0, 0 ≤ g u) (hζ : ∀ u : ℝ≥0, ζ ≤ u → g u = 0) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
        (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
        ∂graftPointMeasure (fun r ↦ g (s + r)) =
      ∫⁻ u in {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ branchHeight g s u.toNNReal < g u.toNNReal},
        G (branchHeight g s u.toNNReal, g u.toNNReal - branchHeight g s u.toNNReal) := by
  let kR : ℝ≥0 → ℝ := fun r ↦ g (s + r)
  have hkR : Continuous kR := continuous_future g s
  have hTR : ∀ r, ζ - s ≤ r → kR r = runMin kR r := fun r hr ↦
    eq_runMin_of_forall_le fun x _ ↦ by
      have hz : g (s + r) = 0 := hζ (s + r) <| by
        rcases le_total s ζ with hs | hs
        · exact (add_tsub_cancel_of_le hs) ▸ add_le_add_right hr s
        · exact hs.trans le_self_add
      change g (s + r) ≤ g (s + x)
      rw [hz]
      exact hnn (s + x)
  rw [lintegral_graftPointMeasure_excursion hkR hTR]
  let S₁ := {r : ℝ | r ∈ Ioo 0 ((ζ - s : ℝ≥0) : ℝ) ∧ runMin kR r.toNNReal < kR r.toNNReal}
  let S₂ := {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ branchHeight g s u.toNNReal < g u.toNNReal}
  have hmeas1 : MeasurableSet S₁ := measurableSet_Ioo.inter (measurableSet_runMin_lt hkR)
  have hmeas2 : MeasurableSet S₂ := measurableSet_Ioo.inter (measurableSet_branchHeight_lt g s)
  rw [← lintegral_indicator hmeas1, ← lintegral_indicator hmeas2]
  conv_rhs => rw [← lintegral_add_left_eq_self _ (s : ℝ)]
  refine lintegral_congr fun r ↦ ?_
  have hIoo : r ∈ Ioo 0 ((ζ - s : ℝ≥0) : ℝ) ↔ (s : ℝ) + r ∈ Ioo (s : ℝ) (ζ : ℝ) := by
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
  by_cases hr : r ∈ S₁
  · have hadd : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg hr.1.1.le, Real.toNNReal_coe]
    have hmem : (s : ℝ) + r ∈ S₂ := by
      refine ⟨hIoo.mp hr.1, ?_⟩
      rw [hadd, branchHeight_eq_runMin_add g le_self_add, add_tsub_cancel_left]
      exact hr.2
    simp only [indicator_of_mem hr, indicator_of_mem hmem, hadd,
      branchHeight_eq_runMin_add g le_self_add, add_tsub_cancel_left, kR]
  · have hnot : (s : ℝ) + r ∉ S₂ := by
      rintro ⟨h2, hlt⟩
      have h1 := hIoo.mpr h2
      rw [Real.toNNReal_add s.coe_nonneg h1.1.le, Real.toNNReal_coe,
        branchHeight_eq_runMin_add g le_self_add, add_tsub_cancel_left] at hlt
      exact hr ⟨h1, hlt⟩
    rw [indicator_of_notMem hr, indicator_of_notMem hnot]

/-- **Spine-plus-grafts decomposition of the Lebesgue integral** (Duquesne–Le Gall 2005, §4.2,
(31)): for a continuous nonnegative height path `g` with `g 0 = 0` and `g = 0` on `[ζ, ∞)`, the
integral of `G (branchHeight g s u, g u - branchHeight g s u)` over `(0, ζ)` decomposes into the
integral over the ancestral spine `{u ∈ (0, ζ) | g u = branchHeight g s u}` plus the sum over the
grafted excursions in `markedGrafts g s`. -/
theorem lintegral_branchHeight_eq {g : C(ℝ≥0, ℝ)} {ζ s : ℝ≥0} (hg0 : g 0 = 0)
    (hnn : ∀ u : ℝ≥0, 0 ≤ g u) (hζ : ∀ u : ℝ≥0, ζ ≤ u → g u = 0) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo 0 (ζ : ℝ), G (branchHeight g s u.toNNReal,
        g u.toNNReal - branchHeight g s u.toNNReal) =
      (∫⁻ u in {u : ℝ | u ∈ Ioo 0 (ζ : ℝ) ∧ g u.toNNReal = branchHeight g s u.toNNReal},
          G (g u.toNNReal, 0)) +
        ∫⁻ p : ℝ × C(ℝ≥0, ℝ),
          (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < p.2 v.toNNReal}, G (p.1, p.2 v.toNNReal) ∂volume)
          ∂markedGrafts g s := by
  rw [lintegral_markedGrafts,
    lintegral_graftPointMeasure_past hg0 hnn hζ, lintegral_graftPointMeasure_future hnn hζ]
  let A := {u : ℝ | u ∈ Ioo 0 (ζ : ℝ) ∧ g u.toNNReal = branchHeight g s u.toNNReal}
  let B := {u : ℝ | u ∈ Ioo (0 : ℝ) (min (s : ℝ) (ζ : ℝ)) ∧
    branchHeight g s u.toNNReal < g u.toNNReal}
  let C := {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ branchHeight g s u.toNNReal < g u.toNNReal}
  have hltMeas := measurableSet_branchHeight_lt g s
  have hmeasB : MeasurableSet B := measurableSet_Ioo.inter hltMeas
  have hmeasC : MeasurableSet C := measurableSet_Ioo.inter hltMeas
  have hdisjBC : Disjoint B C := Set.disjoint_left.mpr fun u hB hC ↦ by
    linarith [lt_of_lt_of_le hB.1.2 (min_le_left _ _), hC.1.1]
  have hdisjA : Disjoint A (B ∪ C) := Set.disjoint_left.mpr fun u hA hBC ↦ by
    rcases hBC with hB | hC
    · linarith [hA.2, hB.2]
    · linarith [hA.2, hC.2]
  have hunion : Ioo 0 (ζ : ℝ) = A ∪ (B ∪ C) := by
    ext u
    simp only [mem_union, A, B, C, mem_ofPred_eq, mem_Ioo]
    constructor
    · intro ⟨hu0, huζ⟩
      rcases lt_or_eq_of_le (branchHeight_le_right g s u.toNNReal) with hlt | heq
      · right
        rcases lt_trichotomy u (s : ℝ) with hus | rfl | hsu
        · exact Or.inl ⟨⟨hu0, lt_min hus huζ⟩, hlt⟩
        · simp [Real.toNNReal_coe] at hlt
        · exact Or.inr ⟨⟨hsu, huζ⟩, hlt⟩
      · exact Or.inl ⟨⟨hu0, huζ⟩, heq.symm⟩
    · rintro (⟨h, _⟩ | ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩)
      · exact h
      · exact ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩
      · exact ⟨lt_of_le_of_lt s.coe_nonneg h1, h2⟩
  have hAeq :
      (∫⁻ u in A, G (branchHeight g s u.toNNReal,
          g u.toNNReal - branchHeight g s u.toNNReal)) =
        ∫⁻ u in A, G (g u.toNNReal, 0) :=
    setLIntegral_congr_fun (measurableSet_Ioo.inter
      (isClosed_eq (g.continuous.comp continuous_real_toNNReal)
        ((continuous_branchHeight_right g s).comp continuous_real_toNNReal)).measurableSet)
      fun _ hu ↦ by simp [hu.2]
  conv_lhs => rw [hunion]
  rw [lintegral_union (hmeasB.union hmeasC) hdisjA, lintegral_union hmeasC hdisjBC, hAeq]

end TauCeti.LevyTree
