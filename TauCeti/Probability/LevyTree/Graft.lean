/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.RunningMin
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Order.Compact

/-!
# Excursion grafts along an ancestral line

For a continuous height path `g : C(ℝ≥0, ℝ)` coding a real tree, the branch height between two
times `s` and `u` is `branchHeight g s u = inf_{[s ∧ u, s ∨ u]} g`. Fixing a marked time `s`, the
past and future paths `r ↦ g (s - r)` and `r ↦ g (s + r)` decompose the complement of the ancestral
line (the spine `{u | g u = branchHeight g s u}`) into their excursions above their running minima
(`TauCeti.runMin`, `TauCeti.IsExcursionInterval`, `TauCeti.excursionAbove`, and
`TauCeti.graftPointMeasure` in `TauCeti.Probability.Process.RunningMin`).

Following Duquesne–Le Gall (*Probabilistic and fractal aspects of Lévy trees*, Probab. Theory
Relat. Fields 131 (2005), §4.2, (31)), we define the combined graft measure `markedGrafts` at a
mark `s` and prove `lintegral_branchHeight_eq`: the Lebesgue integral of any nonnegative function of
`(branchHeight g s u, g u - branchHeight g s u)` over `(0, ζ)` splits into the spine integral plus
the sum over all grafted excursions.

## Main definitions and results

* `TauCeti.LevyTree.branchHeight`: `inf_{[s ∧ u, s ∨ u]} g`, the height of the branch point.
* `TauCeti.LevyTree.markedGrafts`, `TauCeti.LevyTree.lintegral_markedGrafts`: the sum of
  `TauCeti.graftPointMeasure` for the past and future paths, and its integration identity.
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
  ⨅ r : Icc (min s u) (max s u), g r.val

/-- Defining equation for `branchHeight`. -/
theorem branchHeight_def (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u = ⨅ r : Icc (min s u) (max s u), g r.val := by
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
  rw [branchHeight_def, branchHeight_def, min_comm, max_comm]

/-- `branchHeight g s s = g s`. -/
@[simp]
theorem branchHeight_self (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    branchHeight g s s = g s := by
  rw [branchHeight_def]
  let : Unique (Icc (min s s) (max s s)) :=
    { default := ⟨s, by simp⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (le_antisymm (by simpa using hx.2) (by simpa using hx.1)) }
  exact ciInf_unique

private lemma iInf_Icc_eq_runMin {g : C(ℝ≥0, ℝ)} {a b t : ℝ≥0} (hab : a ≤ b)
    {φ ψ : ℝ≥0 → ℝ≥0} (hφ_cont : Continuous φ)
    (hφ : ∀ r ≤ t, φ r ∈ Icc a b) (hψ : ∀ r ∈ Icc a b, ψ r ≤ t ∧ φ (ψ r) = r) :
    (⨅ r : Icc a b, g r.val) = runMin (fun r ↦ g (φ r)) t := by
  rw [runMin_def]
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have hb1 : BddBelow (range fun r : Icc a b ↦ g r.val) :=
    image_eq_range g (Icc a b) ▸ (isCompact_Icc.image g.continuous).bddBelow
  have hb2 : BddBelow (range fun r : Iic t ↦ g (φ r.val)) :=
    bddBelow_range_Iic_of_continuous (g.continuous.comp hφ_cont) t
  refine le_antisymm (le_ciInf fun r ↦ ciInf_le hb1 ⟨φ r.val, hφ r.val r.property⟩)
    (le_ciInf fun r ↦ ?_)
  obtain ⟨hmem, hinv⟩ := hψ r.val r.property
  simpa [hinv] using ciInf_le hb2 ⟨ψ r.val, hmem⟩

/-- `c ≤ branchHeight g s u` if and only if `c ≤ g r` for all `r ∈ [min s u, max s u]`. -/
theorem le_branchHeight_iff (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) {c : ℝ} :
    c ≤ branchHeight g s u ↔ ∀ r ∈ Icc (min s u) (max s u), c ≤ g r := by
  rw [branchHeight_def]
  have : Nonempty (Icc (min s u) (max s u)) := ⟨⟨min s u, le_rfl, min_le_max⟩⟩
  have hbdd : BddBelow (range fun r : Icc (min s u) (max s u) ↦ g r.val) :=
    image_eq_range g (Icc (min s u) (max s u)) ▸ (isCompact_Icc.image g.continuous).bddBelow
  exact ⟨fun hc r hr ↦ hc.trans (ciInf_le hbdd ⟨r, hr⟩),
    fun hc ↦ le_ciInf fun r ↦ hc r.val r.property⟩

/-- If `g` is everywhere nonnegative, then `branchHeight g s u ≥ 0`. -/
theorem branchHeight_nonneg {g : C(ℝ≥0, ℝ)} (hnn : ∀ u, 0 ≤ g u) (s u : ℝ≥0) :
    0 ≤ branchHeight g s u :=
  (le_branchHeight_iff g s u).mpr fun r _ ↦ hnn r

/-- For `u ≤ s`, `branchHeight g s u` equals the running minimum of the past path `r ↦ g (s - r)`
at time `s - u`. -/
theorem branchHeight_eq_runMin_sub (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hus : u ≤ s) :
    branchHeight g s u = runMin (fun r ↦ g (s - r)) (s - u) := by
  rw [branchHeight_def, min_eq_right hus, max_eq_left hus]
  exact iInf_Icc_eq_runMin hus (continuous_const.sub continuous_id)
    (fun r hr ↦ ⟨le_tsub_of_add_le_left
      (by rw [add_comm]; exact add_le_of_le_tsub_left_of_le hus hr), tsub_le_self⟩)
    (fun r hr ↦ ⟨tsub_le_tsub_left hr.1 s, tsub_tsub_cancel_of_le hr.2⟩)

/-- For `s ≤ u`, `branchHeight g s u` equals the running minimum of the future path `r ↦ g (s + r)`
at time `u - s`. -/
theorem branchHeight_eq_runMin_add (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hsu : s ≤ u) :
    branchHeight g s u = runMin (fun r ↦ g (s + r)) (u - s) := by
  rw [branchHeight_def, min_eq_left hsu, max_eq_right hsu]
  exact iInf_Icc_eq_runMin hsu (continuous_const.add continuous_id)
    (fun r hr ↦ ⟨le_self_add, add_le_of_le_tsub_left_of_le hsu hr⟩)
    (fun r hr ↦ ⟨tsub_le_tsub_right hr.2 s, add_tsub_cancel_of_le hr.1⟩)

/-- `branchHeight g s u ≤ g u`. -/
theorem branchHeight_le_right (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u ≤ g u := by
  rcases le_total u s with hus | hsu
  · rw [branchHeight_eq_runMin_sub g hus]
    simpa [tsub_tsub_cancel_of_le hus] using runMin_le_self (continuous_past g s) (s - u)
  · rw [branchHeight_eq_runMin_add g hsu]
    simpa [add_tsub_cancel_of_le hsu] using runMin_le_self (continuous_future g s) (u - s)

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
    eq_runMin_of_eq_zero (fun _ ↦ hnn _) (by simp [tsub_eq_zero_of_le hr, hg0])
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
    eq_runMin_of_eq_zero (fun _ ↦ hnn _) <| hζ (s + r) (by
      rcases le_total s ζ with hs | hs
      · exact (add_tsub_cancel_of_le hs) ▸ add_le_add_right hr s
      · exact hs.trans le_self_add)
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
