/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Excursion grafts along an ancestral line

For a continuous height path `g : C(ℝ≥0, ℝ)` coding a real tree, the branch height between two
times `s` and `u` is `branchHeight g s u = inf_{[s ∧ u, s ∨ u]} g`. Fixing a marked time `s`, the
past and future paths `r ↦ g (s - r)` and `r ↦ g (s + r)` decompose the complement of the ancestral
line (the spine `{u | g u = branchHeight g s u}`) into their excursions above their running minima.

Following Duquesne–Le Gall (*Probabilistic and fractal aspects of Lévy trees*, Probab. Theory
Relat. Fields 131 (2005), §4.2, (31)), we define the running minimum `runMin`, excursion intervals
`IsExcursionInterval`, normalized excursions `excursionAbove`, the point measure
`graftPointMeasure` of excursions, and the combined graft measure `markedGrafts` at a mark `s`.
We then prove `lintegral_branchHeight_eq`: the Lebesgue integral of any nonnegative function of
`(branchHeight g s u, g u - branchHeight g s u)` over `(0, ζ)` splits into the spine integral plus
the sum over all grafted excursions.

## Main definitions and results

* `TauCeti.LevyTree.branchHeight`: `inf_{[s ∧ u, s ∨ u]} g`, the height of the branch point.
* `TauCeti.LevyTree.runMin`: `inf_{[0, t]} k`, the running minimum of a path `k : ℝ≥0 → ℝ`.
* `TauCeti.LevyTree.IsExcursionInterval`: excursion intervals `(a, b)` of `k` above `runMin k`.
* `TauCeti.LevyTree.excursionAbove`: the shifted excursion path `v ↦ k ((a + v) ∧ b) - k a`.
* `TauCeti.LevyTree.graftPointMeasure`: the point measure `∑ δ_{(k a, excursionAbove k a b)}`.
* `TauCeti.LevyTree.markedGrafts`: the sum of `graftPointMeasure` for the past and future paths.
* `TauCeti.LevyTree.iUnion_isExcursionInterval`: excursion intervals partition `{runMin k < k}`.
* `TauCeti.LevyTree.lintegral_graftPointMeasure_excursion`: integral identity for a single path.
* `TauCeti.LevyTree.lintegral_branchHeight_eq`: the spine-plus-grafts decomposition of `(0, ζ)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TauCeti.LevyTree

/-! ### Running minimum and branch height -/

/-- The height `inf_{[s ∧ u, s ∨ u]} g` of the branch point of `s` and `u` in the tree coded
by `g`. -/
def branchHeight (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) : ℝ :=
  ⨅ r : Icc (min s u) (max s u), g r.val

/-- Defining equation for `branchHeight`. -/
theorem branchHeight_def (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u = ⨅ r : Icc (min s u) (max s u), g r.val := by
  rfl

/-- The running minimum `inf_{[0, t]} k` of a path `k : ℝ≥0 → ℝ`. -/
def runMin (k : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ⨅ r : Iic t, k r.val

/-- Defining equation for `runMin`. -/
theorem runMin_def (k : ℝ≥0 → ℝ) (t : ℝ≥0) :
    runMin k t = ⨅ r : Iic t, k r.val := by
  rfl

/-- For a continuous path `k`, the values of `k` on `[0, t]` are bounded below. -/
theorem bddBelow_range_comp_Iic {k : ℝ≥0 → ℝ} (hk : Continuous k) (t : ℝ≥0) :
    BddBelow (range fun r : Iic t ↦ k r.val) := by
  have hIic : Iic t = Icc 0 t := by ext x; simp
  have hcomp : IsCompact (k '' Iic t) := (hIic ▸ isCompact_Icc).image hk
  refine hcomp.bddBelow.mono ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨r.val, r.property, rfl⟩

/-- `runMin k t ≤ k r` for every `r ≤ t` when `k` is continuous. -/
theorem runMin_le {k : ℝ≥0 → ℝ} (hk : Continuous k) {r t : ℝ≥0} (hrt : r ≤ t) :
    runMin k t ≤ k r :=
  ciInf_le (bddBelow_range_comp_Iic hk t) ⟨r, hrt⟩

/-- `runMin k t ≤ k t` for a continuous path `k`. -/
theorem runMin_le_self {k : ℝ≥0 → ℝ} (hk : Continuous k) (t : ℝ≥0) :
    runMin k t ≤ k t :=
  runMin_le hk le_rfl

/-- Every lower bound on `k` on `[0, t]` is a lower bound on `runMin k t`. -/
theorem le_runMin {k : ℝ≥0 → ℝ} {t : ℝ≥0} {c : ℝ} (hc : ∀ r ≤ t, c ≤ k r) :
    c ≤ runMin k t :=
  le_ciInf fun r ↦ hc r.val r.property

/-- A continuous path attains its running minimum on `[0, t]`. -/
theorem exists_eq_runMin {k : ℝ≥0 → ℝ} (hk : Continuous k) (t : ℝ≥0) :
    ∃ r ≤ t, k r = runMin k t := by
  have hIic : Iic t = Icc 0 t := by ext x; simp
  obtain ⟨r, hr, hmin⟩ :=
    (hIic ▸ isCompact_Icc).exists_isMinOn ⟨0, by simp⟩ hk.continuousOn
  refine ⟨r, hr, le_antisymm ?_ (runMin_le hk hr)⟩
  exact le_runMin fun x hx ↦ hmin hx

/-- `runMin k 0 = k 0`. -/
theorem runMin_zero (k : ℝ≥0 → ℝ) : runMin k 0 = k 0 := by
  rw [runMin_def]
  let : Unique (Iic (0 : ℝ≥0)) :=
    { default := ⟨0, le_rfl⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (le_antisymm hx bot_le) }
  exact ciInf_unique

/-- The running minimum of a continuous path is antitone. -/
theorem antitone_runMin {k : ℝ≥0 → ℝ} (hk : Continuous k) : Antitone (runMin k) :=
  fun _ _ hst ↦ le_runMin fun _ hr ↦ runMin_le hk (hr.trans hst)

/-- The running minimum of a continuous path is continuous. -/
theorem continuous_runMin {k : ℝ≥0 → ℝ} (hk : Continuous k) : Continuous (runMin k) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hk t (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle : ∀ a b : ℝ≥0, dist a t < δ → dist b t < δ → runMin k a - runMin k b < ε := by
    intro a b ha hb
    obtain ⟨r, hr, hkr⟩ := exists_eq_runMin hk b
    by_cases hra : r ≤ a
    · linarith [runMin_le hk hra, hkr]
    · have har : a < r := not_le.mp hra
      have hrt : dist r t < δ := by
        rw [NNReal.dist_eq] at ha hb ⊢
        rw [abs_lt] at ha hb ⊢
        have har' : (a : ℝ) < (r : ℝ) := har
        have hrb' : (r : ℝ) ≤ (b : ℝ) := hr
        constructor <;> linarith
      have hka := hball a ha
      have hkr' := hball r hrt
      rw [Real.dist_eq, abs_lt] at hka hkr'
      linarith [runMin_le_self hk a]
  rcases le_total t' t with h | h
  · exact ⟨by linarith [antitone_runMin hk h], hle t' t ht' (by simpa using hδ)⟩
  · exact ⟨by linarith [hle t t' (by simpa using hδ) ht'], by linarith [antitone_runMin hk h]⟩

/-- `branchHeight g s u` is symmetric in `s` and `u`. -/
theorem branchHeight_symm (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u = branchHeight g u s := by
  rw [branchHeight_def, branchHeight_def, min_comm, max_comm]

/-- `branchHeight g s s = g s`. -/
theorem branchHeight_self (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    branchHeight g s s = g s := by
  rw [branchHeight_def]
  let : Unique (Icc (min s s) (max s s)) :=
    { default := ⟨s, by simp⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (le_antisymm (by simpa using hx.2) (by simpa using hx.1)) }
  exact ciInf_unique

/-- For `u ≤ s`, `branchHeight g s u` equals the running minimum of the past path `r ↦ g (s - r)`
at time `s - u`. -/
theorem branchHeight_eq_runMin_sub (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hus : u ≤ s) :
    branchHeight g s u = runMin (fun r ↦ g (s - r)) (s - u) := by
  rw [branchHeight_def, runMin_def]
  have hmin : min s u = u := min_eq_right hus
  have hmax : max s u = s := max_eq_left hus
  have hcont : Continuous (fun r : ℝ≥0 ↦ g (s - r)) :=
    g.continuous.comp (continuous_const.sub continuous_id)
  have : Nonempty (Icc (min s u) (max s u)) := ⟨⟨min s u, le_rfl, min_le_max⟩⟩
  have hb1 : BddBelow (range fun r : Icc (min s u) (max s u) ↦ g r.val) := by
    refine ((isCompact_Icc (a := min s u) (b := max s u)).image g.continuous).bddBelow.mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r.val, r.property, rfl⟩
  have hb2 : BddBelow (range fun r : Iic (s - u) ↦ g (s - r.val)) :=
    bddBelow_range_comp_Iic hcont (s - u)
  refine le_antisymm (le_ciInf fun r ↦ ?_) (le_ciInf fun r ↦ ?_)
  · have hmem : s - r.val ∈ Icc (min s u) (max s u) := by
      rw [hmin, hmax]
      exact ⟨le_tsub_of_add_le_left
        (by rw [add_comm]; exact add_le_of_le_tsub_left_of_le hus r.property), tsub_le_self⟩
    exact ciInf_le hb1 ⟨s - r.val, hmem⟩
  · have hru : u ≤ r.val := hmin.symm.trans_le r.property.1
    have hrs : r.val ≤ s := r.property.2.trans_eq hmax
    have hmem : s - r.val ∈ Iic (s - u) := tsub_le_tsub_left hru s
    have hsub : s - (s - r.val) = r.val := tsub_tsub_cancel_of_le hrs
    simpa [hsub] using ciInf_le hb2 ⟨s - r.val, hmem⟩

/-- For `s ≤ u`, `branchHeight g s u` equals the running minimum of the future path `r ↦ g (s + r)`
at time `u - s`. -/
theorem branchHeight_eq_runMin_add (g : C(ℝ≥0, ℝ)) {s u : ℝ≥0} (hsu : s ≤ u) :
    branchHeight g s u = runMin (fun r ↦ g (s + r)) (u - s) := by
  rw [branchHeight_def, runMin_def]
  have hmin : min s u = s := min_eq_left hsu
  have hmax : max s u = u := max_eq_right hsu
  have hcont : Continuous (fun r : ℝ≥0 ↦ g (s + r)) :=
    g.continuous.comp (continuous_const.add continuous_id)
  have : Nonempty (Icc (min s u) (max s u)) := ⟨⟨min s u, le_rfl, min_le_max⟩⟩
  have hb1 : BddBelow (range fun r : Icc (min s u) (max s u) ↦ g r.val) := by
    refine ((isCompact_Icc (a := min s u) (b := max s u)).image g.continuous).bddBelow.mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r.val, r.property, rfl⟩
  have hb2 : BddBelow (range fun r : Iic (u - s) ↦ g (s + r.val)) :=
    bddBelow_range_comp_Iic hcont (u - s)
  refine le_antisymm (le_ciInf fun r ↦ ?_) (le_ciInf fun r ↦ ?_)
  · have hmem : s + r.val ∈ Icc (min s u) (max s u) := by
      rw [hmin, hmax]
      exact ⟨le_self_add, add_le_of_le_tsub_left_of_le hsu r.property⟩
    exact ciInf_le hb1 ⟨s + r.val, hmem⟩
  · have hsr : s ≤ r.val := hmin.symm.trans_le r.property.1
    have hru : r.val ≤ u := r.property.2.trans_eq hmax
    have hmem : r.val - s ∈ Iic (u - s) := tsub_le_tsub_right hru s
    have hadd : s + (r.val - s) = r.val := add_tsub_cancel_of_le hsr
    simpa [hadd] using ciInf_le hb2 ⟨r.val - s, hmem⟩

/-- `branchHeight g s u ≤ g u`. -/
theorem branchHeight_le_right (g : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    branchHeight g s u ≤ g u := by
  rcases le_total u s with hus | hsu
  · rw [branchHeight_eq_runMin_sub g hus]
    have hcont : Continuous (fun r : ℝ≥0 ↦ g (s - r)) :=
      g.continuous.comp (continuous_const.sub continuous_id)
    simpa [tsub_tsub_cancel_of_le hus] using runMin_le_self hcont (s - u)
  · rw [branchHeight_eq_runMin_add g hsu]
    have hcont : Continuous (fun r : ℝ≥0 ↦ g (s + r)) :=
      g.continuous.comp (continuous_const.add continuous_id)
    simpa [add_tsub_cancel_of_le hsu] using runMin_le_self hcont (u - s)

/-- `u ↦ branchHeight g s u` is continuous. -/
theorem continuous_branchHeight_right (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Continuous (branchHeight g s) := by
  have h1 : Continuous (fun u : ℝ≥0 ↦ runMin (fun r ↦ g (s - r)) (s - u)) :=
    (continuous_runMin (g.continuous.comp (continuous_const.sub continuous_id))).comp
      (continuous_const.sub continuous_id)
  have h2 : Continuous (fun u : ℝ≥0 ↦ runMin (fun r ↦ g (s + r)) (u - s)) :=
    (continuous_runMin (g.continuous.comp (continuous_const.add continuous_id))).comp
      (continuous_id.sub continuous_const)
  have heq : branchHeight g s = fun u ↦
      if u ≤ s then runMin (fun r ↦ g (s - r)) (s - u)
      else runMin (fun r ↦ g (s + r)) (u - s) := by
    ext u
    split_ifs with h
    · exact branchHeight_eq_runMin_sub g h
    · exact branchHeight_eq_runMin_add g (le_of_not_ge h)
  rw [heq]
  exact Continuous.if_le h1 h2 continuous_id continuous_const fun u hu ↦ by
    simp [hu, runMin_zero]

/-! ### Excursion intervals and excursions above the running minimum -/

/-- `(a, b)` is an excursion interval of `k` above its running minimum. -/
def IsExcursionInterval (k : ℝ≥0 → ℝ) (a b : ℝ≥0) : Prop :=
  a < b ∧ k a = runMin k a ∧ k b = runMin k b ∧ ∀ u : ℝ≥0, a < u → u < b → runMin k u < k u

/-- Defining equivalence for `IsExcursionInterval`. -/
theorem isExcursionInterval_iff (k : ℝ≥0 → ℝ) (a b : ℝ≥0) :
    IsExcursionInterval k a b ↔
      a < b ∧ k a = runMin k a ∧ k b = runMin k b ∧
        ∀ u : ℝ≥0, a < u → u < b → runMin k u < k u := by
  rfl

/-- On an excursion interval `[a, b]` of a continuous path `k`, the running minimum is constant
and equal to `k a`. -/
theorem IsExcursionInterval.runMin_eq {k : ℝ≥0 → ℝ} (hk : Continuous k) {a b : ℝ≥0}
    (h : IsExcursionInterval k a b) {u : ℝ≥0} (hau : a ≤ u) (hub : u ≤ b) :
    runMin k u = k a := by
  have hlt : ∀ v, a ≤ v → v < b → runMin k v = k a := by
    intro v hav hvb
    refine le_antisymm (h.2.1 ▸ antitone_runMin hk hav) ?_
    by_contra hcontr
    push Not at hcontr
    obtain ⟨r, hrv, hkr⟩ := exists_eq_runMin hk v
    have har : a < r := by
      by_contra hra
      have hle : runMin k a ≤ k r := runMin_le hk (not_lt.mp hra)
      linarith [h.2.1]
    have hrb : r < b := lt_of_le_of_lt hrv hvb
    have hstrict := h.2.2.2 r har hrb
    linarith [antitone_runMin hk hrv, hkr]
  rcases lt_or_eq_of_le hub with hlt' | rfl
  · exact hlt u hau hlt'
  · have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, h.1⟩
    have htend : Tendsto (runMin k) (𝓝[<] u) (𝓝 (runMin k u)) :=
      (continuous_runMin hk).continuousAt.mono_left nhdsWithin_le_nhds
    have hev : (fun v ↦ runMin k v) =ᶠ[𝓝[<] u] fun _ ↦ k a := by
      filter_upwards [Ioo_mem_nhdsLT h.1] with v hv
      exact hlt v (le_of_lt hv.1) hv.2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

/-- At the right endpoint of an excursion interval of a continuous path, `k b = k a`. -/
theorem IsExcursionInterval.apply_right {k : ℝ≥0 → ℝ} (hk : Continuous k) {a b : ℝ≥0}
    (h : IsExcursionInterval k a b) : k b = k a :=
  h.2.2.1.trans (h.runMin_eq hk (le_of_lt h.1) le_rfl)

/-- Two distinct excursion intervals of `k` have disjoint open interiors. -/
theorem IsExcursionInterval.disjoint {k : ℝ≥0 → ℝ} {a b a' b' : ℝ≥0}
    (h : IsExcursionInterval k a b) (h' : IsExcursionInterval k a' b')
    (hne : (a, b) ≠ (a', b')) :
    Disjoint (Ioo (a : ℝ) (b : ℝ)) (Ioo (a' : ℝ) (b' : ℝ)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hab' : a < b' := by exact_mod_cast hx.1.trans hx'.2
  have ha'b : a' < b := by exact_mod_cast hx'.1.trans hx.2
  have ha : a = a' := by
    rcases lt_trichotomy a a' with hlt | heq | hgt
    · exact absurd h'.2.1 (ne_of_gt (h.2.2.2 a' hlt ha'b))
    · exact heq
    · exact absurd h.2.1 (ne_of_gt (h'.2.2.2 a hgt hab'))
  have hb : b = b' := by
    rcases lt_trichotomy b b' with hlt | heq | hgt
    · exact absurd h.2.2.1 (ne_of_gt (h'.2.2.2 b (ha ▸ h.1) hlt))
    · exact heq
    · exact absurd h'.2.2.1 (ne_of_gt (h.2.2.2 b' (ha ▸ h'.1) hgt))
  exact hne (Prod.ext ha hb)

/-- The set of excursion intervals of any path `k : ℝ≥0 → ℝ` is countable. -/
theorem countable_isExcursionInterval (k : ℝ≥0 → ℝ) :
    Countable {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} := by
  choose q hq using fun p : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} ↦
    exists_rat_btwn (show (p.val.1 : ℝ) < (p.val.2 : ℝ) from p.property.1)
  refine Function.Injective.countable (f := q) fun p₁ p₂ hqeq ↦ ?_
  by_contra hne
  have hdisj := p₁.property.disjoint p₂.property (fun h ↦ hne (Subtype.ext h))
  exact Set.disjoint_left.mp hdisj (hq p₁) (hqeq ▸ hq p₂)

/-- Every point where `runMin k u < k u` lies in an excursion interval `(a, b)` with `b ≤ T`,
provided `k` is continuous and coincides with `runMin k` on `[T, ∞)`. -/
theorem exists_isExcursionInterval_of_lt {k : ℝ≥0 → ℝ} (hk : Continuous k)
    {T : ℝ≥0} (hT : ∀ u, T ≤ u → k u = runMin k u) {u : ℝ≥0} (hu : runMin k u < k u) :
    ∃ a b : ℝ≥0, IsExcursionInterval k a b ∧ u ∈ Ioo a b ∧ b ≤ T := by
  have hclosed : IsClosed {r : ℝ≥0 | k r = runMin k r} :=
    isClosed_eq hk (continuous_runMin hk)
  let S₁ : Set ℝ≥0 := {r | r ≤ u ∧ k r = runMin k r}
  let S₂ : Set ℝ≥0 := {r | u ≤ r ∧ k r = runMin k r}
  have hS₁_ne : S₁.Nonempty := ⟨0, bot_le, (runMin_zero k).symm⟩
  have hS₁_bdd : BddAbove S₁ := ⟨u, fun _ hr ↦ hr.1⟩
  have huT : u < T := by
    by_contra h
    exact absurd (hT u (not_lt.mp h)) (ne_of_gt hu)
  have hS₂_ne : S₂.Nonempty := ⟨T, le_of_lt huT, hT T le_rfl⟩
  have hS₂_bdd : BddBelow S₂ := ⟨u, fun _ hr ↦ hr.1⟩
  let a : ℝ≥0 := sSup S₁
  let b : ℝ≥0 := sInf S₂
  have ha_mem : a ∈ S₁ := (isClosed_Iic.inter hclosed).csSup_mem hS₁_ne hS₁_bdd
  have hb_mem : b ∈ S₂ := (isClosed_Ici.inter hclosed).csInf_mem hS₂_ne hS₂_bdd
  have hau : a < u := lt_of_le_of_ne ha_mem.1 fun h ↦ absurd (h ▸ ha_mem.2) (ne_of_gt hu)
  have hub : u < b := lt_of_le_of_ne hb_mem.1 fun h ↦ absurd (h.symm ▸ hb_mem.2) (ne_of_gt hu)
  have hbT : b ≤ T := csInf_le hS₂_bdd ⟨le_of_lt huT, hT T le_rfl⟩
  refine ⟨a, b, ⟨hau.trans hub, ha_mem.2, hb_mem.2, fun w haw hwb ↦ ?_⟩, ⟨hau, hub⟩, hbT⟩
  refine lt_of_le_of_ne (runMin_le_self hk w) fun hEq ↦ ?_
  rcases le_total w u with hwu | huw
  · exact not_lt_of_ge (le_csSup hS₁_bdd ⟨hwu, hEq.symm⟩) haw
  · exact not_lt_of_ge (csInf_le hS₂_bdd ⟨huw, hEq.symm⟩) hwb

/-- Every excursion interval `(a, b)` of `k` satisfies `b ≤ T` when `k = runMin k` on `[T, ∞)`. -/
theorem IsExcursionInterval.right_le {k : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hT : ∀ u, T ≤ u → k u = runMin k u) {a b : ℝ≥0} (h : IsExcursionInterval k a b) :
    b ≤ T := by
  by_contra hTb
  have hlt : T < b := not_le.mp hTb
  by_cases haT : a < T
  · exact absurd (hT T le_rfl) (ne_of_gt (h.2.2.2 T haT hlt))
  · have hab : (a : ℝ) < (b : ℝ) := h.1
    have hmid_coe : (((a + b) / 2 : ℝ≥0) : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := by push_cast; rfl
    have hmid1 : a < (a + b) / 2 := by
      exact_mod_cast (by rw [hmid_coe]; linarith : (a : ℝ) < (((a + b) / 2 : ℝ≥0) : ℝ))
    have hmid2 : (a + b) / 2 < b := by
      exact_mod_cast (by rw [hmid_coe]; linarith : (((a + b) / 2 : ℝ≥0) : ℝ) < (b : ℝ))
    have hTmid : T ≤ (a + b) / 2 := (not_lt.mp haT).trans (le_of_lt hmid1)
    exact absurd (hT _ hTmid) (ne_of_gt (h.2.2.2 _ hmid1 hmid2))

/-- The open excursion intervals of a continuous path `k` with `k = runMin k` on `[T, ∞)` union
to `{r ∈ (0, T) | runMin k r < k r}`. -/
theorem iUnion_isExcursionInterval {k : ℝ≥0 → ℝ} (hk : Continuous k)
    {T : ℝ≥0} (hT : ∀ u, T ≤ u → k u = runMin k u) :
    (⋃ i : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2},
        Ioo (i.val.1 : ℝ) (i.val.2 : ℝ)) =
      {r : ℝ | r ∈ Ioo 0 (T : ℝ) ∧ runMin k r.toNNReal < k r.toNNReal} := by
  ext r
  simp only [mem_iUnion, mem_Ioo, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hi⟩, har, hrb⟩
    have hr0 : 0 < r := lt_of_le_of_lt a.coe_nonneg har
    have hrT : r < (T : ℝ) := lt_of_lt_of_le hrb (hi.right_le hT)
    have ha_lt : a < r.toNNReal := by
      exact_mod_cast (by simpa [Real.coe_toNNReal r (le_of_lt hr0)] using har :
        (a : ℝ) < r.toNNReal)
    have hr_lt : r.toNNReal < b := by
      exact_mod_cast (by simpa [Real.coe_toNNReal r (le_of_lt hr0)] using hrb :
        r.toNNReal < (b : ℝ))
    exact ⟨⟨hr0, hrT⟩, hi.2.2.2 _ ha_lt hr_lt⟩
  · rintro ⟨⟨hr0, _⟩, hlt⟩
    obtain ⟨a, b, hi, ⟨har, hrb⟩, _⟩ := exists_isExcursionInterval_of_lt hk hT hlt
    refine ⟨⟨⟨a, b⟩, hi⟩, ?_, ?_⟩
    · exact (NNReal.coe_lt_coe.mpr har).trans_eq (Real.coe_toNNReal r (le_of_lt hr0))
    · exact (Real.coe_toNNReal r (le_of_lt hr0)).symm.trans_lt (NNReal.coe_lt_coe.mpr hrb)

open Classical in
/-- The excursion `v ↦ k ((a + v) ∧ b) - k a` of `k` above its running minimum on `(a, b)`,
as a continuous path; the junk value `0` when it is not continuous (never for a continuous `k`). -/
def excursionAbove (k : ℝ≥0 → ℝ) (a b : ℝ≥0) : C(ℝ≥0, ℝ) :=
  if hk : Continuous fun v : ℝ≥0 ↦ k (min (a + v) b) - k a then
    ⟨fun v ↦ k (min (a + v) b) - k a, hk⟩
  else 0

/-- Defining equation for `excursionAbove` on a continuous path `k`. -/
theorem excursionAbove_apply_of_continuous {k : ℝ≥0 → ℝ} (hk : Continuous k) (a b v : ℝ≥0) :
    excursionAbove k a b v = k (min (a + v) b) - k a := by
  have hcont : Continuous fun v : ℝ≥0 ↦ k (min (a + v) b) - k a :=
    (hk.comp ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
  simp [excursionAbove, hcont]

/-- On an excursion interval `(a, b)` of a continuous path `k`, the excursion `excursionAbove k a b`
is strictly positive on `ℝ≥0` (read via `Real.toNNReal`) precisely on `(0, b - a)`. -/
theorem excursionAbove_pos_set {k : ℝ≥0 → ℝ} (hk : Continuous k) {a b : ℝ≥0}
    (h : IsExcursionInterval k a b) :
    {v : ℝ | 0 ≤ v ∧ 0 < excursionAbove k a b v.toNNReal} = Ioo (0 : ℝ) ((b : ℝ) - (a : ℝ)) := by
  ext v
  simp only [mem_ofPred_eq, mem_Ioo, excursionAbove_apply_of_continuous hk, sub_pos]
  constructor
  · rintro ⟨hv0, hgt⟩
    have hv_pos : 0 < v := by
      refine lt_of_le_of_ne hv0 ?_
      rintro rfl
      simp [min_eq_left (le_of_lt h.1)] at hgt
    have hv_lt : v < (b : ℝ) - (a : ℝ) := by
      by_contra hge
      have hmin : min (a + v.toNNReal) b = b := min_eq_right (by
        have : (b : ℝ) ≤ (a : ℝ) + v := by linarith
        exact_mod_cast (by simpa [Real.coe_toNNReal v hv0] using this :
          (b : ℝ) ≤ (a : ℝ) + v.toNNReal))
      rw [hmin, h.apply_right hk] at hgt
      exact lt_irrefl _ hgt
    exact ⟨hv_pos, hv_lt⟩
  · rintro ⟨hv0, hvlt⟩
    refine ⟨le_of_lt hv0, ?_⟩
    have hav : a < a + v.toNNReal := lt_add_of_pos_right a (Real.toNNReal_pos.mpr hv0)
    have havb : a + v.toNNReal < b := by
      have : (a : ℝ) + v < (b : ℝ) := by linarith
      exact_mod_cast (by simpa [Real.coe_toNNReal v (le_of_lt hv0)] using this :
        (a : ℝ) + v.toNNReal < (b : ℝ))
    rw [min_eq_left (le_of_lt havb), ← h.runMin_eq hk (le_of_lt hav) (le_of_lt havb)]
    exact h.2.2.2 _ hav havb

/-! ### Graft point measure and spine-plus-grafts decomposition -/

/-- The point measure `P^k = ∑ δ_{(k a, excursionAbove k a b)}` on `ℝ × C(ℝ≥0, ℝ)` over the
excursion intervals `(a, b)` of `k` above its running minimum (Duquesne–Le Gall 2005, p. 28). -/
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

/-- The subtrees grafted on the ancestral line of `s`, coded by the excursions of the past path
`r ↦ g (s - r)` and the future path `r ↦ g (s + r)` (Duquesne–Le Gall 2005, (31)). -/
def markedGrafts (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) : Measure (ℝ × C(ℝ≥0, ℝ)) :=
  graftPointMeasure (fun r ↦ g (s - r)) + graftPointMeasure (fun r ↦ g (s + r))

/-- Defining equation for `markedGrafts`. -/
theorem markedGrafts_def (g : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    markedGrafts g s =
      graftPointMeasure (fun r ↦ g (s - r)) + graftPointMeasure (fun r ↦ g (s + r)) := by
  rfl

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
  have : Countable {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} :=
    countable_isExcursionInterval k
  rw [lintegral_graftPointMeasure]
  have hterm : ∀ i : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2},
      (∫⁻ v in {v : ℝ | 0 ≤ v ∧ 0 < excursionAbove k i.val.1 i.val.2 v.toNNReal},
        G (k i.val.1, excursionAbove k i.val.1 i.val.2 v.toNNReal) ∂volume) =
      ∫⁻ r in Ioo (i.val.1 : ℝ) (i.val.2 : ℝ),
        G (runMin k r.toNNReal, k r.toNNReal - runMin k r.toNNReal) := by
    intro ⟨⟨a, b⟩, hi⟩
    rw [excursionAbove_pos_set hk hi, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    conv_rhs => rw [← lintegral_add_left_eq_self _ (a : ℝ)]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ Ioo (0 : ℝ) ((b : ℝ) - (a : ℝ))
    · have hmem : (a : ℝ) + v ∈ Ioo (a : ℝ) (b : ℝ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hnn : ((a : ℝ) + v).toNNReal = a + v.toNNReal := by
        rw [Real.toNNReal_add a.coe_nonneg (le_of_lt hv.1), Real.toNNReal_coe]
      have hav : a < a + v.toNNReal := lt_add_of_pos_right a (Real.toNNReal_pos.mpr hv.1)
      have havb : a + v.toNNReal < b := by
        exact_mod_cast (by simpa [Real.coe_toNNReal v (le_of_lt hv.1)] using hmem.2 :
          (a : ℝ) + v.toNNReal < (b : ℝ))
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
  have hkL : Continuous kL := g.continuous.comp (continuous_const.sub continuous_id)
  have hTL : ∀ r, s ≤ r → kL r = runMin kL r := fun r hr ↦
    le_antisymm (by simp only [kL, tsub_eq_zero_of_le hr, hg0]; exact le_runMin fun _ _ ↦ hnn _)
      (runMin_le_self hkL r)
  rw [lintegral_graftPointMeasure_excursion hkL hTL]
  let S₁ := {r : ℝ | r ∈ Ioo 0 (s : ℝ) ∧ runMin kL r.toNNReal < kL r.toNNReal}
  let S₂ := {u : ℝ | u ∈ Ioo (0 : ℝ) (min (s : ℝ) (ζ : ℝ)) ∧
    branchHeight g s u.toNNReal < g u.toNNReal}
  have hmeas1 : MeasurableSet S₁ := measurableSet_Ioo.inter (isOpen_lt
    ((continuous_runMin hkL).comp continuous_real_toNNReal)
    (hkL.comp continuous_real_toNNReal)).measurableSet
  have hmeas2 : MeasurableSet S₂ := measurableSet_Ioo.inter (isOpen_lt
    ((continuous_branchHeight_right g s).comp continuous_real_toNNReal)
    (g.continuous.comp continuous_real_toNNReal)).measurableSet
  rw [← lintegral_indicator hmeas1, ← lintegral_indicator hmeas2]
  conv_lhs => rw [← lintegral_sub_left_eq_self _ (s : ℝ)]
  refine lintegral_congr fun u ↦ ?_
  have hsub_of : 0 < u → u < (s : ℝ) →
      u.toNNReal ≤ s ∧ ((s : ℝ) - u).toNNReal = s - u.toNNReal := fun hu0 hus ↦ by
    have hus' : u.toNNReal ≤ s :=
      NNReal.coe_le_coe.mp ((Real.coe_toNNReal u (le_of_lt hu0)).trans_le (le_of_lt hus))
    exact ⟨hus', Subtype.ext (by simp [Real.coe_toNNReal _ (sub_nonneg.mpr (le_of_lt hus)),
      Real.coe_toNNReal _ (le_of_lt hu0), NNReal.coe_sub hus'])⟩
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
        linarith [hζ _ hge', (branchHeight_eq_runMin_sub g hus').symm ▸ le_runMin (k := kL)
          (t := s - u.toNNReal) fun _ _ ↦ hnn _]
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
  have hkR : Continuous kR := g.continuous.comp (continuous_const.add continuous_id)
  have hTR : ∀ r, ζ - s ≤ r → kR r = runMin kR r := fun r hr ↦ by
    have h0 : kR r = 0 := hζ (s + r) (by
      rcases le_total s ζ with hs | hs
      · exact (add_tsub_cancel_of_le hs) ▸ add_le_add_right hr s
      · exact hs.trans le_self_add)
    exact le_antisymm (h0 ▸ le_runMin fun _ _ ↦ hnn _) (runMin_le_self hkR r)
  rw [lintegral_graftPointMeasure_excursion hkR hTR]
  have hmeas1 : MeasurableSet
      {r : ℝ | r ∈ Ioo 0 ((ζ - s : ℝ≥0) : ℝ) ∧ runMin kR r.toNNReal < kR r.toNNReal} :=
    measurableSet_Ioo.inter (isOpen_lt ((continuous_runMin hkR).comp continuous_real_toNNReal)
      (hkR.comp continuous_real_toNNReal)).measurableSet
  have hmeas2 : MeasurableSet
      {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ branchHeight g s u.toNNReal < g u.toNNReal} :=
    measurableSet_Ioo.inter (isOpen_lt
      ((continuous_branchHeight_right g s).comp continuous_real_toNNReal)
      (g.continuous.comp continuous_real_toNNReal)).measurableSet
  rw [← lintegral_indicator hmeas1, ← lintegral_indicator hmeas2]
  conv_rhs => rw [← lintegral_add_left_eq_self _ (s : ℝ)]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ {r : ℝ | r ∈ Ioo 0 ((ζ - s : ℝ≥0) : ℝ) ∧ runMin kR r.toNNReal < kR r.toNNReal}
  · have hsζ : s ≤ ζ := by
      by_contra h
      have : ((ζ - s : ℝ≥0) : ℝ) = 0 := by simp [tsub_eq_zero_of_le (le_of_lt (not_le.mp h))]
      linarith [hr.1.1, hr.1.2]
    have hsr : (s : ℝ) + r < (ζ : ℝ) := by
      have : r < (ζ : ℝ) - (s : ℝ) := by simpa [NNReal.coe_sub hsζ] using hr.1.2
      linarith
    have hadd : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg (le_of_lt hr.1.1), Real.toNNReal_coe]
    have hmem : (s : ℝ) + r ∈ {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧
        branchHeight g s u.toNNReal < g u.toNNReal} := by
      refine ⟨⟨by linarith [hr.1.1], hsr⟩, ?_⟩
      rw [hadd, branchHeight_eq_runMin_add g le_self_add, add_tsub_cancel_left]
      exact hr.2
    simp only [indicator_of_mem hr, indicator_of_mem hmem, hadd,
      branchHeight_eq_runMin_add g le_self_add, add_tsub_cancel_left, kR]
  · have hnot : (s : ℝ) + r ∉ {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧
        branchHeight g s u.toNNReal < g u.toNNReal} := by
      rintro ⟨⟨h1, h2⟩, hlt⟩
      have hr0 : 0 < r := by linarith
      have hsζ : s ≤ ζ := by exact_mod_cast (by linarith : (s : ℝ) ≤ (ζ : ℝ))
      have hrζ : r < ((ζ - s : ℝ≥0) : ℝ) := by rw [NNReal.coe_sub hsζ]; linarith
      have hadd : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
        rw [Real.toNNReal_add s.coe_nonneg (le_of_lt hr0), Real.toNNReal_coe]
      rw [hadd, branchHeight_eq_runMin_add g le_self_add, add_tsub_cancel_left] at hlt
      exact hr ⟨⟨hr0, hrζ⟩, hlt⟩
    rw [indicator_of_notMem hr, indicator_of_notMem hnot]

/-- **The grafted subtrees are the excursions of the two marked paths** (Duquesne–Le Gall 2005,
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
  rw [markedGrafts_def, lintegral_add_measure,
    lintegral_graftPointMeasure_past hg0 hnn hζ, lintegral_graftPointMeasure_future hnn hζ]
  let A := {u : ℝ | u ∈ Ioo 0 (ζ : ℝ) ∧ g u.toNNReal = branchHeight g s u.toNNReal}
  let B := {u : ℝ | u ∈ Ioo (0 : ℝ) (min (s : ℝ) (ζ : ℝ)) ∧
    branchHeight g s u.toNNReal < g u.toNNReal}
  let C := {u : ℝ | u ∈ Ioo (s : ℝ) (ζ : ℝ) ∧ branchHeight g s u.toNNReal < g u.toNNReal}
  have hltMeas : MeasurableSet {u : ℝ | branchHeight g s u.toNNReal < g u.toNNReal} :=
    (isOpen_lt ((continuous_branchHeight_right g s).comp continuous_real_toNNReal)
      (g.continuous.comp continuous_real_toNNReal)).measurableSet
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
        · simp [Real.toNNReal_coe, branchHeight_self] at hlt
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
