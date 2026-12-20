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
import TauCeti.Basic.NNReal.ToNNReal
import TauCeti.Topology.Order.Compact

/-!
# Running minima and excursion intervals of real-valued paths on `ℝ≥0`

For a path `k : ℝ≥0 → ℝ`, the running minimum `TauCeti.runMin k t = inf_{[0, t]} k` is antitone
and continuous whenever `k` is continuous. The open set `{r | runMin k r < k r}` decomposes into
countably many pairwise disjoint open excursion intervals `TauCeti.IsExcursionInterval k a b`,
carrying normalized continuous excursions `TauCeti.excursionAbove k a b`.

We package these excursions as the point measure `TauCeti.graftPointMeasure k` on
`ℝ × C(ℝ≥0, ℝ)` (Duquesne–Le Gall, *Probabilistic and fractal aspects of Lévy trees*, Probab.
Theory Relat. Fields 131 (2005), §4.2, (31)), and prove
`TauCeti.lintegral_graftPointMeasure_excursion`, identifying the Lebesgue integral over all
excursions with the integral of `(runMin k r, k r - runMin k r)` over
`{r ∈ (0, T) | runMin k r < k r}`.

## Main definitions and results

* `TauCeti.runMin`, `TauCeti.runMin_def`, `TauCeti.runMin_zero`, `TauCeti.runMin_le`,
  `TauCeti.runMin_le_self`, `TauCeti.le_runMin`, `TauCeti.eq_runMin_of_eq_zero`,
  `TauCeti.exists_eq_runMin`, `TauCeti.antitone_runMin`, `TauCeti.continuous_runMin`,
  `TauCeti.measurableSet_runMin_lt`: the running minimum `inf_{[0, t]} k` and its basic properties.
* `TauCeti.IsExcursionInterval`, `TauCeti.isExcursionInterval_iff`,
  `TauCeti.IsExcursionInterval.runMin_eq`, `TauCeti.IsExcursionInterval.apply_right`,
  `TauCeti.IsExcursionInterval.disjoint`, `TauCeti.IsExcursionInterval.right_le`,
  `TauCeti.countable_isExcursionInterval`, `TauCeti.exists_isExcursionInterval_of_lt`,
  `TauCeti.iUnion_isExcursionInterval`: excursion intervals `(a, b)` above `runMin k`.
* `TauCeti.excursionAbove`, `TauCeti.excursionAbove_apply_of_continuous`,
  `TauCeti.IsExcursionInterval.setOf_excursionAbove_pos_eq_Ioo`: shifted excursion paths.
* `TauCeti.graftPointMeasure`, `TauCeti.graftPointMeasure_def`,
  `TauCeti.lintegral_graftPointMeasure`, `TauCeti.lintegral_graftPointMeasure_excursion`:
  the excursion point measure `∑ δ_{(k a, excursionAbove k a b)}` and its integration identity.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TauCeti

/-! ### Running minimum -/

/-- The running minimum `inf_{[0, t]} k` of a path `k : ℝ≥0 → ℝ`. -/
def runMin (k : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ⨅ r : Iic t, k r.val

/-- Defining equation for `runMin`. -/
theorem runMin_def (k : ℝ≥0 → ℝ) (t : ℝ≥0) :
    runMin k t = ⨅ r : Iic t, k r.val := by
  rfl

/-- `runMin k t ≤ k r` for every `r ≤ t` when `k` is continuous. -/
theorem runMin_le {k : ℝ≥0 → ℝ} (hk : Continuous k) {r t : ℝ≥0} (hrt : r ≤ t) :
    runMin k t ≤ k r :=
  ciInf_le (bddBelow_range_Iic_of_continuous hk t) ⟨r, hrt⟩

/-- `runMin k t ≤ k t` for a continuous path `k`. -/
theorem runMin_le_self {k : ℝ≥0 → ℝ} (hk : Continuous k) (t : ℝ≥0) :
    runMin k t ≤ k t :=
  runMin_le hk le_rfl

/-- Every lower bound on `k` on `[0, t]` is a lower bound on `runMin k t`. -/
theorem le_runMin {k : ℝ≥0 → ℝ} {t : ℝ≥0} {c : ℝ} (hc : ∀ r ≤ t, c ≤ k r) :
    c ≤ runMin k t :=
  le_ciInf fun r ↦ hc r.val r.property

/-- A nonnegative path achieves its running minimum wherever it vanishes. -/
theorem eq_runMin_of_eq_zero {k : ℝ≥0 → ℝ} (hnn : ∀ r, 0 ≤ k r)
    {r : ℝ≥0} (h : k r = 0) : k r = runMin k r := by
  have hbdd : BddBelow (range fun x : Iic r ↦ k x.val) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hnn x.val⟩
  rw [runMin_def]
  exact le_antisymm (h ▸ le_ciInf fun x ↦ hnn x.val) (ciInf_le hbdd ⟨r, le_rfl⟩)

/-- A continuous path attains its running minimum on `[0, t]`. -/
theorem exists_eq_runMin {k : ℝ≥0 → ℝ} (hk : Continuous k) (t : ℝ≥0) :
    ∃ r ≤ t, k r = runMin k t := by
  obtain ⟨r, hr, hmin⟩ :=
    (isCompact_Iic t).exists_isMinOn ⟨0, by simp⟩ hk.continuousOn
  refine ⟨r, hr, le_antisymm ?_ (runMin_le hk hr)⟩
  exact le_runMin fun x hx ↦ hmin hx

/-- `runMin k 0 = k 0`. -/
@[simp]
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
        have har' : (a : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr har
        have hrb' : (r : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hr
        constructor <;> linarith
      have hka := hball a ha
      have hkr' := hball r hrt
      rw [Real.dist_eq, abs_lt] at hka hkr'
      linarith [runMin_le_self hk a]
  rcases le_total t' t with h | h
  · exact ⟨by linarith [antitone_runMin hk h], hle t' t ht' (by simpa using hδ)⟩
  · exact ⟨by linarith [hle t t' (by simpa using hδ) ht'], by linarith [antitone_runMin hk h]⟩

/-- For a continuous path `k`, the set `{r : ℝ | runMin k r.toNNReal < k r.toNNReal}` is
measurable. -/
theorem measurableSet_runMin_lt {k : ℝ≥0 → ℝ} (hk : Continuous k) :
    MeasurableSet {r : ℝ | runMin k r.toNNReal < k r.toNNReal} :=
  (isOpen_lt ((continuous_runMin hk).comp continuous_real_toNNReal)
    (hk.comp continuous_real_toNNReal)).measurableSet

/-! ### Excursion intervals and excursions above the running minimum -/

/-- `(a, b)` is an excursion interval of `k` above its running minimum. -/
structure IsExcursionInterval (k : ℝ≥0 → ℝ) (a b : ℝ≥0) : Prop where
  /-- The interval is nonempty (`a < b`). -/
  lt : a < b
  /-- `k` attains its running minimum at the left endpoint `a`. -/
  left_eq : k a = runMin k a
  /-- `k` attains its running minimum at the right endpoint `b`. -/
  right_eq : k b = runMin k b
  /-- `k` lies strictly above its running minimum on the open interval `(a, b)`. -/
  runMin_lt : ∀ u : ℝ≥0, a < u → u < b → runMin k u < k u

/-- Defining equivalence for `IsExcursionInterval`. -/
theorem isExcursionInterval_iff (k : ℝ≥0 → ℝ) (a b : ℝ≥0) :
    IsExcursionInterval k a b ↔
      a < b ∧ k a = runMin k a ∧ k b = runMin k b ∧
        ∀ u : ℝ≥0, a < u → u < b → runMin k u < k u :=
  ⟨fun h ↦ ⟨h.lt, h.left_eq, h.right_eq, h.runMin_lt⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- On an excursion interval `[a, b]` of a continuous path `k`, the running minimum is constant
and equal to `k a`. -/
theorem IsExcursionInterval.runMin_eq {k : ℝ≥0 → ℝ} (hk : Continuous k) {a b : ℝ≥0}
    (h : IsExcursionInterval k a b) {u : ℝ≥0} (hau : a ≤ u) (hub : u ≤ b) :
    runMin k u = k a := by
  have hlt : ∀ v, a ≤ v → v < b → runMin k v = k a := by
    intro v hav hvb
    refine le_antisymm (h.left_eq ▸ antitone_runMin hk hav) ?_
    by_contra hcontr
    push Not at hcontr
    obtain ⟨r, hrv, hkr⟩ := exists_eq_runMin hk v
    have har : a < r := by
      by_contra hra
      have hle : runMin k a ≤ k r := runMin_le hk (not_lt.mp hra)
      linarith [h.left_eq]
    have hrb : r < b := lt_of_le_of_lt hrv hvb
    have hstrict := h.runMin_lt r har hrb
    linarith [antitone_runMin hk hrv, hkr]
  rcases lt_or_eq_of_le hub with hlt' | rfl
  · exact hlt u hau hlt'
  · have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, h.lt⟩
    have htend : Tendsto (runMin k) (𝓝[<] u) (𝓝 (runMin k u)) :=
      (continuous_runMin hk).continuousAt.mono_left nhdsWithin_le_nhds
    have hev : (fun v ↦ runMin k v) =ᶠ[𝓝[<] u] fun _ ↦ k a := by
      filter_upwards [Ioo_mem_nhdsLT h.lt] with v hv
      exact hlt v (le_of_lt hv.1) hv.2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

/-- At the right endpoint of an excursion interval of a continuous path, `k b = k a`. -/
theorem IsExcursionInterval.apply_right {k : ℝ≥0 → ℝ} (hk : Continuous k) {a b : ℝ≥0}
    (h : IsExcursionInterval k a b) : k b = k a :=
  h.right_eq.trans (h.runMin_eq hk (le_of_lt h.lt) le_rfl)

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
    · exact absurd h'.left_eq (ne_of_gt (h.runMin_lt a' hlt ha'b))
    · exact heq
    · exact absurd h.left_eq (ne_of_gt (h'.runMin_lt a hgt hab'))
  have hb : b = b' := by
    rcases lt_trichotomy b b' with hlt | heq | hgt
    · exact absurd h.right_eq (ne_of_gt (h'.runMin_lt b (ha ▸ h.lt) hlt))
    · exact heq
    · exact absurd h'.right_eq (ne_of_gt (h.runMin_lt b' (ha ▸ h'.lt) hgt))
  exact hne (Prod.ext ha hb)

/-- The set of excursion intervals of any path `k : ℝ≥0 → ℝ` is countable. -/
instance countable_isExcursionInterval (k : ℝ≥0 → ℝ) :
    Countable {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} := by
  choose q hq using fun p : {p : ℝ≥0 × ℝ≥0 // IsExcursionInterval k p.1 p.2} ↦
    exists_rat_btwn (NNReal.coe_lt_coe.mpr p.property.lt)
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
  · exact absurd (hT T le_rfl) (ne_of_gt (h.runMin_lt T haT hlt))
  · obtain ⟨m, ham, hmb⟩ := exists_between h.lt
    have hTm : T ≤ m := (not_lt.mp haT).trans (le_of_lt ham)
    exact absurd (hT m hTm) (ne_of_gt (h.runMin_lt m ham hmb))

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
    exact ⟨⟨hr0, hrT⟩, hi.runMin_lt _ (Real.lt_toNNReal_iff_coe_lt.mpr har)
      ((Real.toNNReal_lt_iff_lt_coe hr0.le).mpr hrb)⟩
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
theorem IsExcursionInterval.setOf_excursionAbove_pos_eq_Ioo {k : ℝ≥0 → ℝ} (hk : Continuous k)
    {a b : ℝ≥0} (h : IsExcursionInterval k a b) :
    {v : ℝ | 0 ≤ v ∧ 0 < excursionAbove k a b v.toNNReal} = Ioo (0 : ℝ) ((b : ℝ) - (a : ℝ)) := by
  ext v
  simp only [mem_ofPred_eq, mem_Ioo, excursionAbove_apply_of_continuous hk, sub_pos]
  constructor
  · rintro ⟨hv0, hgt⟩
    have hv_pos : 0 < v := by
      refine lt_of_le_of_ne hv0 ?_
      rintro rfl
      simp [min_eq_left (le_of_lt h.lt)] at hgt
    have hv_lt : v < (b : ℝ) - (a : ℝ) := by
      by_contra hge
      have hmin : min (a + v.toNNReal) b = b := min_eq_right <|
        (Real.le_add_toNNReal_iff hv0).mpr (by linarith)
      rw [hmin, h.apply_right hk] at hgt
      exact lt_irrefl _ hgt
    exact ⟨hv_pos, hv_lt⟩
  · rintro ⟨hv0, hvlt⟩
    refine ⟨le_of_lt hv0, ?_⟩
    have hav : a < a + v.toNNReal := lt_add_of_pos_right a (Real.toNNReal_pos.mpr hv0)
    have havb : a + v.toNNReal < b := (Real.add_toNNReal_lt_iff hv0.le).mpr (by linarith)
    rw [min_eq_left (le_of_lt havb), ← h.runMin_eq hk (le_of_lt hav) (le_of_lt havb)]
    exact h.runMin_lt _ hav havb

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
      have havb : a + v.toNNReal < b := (Real.add_toNNReal_lt_iff hv.1.le).mpr hmem.2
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

end TauCeti
