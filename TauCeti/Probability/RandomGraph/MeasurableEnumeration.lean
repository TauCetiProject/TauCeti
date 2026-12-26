/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-!
# Measurable enumeration of excursions of reflected continuous paths

For `x : C(ℝ≥0, ℝ)`, its running minimum is `runningMin x t = sInf (x '' Icc 0 t)` and its
reflection above the running minimum is `reflected x t = x t - runningMin x t`. A finite
excursion `(l, r)` satisfies `l < r`, `reflected x l = reflected x r = 0`, and `0 < reflected x t`
on `(l, r)`, with `duration (l, r) = (r : ℝ) - l` and
`area x (l, r) = ∫ t in Ioc (l : ℝ) r, reflected x t.toNNReal`.

## Main results

* `TauCeti.RandomGraph.dist_restrict_reflectedPath_le`, `TauCeti.RandomGraph.continuous_reflected`:
  `2`-Lipschitz reflection on every `[0, T]` and joint continuity in `(x, t)`.
* `TauCeti.RandomGraph.IsExcursion.runningMin_eq`, `TauCeti.RandomGraph.IsExcursion.disjoint_Ioo`,
  `TauCeti.RandomGraph.countable_isExcursion`,
  `TauCeti.RandomGraph.existsUnique_isExcursion_mem_Ioo`: excursion geometry and countability.
* `TauCeti.RandomGraph.integrableOn_reflected_Ioc`, `TauCeti.RandomGraph.IsExcursion.area_pos`,
  `TauCeti.RandomGraph.continuous_area`: finiteness, positivity, and joint continuity of areas.
* `TauCeti.RandomGraph.Ranks.unique`, `TauCeti.RandomGraph.polishSpace_continuousMap_nnreal_real`,
  `TauCeti.RandomGraph.measurableSet_exists_ranks`, `TauCeti.RandomGraph.measurable_ranked`,
  `TauCeti.RandomGraph.measurable_duration_ranked`, `TauCeti.RandomGraph.measurable_area_ranked`:
  uniqueness and Lusin–Souslin Borel measurability of the canonical ranking, durations, and areas.

## References

* D. Aldous, *Brownian excursions, critical random graphs and the multiplicative coalescent*,
  Ann. Probab. 25 (1997), 812–854, Section 1.1, equations (1)–(3).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.RandomGraph

/-! ### Running minimum and reflection -/

private theorem exists_isLeast_image_Icc (f : C(ℝ≥0, ℝ)) {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ t ∈ Icc a b, IsLeast (f '' Icc a b) (f t) := by
  obtain ⟨t, ht, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) f.continuous.continuousOn
  exact ⟨t, ht, mem_image_of_mem f ht, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩

/-- The running minimum of a continuous path `x : C(ℝ≥0, ℝ)` over `[0, t]`. -/
def runningMin (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := sInf (x '' Icc 0 t)

/-- The height of a continuous path `x : C(ℝ≥0, ℝ)` above its running minimum. -/
def reflected (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := x t - runningMin x t

/-- The running minimum on `[0, t]` is attained at some time in `[0, t]`. -/
theorem exists_runningMin_eq (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ∃ s ∈ Icc 0 t, runningMin x t = x s :=
  let ⟨s, hs, hleast⟩ := exists_isLeast_image_Icc x (zero_le : (0 : ℝ≥0) ≤ t)
  ⟨s, hs, hleast.csInf_eq⟩

/-- The running minimum at `t` lies below `x s` for every `s ≤ t`. -/
theorem runningMin_le (x : C(ℝ≥0, ℝ)) {s t : ℝ≥0} (hst : s ≤ t) : runningMin x t ≤ x s := by
  obtain ⟨_, -, hleast⟩ := exists_isLeast_image_Icc x (zero_le : (0 : ℝ≥0) ≤ t)
  rw [runningMin, hleast.csInf_eq]; exact hleast.2 (mem_image_of_mem x ⟨zero_le, hst⟩)

/-- Lower bounds on `runningMin x t` match uniform lower bounds on `x` over `[0, t]`. -/
theorem le_runningMin_iff (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) (c : ℝ) :
    c ≤ runningMin x t ↔ ∀ s ≤ t, c ≤ x s :=
  ⟨fun hc s hst ↦ hc.trans (runningMin_le x hst), fun h ↦ by
    obtain ⟨s, hs, hEq⟩ := exists_runningMin_eq x t; exact hEq ▸ h s hs.2⟩

/-- At time `0`, the running minimum equals `x 0`. -/
@[simp] theorem runningMin_zero (x : C(ℝ≥0, ℝ)) : runningMin x 0 = x 0 :=
  le_antisymm (runningMin_le x le_rfl)
    ((le_runningMin_iff x 0 (x 0)).2 fun _ hs ↦ by rw [nonpos_iff_eq_zero.1 hs])

/-- The running minimum is antitone in time. -/
theorem runningMin_antitone (x : C(ℝ≥0, ℝ)) : Antitone (runningMin x) := fun s _ hst ↦
  let ⟨_, hu, hEq⟩ := exists_runningMin_eq x s; hEq ▸ runningMin_le x (hu.2.trans hst)

/-- The reflected path is everywhere nonnegative. -/
theorem reflected_nonneg (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : 0 ≤ reflected x t :=
  sub_nonneg.2 (runningMin_le x le_rfl)

/-- At time `0`, the reflected path vanishes. -/
@[simp] theorem reflected_zero (x : C(ℝ≥0, ℝ)) : reflected x 0 = 0 := by simp [reflected]

/-- The reflection vanishes at `t` precisely when `x t` equals the running minimum. -/
theorem reflected_eq_zero_iff (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    reflected x t = 0 ↔ x t = runningMin x t := sub_eq_zero

/-- A nonnegative path starting at `0` coincides with its reflection. -/
theorem reflected_eq_self_of_nonneg {x : C(ℝ≥0, ℝ)} (h0 : x 0 = 0) (h : ∀ t, 0 ≤ x t)
    (t : ℝ≥0) : reflected x t = x t := by
  have hmin : runningMin x t = 0 :=
    le_antisymm ((runningMin_le x (zero_le : (0 : ℝ≥0) ≤ t)).trans_eq h0)
      ((le_runningMin_iff x t 0).2 fun s _ ↦ h s)
  simp [reflected, hmin]

/-- The running minimum is `1`-Lipschitz with respect to the uniform norm on `[0, T]`. -/
theorem abs_runningMin_sub_le {x y : C(ℝ≥0, ℝ)} {T : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ T, |x s - y s| ≤ C) {t : ℝ≥0} (ht : t ≤ T) :
    |runningMin x t - runningMin y t| ≤ C := by
  obtain ⟨s₁, hs₁, hEq₁⟩ := exists_runningMin_eq x t
  obtain ⟨s₂, hs₂, hEq₂⟩ := exists_runningMin_eq y t
  exact abs_le.2 ⟨by linarith [runningMin_le y hs₁.2, (abs_le.1 (h s₁ (hs₁.2.trans ht))).1],
    by linarith [runningMin_le x hs₂.2, (abs_le.1 (h s₂ (hs₂.2.trans ht))).2]⟩

/-- The reflection is `2`-Lipschitz with respect to the uniform norm on `[0, T]`. -/
theorem abs_reflected_sub_le {x y : C(ℝ≥0, ℝ)} {T : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ T, |x s - y s| ≤ C) {t : ℝ≥0} (ht : t ≤ T) :
    |reflected x t - reflected y t| ≤ 2 * C := by
  rw [show reflected x t - reflected y t = (x t - y t) - (runningMin x t - runningMin y t) by
    simp only [reflected]; ring]
  linarith [abs_sub (x t - y t) (runningMin x t - runningMin y t),
    h t ht, abs_runningMin_sub_le h ht]

/-- The running minimum of a continuous path is continuous in time. -/
theorem continuous_runningMin_apply (x : C(ℝ≥0, ℝ)) : Continuous (runningMin x) := by
  refine Metric.continuous_iff.2 fun t₀ ε hε ↦ ?_
  obtain ⟨δ, hδ, hx⟩ := Metric.continuous_iff.1 x.continuous t₀ (ε / 4) (by linarith)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total t₀ t with hle | hle
  · have hlower : runningMin x t₀ - ε / 2 ≤ runningMin x t :=
      (le_runningMin_iff x t _).2 fun s hst ↦ by
        rcases le_or_gt s t₀ with hst₀ | ht₀s
        · linarith [runningMin_le x hst₀]
        · have hdist : dist s t₀ < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht₀s.le))]
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hle))] at ht
            linarith [NNReal.coe_le_coe.2 hst]
          linarith [(abs_lt.1 (by simpa [Real.dist_eq] using hx s hdist)).1,
            runningMin_le x (le_refl t₀)]
    exact ⟨by linarith, by linarith [runningMin_antitone x hle]⟩
  · obtain ⟨s₀, hs₀, hEq⟩ := exists_runningMin_eq x t₀
    have hupper : runningMin x t < runningMin x t₀ + ε := by
      rcases le_or_gt s₀ t with hs₀t | hts₀
      · linarith [runningMin_le x hs₀t]
      · have hdist : dist s₀ t₀ < δ := by
          rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hs₀.2))]
          rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hle))] at ht
          linarith [NNReal.coe_lt_coe.2 hts₀]
        linarith [abs_lt.1 (by simpa [Real.dist_eq] using hx s₀ hdist),
          abs_lt.1 (by simpa [Real.dist_eq] using hx t ht), runningMin_le x (le_refl t)]
    exact ⟨by linarith [runningMin_antitone x hle], by linarith⟩

/-- The reflected height of a continuous path is continuous in time. -/
theorem continuous_reflected_apply (x : C(ℝ≥0, ℝ)) : Continuous (reflected x) :=
  x.continuous.sub (continuous_runningMin_apply x)

/-- The reflected trajectory bundled as a continuous path in `C(ℝ≥0, ℝ)`. -/
def reflectedPath (x : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨reflected x, continuous_reflected_apply x⟩

/-- Evaluating `reflectedPath x` at `t` gives `reflected x t`. -/
@[simp] theorem reflectedPath_apply (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    reflectedPath x t = reflected x t := (rfl)

private theorem continuous_restrict_Icc (a b : ℝ≥0) :
    Continuous fun x : C(ℝ≥0, ℝ) ↦ x.restrict (Icc a b) :=
  ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtypeVal⟩

private theorem abs_sub_le_dist_restrict {x y : C(ℝ≥0, ℝ)} {T s : ℝ≥0} (hs : s ≤ T) :
    |x s - y s| ≤ dist (x.restrict (Icc 0 T)) (y.restrict (Icc 0 T)) := by
  simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist
    (f := x.restrict (Icc 0 T)) (g := y.restrict (Icc 0 T)) ⟨s, zero_le, hs⟩

/-- The running minimum is jointly continuous in the path and the time parameter. -/
theorem continuous_runningMin : Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ runningMin p.fst p.snd := by
  refine continuous_iff_continuousAt.2 fun ⟨x₀, t₀⟩ ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
  set T : ℝ≥0 := t₀ + 1
  have ht_cont : ∀ᶠ t in 𝓝 t₀, |runningMin x₀ t - runningMin x₀ t₀| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.1
      ((continuous_runningMin_apply x₀).continuousAt (x := t₀)) (ε / 2) (by linarith)
  have hx_cont : ∀ᶠ x : C(ℝ≥0, ℝ) in 𝓝 x₀,
      dist (x.restrict (Icc 0 T)) (x₀.restrict (Icc 0 T)) < ε / 2 :=
    (continuous_restrict_Icc 0 T).continuousAt.eventually
      (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 2))
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hx_cont
    (Filter.inter_mem (Iic_mem_nhds (lt_add_one t₀)) ht_cont)] with ⟨x, t⟩ ⟨hx, htT, ht⟩
  dsimp only [mem_ofPred_eq] at hx ht
  have h1 := (abs_runningMin_sub_le (fun _ hs ↦ abs_sub_le_dist_restrict hs) htT).trans_lt hx
  rw [Real.dist_eq]; change |runningMin x t - runningMin x₀ t₀| < ε
  linarith [abs_sub_le (runningMin x t) (runningMin x₀ t) (runningMin x₀ t₀)]

/-- The reflected height is jointly continuous in the path and the time parameter. -/
theorem continuous_reflected : Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ reflected p.fst p.snd :=
  continuous_eval.sub continuous_runningMin

/-- The reflection operator is continuous on `C(ℝ≥0, ℝ)` in the compact-open topology. -/
theorem continuous_reflectedPath : Continuous reflectedPath :=
  ContinuousMap.continuous_of_continuous_uncurry reflectedPath continuous_reflected

/-- On every compact initial interval `[0, T]`, reflection is `2`-Lipschitz in the uniform norm. -/
theorem dist_restrict_reflectedPath_le (x y : C(ℝ≥0, ℝ)) (T : ℝ≥0) :
    dist ((reflectedPath x).restrict (Icc 0 T)) ((reflectedPath y).restrict (Icc 0 T)) ≤
      2 * dist (x.restrict (Icc 0 T)) (y.restrict (Icc 0 T)) :=
  (ContinuousMap.dist_le (by positivity)).2 fun t ↦ by
    simpa [Real.dist_eq] using
      abs_reflected_sub_le (fun _ hs ↦ abs_sub_le_dist_restrict hs) t.property.2

/-! ### Finite excursions and their geometry -/

/-- A pair `(l, r)` is a finite excursion of `x` above its running minimum if `l < r`,
`reflected x` vanishes at both endpoints, and `reflected x` is strictly positive on `(l, r)`. -/
def IsExcursion (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) : Prop :=
  e.fst < e.snd ∧ reflected x e.fst = 0 ∧ reflected x e.snd = 0 ∧
    ∀ t ∈ Ioo e.fst e.snd, 0 < reflected x t

/-- The duration `r - l` of an endpoint pair `(l, r)`. -/
def duration (e : ℝ≥0 × ℝ≥0) : ℝ := (e.snd : ℝ) - (e.fst : ℝ)

/-- Duration is continuous in the endpoint pair. -/
theorem continuous_duration : Continuous duration :=
  (NNReal.continuous_coe.comp continuous_snd).sub (NNReal.continuous_coe.comp continuous_fst)

/-- Every finite excursion has strictly positive duration. -/
theorem IsExcursion.duration_pos {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e) :
    0 < duration e := sub_pos.2 (NNReal.coe_lt_coe.2 he.1)

/-- The running minimum is constant throughout the closed interval of a finite excursion. -/
theorem IsExcursion.runningMin_eq {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e)
    {t : ℝ≥0} (ht : t ∈ Icc e.fst e.snd) : runningMin x t = x e.fst := by
  obtain ⟨hlr, hl0, _, hpos⟩ := he
  have hminl : runningMin x e.fst = x e.fst := ((reflected_eq_zero_iff x e.fst).1 hl0).symm
  have hIco : ∀ u ∈ Ico e.fst e.snd, runningMin x u = runningMin x e.fst := fun u hu ↦ by
    apply le_antisymm (runningMin_antitone x hu.1)
    by_contra! hlt
    obtain ⟨s, hs, hEq⟩ := exists_runningMin_eq x u
    have hls : e.fst < s := by by_contra! hsl; linarith [runningMin_le x hsl]
    exact (hpos s ⟨hls, hs.2.trans_lt hu.2⟩).ne' ((reflected_eq_zero_iff x s).2
      (le_antisymm (hEq ▸ runningMin_antitone x hs.2) (runningMin_le x le_rfl)))
  rw [← hminl]
  exact (isClosed_eq (continuous_runningMin_apply x) continuous_const).closure_subset_iff.2
    hIco (closure_Ico hlr.ne ▸ ht)

/-- At both endpoints of a finite excursion, the path takes the same value. -/
theorem IsExcursion.apply_snd_eq {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e) :
    x e.snd = x e.fst := by
  rw [(reflected_eq_zero_iff x e.snd).1 he.2.2.1, he.runningMin_eq (right_mem_Icc.2 he.1.le)]

/-- Two finite excursions whose interiors meet must coincide. -/
theorem IsExcursion.eq_of_mem_Ioo {x : C(ℝ≥0, ℝ)} {e₁ e₂ : ℝ≥0 × ℝ≥0}
    (h₁ : IsExcursion x e₁) (h₂ : IsExcursion x e₂) {t : ℝ≥0}
    (ht₁ : t ∈ Ioo e₁.fst e₁.snd) (ht₂ : t ∈ Ioo e₂.fst e₂.snd) : e₁ = e₂ := by
  refine Prod.ext (by_contra fun hne ↦ ?_) (by_contra fun hne ↦ ?_)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h₁.2.2.2 e₂.fst ⟨hlt, ht₂.1.trans ht₁.2⟩).ne' h₂.2.1
    · exact (h₂.2.2.2 e₁.fst ⟨hgt, ht₁.1.trans ht₂.2⟩).ne' h₁.2.1
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h₂.2.2.2 e₁.snd ⟨ht₂.1.trans ht₁.2, hlt⟩).ne' h₁.2.2.1
    · exact (h₁.2.2.2 e₂.snd ⟨ht₁.1.trans ht₂.2, hgt⟩).ne' h₂.2.2.1

/-- Distinct finite excursions have disjoint open interiors. -/
theorem IsExcursion.disjoint_Ioo {x : C(ℝ≥0, ℝ)} {e₁ e₂ : ℝ≥0 × ℝ≥0}
    (h₁ : IsExcursion x e₁) (h₂ : IsExcursion x e₂) (hne : e₁ ≠ e₂) :
    Disjoint (Ioo e₁.fst e₁.snd) (Ioo e₂.fst e₂.snd) :=
  Set.disjoint_left.2 fun _ ht₁ ht₂ ↦ hne (h₁.eq_of_mem_Ioo h₂ ht₁ ht₂)

private theorem exists_rat_toNNReal_btwn {a b : ℝ≥0} (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans haq.le
  exact ⟨q, NNReal.coe_lt_coe.1 (by simpa [Real.coe_toNNReal _ hq0] using haq),
    NNReal.coe_lt_coe.1 (by simpa [Real.coe_toNNReal _ hq0] using hqb)⟩

/-- The set of finite excursions of any continuous path is countable. -/
theorem countable_isExcursion (x : C(ℝ≥0, ℝ)) : {e | IsExcursion x e}.Countable := by
  choose q hq using fun e : {e | IsExcursion x e} ↦ exists_rat_toNNReal_btwn e.property.1
  exact countable_coe_iff.1 (Function.Injective.countable (f := q) fun e₁ e₂ hEq ↦
    Subtype.ext (e₁.property.eq_of_mem_Ioo e₂.property (hq e₁) (hEq ▸ hq e₂)))

/-- Every time `t` with `reflected x t > 0` and a subsequent zero lies in the interior of a
unique finite excursion, bounded by the last zero before `t` and the first zero after `t`. -/
theorem existsUnique_isExcursion_mem_Ioo {x : C(ℝ≥0, ℝ)} {t : ℝ≥0}
    (ht : 0 < reflected x t) (hzero : ∃ u > t, reflected x u = 0) :
    ∃! e, IsExcursion x e ∧ t ∈ Ioo e.fst e.snd := by
  set S₁ : Set ℝ≥0 := {s | s ≤ t ∧ reflected x s = 0}
  set S₂ : Set ℝ≥0 := {s | t ≤ s ∧ reflected x s = 0}
  have hcl : IsClosed {s : ℝ≥0 | reflected x s = 0} :=
    isClosed_eq (continuous_reflected_apply x) continuous_const
  have hS₁_bdd : BddAbove S₁ := ⟨t, fun _ hs ↦ hs.1⟩
  have hl_mem : sSup S₁ ∈ S₁ :=
    (isClosed_Iic.inter hcl).csSup_mem ⟨0, (zero_le : (0 : ℝ≥0) ≤ t), reflected_zero x⟩ hS₁_bdd
  have hlt : sSup S₁ < t := lt_of_le_of_ne hl_mem.1 (fun h ↦ ht.ne' (h ▸ hl_mem.2))
  obtain ⟨u, hut, hu0⟩ := hzero
  have hS₂_bdd : BddBelow S₂ := ⟨t, fun _ hs ↦ hs.1⟩
  have hr_mem : sInf S₂ ∈ S₂ := (isClosed_Ici.inter hcl).csInf_mem ⟨u, hut.le, hu0⟩ hS₂_bdd
  have htr : t < sInf S₂ := lt_of_le_of_ne hr_mem.1 (fun h ↦ ht.ne' (h.symm ▸ hr_mem.2))
  have he : IsExcursion x (sSup S₁, sInf S₂) := ⟨hlt.trans htr, hl_mem.2, hr_mem.2, fun s hs ↦ by
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact lt_of_le_of_ne (reflected_nonneg x s) fun h0 ↦
        hs.1.not_ge (le_csSup hS₁_bdd ⟨hst.le, h0.symm⟩)
    · exact ht
    · exact lt_of_le_of_ne (reflected_nonneg x s) fun h0 ↦
        hs.2.not_ge (csInf_le hS₂_bdd ⟨hts.le, h0.symm⟩)⟩
  exact ⟨(sSup S₁, sInf S₂), ⟨he, hlt, htr⟩, fun e' ⟨he', hmem⟩ ↦
    he'.eq_of_mem_Ioo he hmem ⟨hlt, htr⟩⟩

/-! ### Excursion area, finiteness, positivity, and joint continuity -/

/-- The area of `reflected x` over `(e.fst, e.snd]` with respect to Lebesgue measure. -/
def area (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) : ℝ :=
  ∫ t : ℝ in Ioc (e.fst : ℝ) (e.snd : ℝ), reflected x t.toNNReal

/-- The reflected integrand is integrable on every bounded half-open interval `(l, r]`. -/
theorem integrableOn_reflected_Ioc (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) :
    IntegrableOn (fun t : ℝ ↦ reflected x t.toNNReal) (Ioc (e.fst : ℝ) (e.snd : ℝ)) :=
  (((continuous_reflected_apply x).comp continuous_real_toNNReal).continuousOn.integrableOn_Icc)
    |>.mono_set Ioc_subset_Icc_self

/-- The extended Lebesgue integral of `reflected x` over `(l, r]` is finite. -/
theorem lintegral_reflected_Ioc_lt_top (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) :
    (∫⁻ t : ℝ in Ioc (e.fst : ℝ) (e.snd : ℝ), ENNReal.ofReal (reflected x t.toNNReal)) < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _ ↦ (Real.eNorm_of_nonneg (reflected_nonneg x _)).ge)
    (integrableOn_reflected_Ioc x e).hasFiniteIntegral

/-- The excursion area is always nonnegative. -/
theorem area_nonneg (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) : 0 ≤ area x e :=
  setIntegral_nonneg measurableSet_Ioc fun t _ ↦ reflected_nonneg x t.toNNReal

/-- When `e.snd ≤ e.fst` (including coincident endpoints), the area is zero. -/
theorem area_eq_zero_of_le (x : C(ℝ≥0, ℝ)) {e : ℝ≥0 × ℝ≥0} (h : e.snd ≤ e.fst) : area x e = 0 := by
  simp [area, Ioc_eq_empty_of_le (NNReal.coe_le_coe.2 h)]

/-- Every finite excursion has strictly positive area. -/
theorem IsExcursion.area_pos {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e) :
    0 < area x e := by
  have hlt : (e.fst : ℝ) < (e.snd : ℝ) := NNReal.coe_lt_coe.2 he.1
  rw [area, ← intervalIntegral.integral_of_le hlt.le]
  obtain ⟨m, hlm, hmr⟩ := exists_between he.1
  refine intervalIntegral.integral_pos hlt
    ((continuous_reflected_apply x).comp continuous_real_toNNReal).continuousOn
    (fun t _ ↦ reflected_nonneg x t.toNNReal)
    ⟨(m : ℝ), ⟨NNReal.coe_le_coe.2 hlm.le, NNReal.coe_le_coe.2 hmr.le⟩, by
      simpa using he.2.2.2 m ⟨hlm, hmr⟩⟩

private theorem area_eq_intervalIntegral_max (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) :
    area x e = ∫ t : ℝ in (e.fst : ℝ)..((max e.fst e.snd : ℝ≥0) : ℝ), reflected x t.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 (le_max_left _ _)), area]
  rcases le_total e.fst e.snd with hle | hle
  · rw [max_eq_right hle]
  · rw [max_eq_left hle, Ioc_eq_empty_of_le (NNReal.coe_le_coe.2 hle), Ioc_self]

private theorem abs_integral_reflected_path_sub_le {x x₀ : C(ℝ≥0, ℝ)} {a b T : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) :
    |(∫ t : ℝ in (a : ℝ)..(b : ℝ), reflected x t.toNNReal) -
      (∫ t : ℝ in (a : ℝ)..(b : ℝ), reflected x₀ t.toNNReal)| ≤
      2 * (T : ℝ) * dist (x.restrict (Icc 0 T)) (x₀.restrict (Icc 0 T)) := by
  have hint (z : C(ℝ≥0, ℝ)) :=
    ((continuous_reflected_apply z).comp continuous_real_toNNReal).intervalIntegrable
      (μ := volume) (a : ℝ) (b : ℝ)
  rw [← intervalIntegral.integral_sub (f := fun t : ℝ ↦ reflected x t.toNNReal)
    (g := fun t : ℝ ↦ reflected x₀ t.toNNReal) (hint x) (hint x₀)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ ↦ reflected x t.toNNReal - reflected x₀ t.toNNReal)
    (C := 2 * dist (x.restrict (Icc 0 T)) (x₀.restrict (Icc 0 T))) fun t ht ↦ by
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hab)] at ht
      simpa [Real.norm_eq_abs] using abs_reflected_sub_le (fun _ hs ↦ abs_sub_le_dist_restrict hs)
        (Real.toNNReal_le_iff_le_coe.2 (ht.2.trans (NNReal.coe_le_coe.2 hbT)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))] at hle
  have hbaT : (b : ℝ) - (a : ℝ) ≤ (T : ℝ) := by
    linarith [NNReal.coe_le_coe.2 hbT, NNReal.coe_nonneg a]
  exact hle.trans ((mul_le_mul_of_nonneg_left hbaT (by positivity)).trans_eq (by ring))

private theorem abs_integral_reflected_ends_sub_le {x₀ : C(ℝ≥0, ℝ)} {a b a₀ b₀ T : ℝ≥0} {M : ℝ}
    (hM : ∀ t ≤ T, reflected x₀ t ≤ M) (ha : a ≤ T) (hb : b ≤ T) (ha₀ : a₀ ≤ T) (hb₀ : b₀ ≤ T) :
    |(∫ t : ℝ in (a : ℝ)..(b : ℝ), reflected x₀ t.toNNReal) -
      (∫ t : ℝ in (a₀ : ℝ)..(b₀ : ℝ), reflected x₀ t.toNNReal)| ≤
      M * (|(b : ℝ) - (b₀ : ℝ)| + |(a : ℝ) - (a₀ : ℝ)|) := by
  set f₀ : ℝ → ℝ := fun t ↦ reflected x₀ t.toNNReal
  have hf₀ : Continuous f₀ := (continuous_reflected_apply x₀).comp continuous_real_toNNReal
  have hbound (u v : ℝ≥0) (hu : u ≤ T) (hv : v ≤ T) :
      |∫ t in (u : ℝ)..(v : ℝ), f₀ t| ≤ M * |(v : ℝ) - (u : ℝ)| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M) (f := f₀) fun t ht ↦ by
        rw [Real.norm_of_nonneg (reflected_nonneg x₀ _)]
        exact hM _ (Real.toNNReal_le_iff_le_coe.2
          (ht.2.trans (max_le (NNReal.coe_le_coe.2 hu) (NNReal.coe_le_coe.2 hv))))
  have h1 : (∫ t in (a : ℝ)..(b : ℝ), f₀ t) - (∫ t in (a₀ : ℝ)..(b₀ : ℝ), f₀ t) =
      (∫ t in (b₀ : ℝ)..(b : ℝ), f₀ t) - (∫ t in (a₀ : ℝ)..(a : ℝ), f₀ t) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf₀.intervalIntegrable (μ := volume) (a₀ : ℝ) (a : ℝ))
      (hf₀.intervalIntegrable (μ := volume) (a : ℝ) (b : ℝ)),
      intervalIntegral.integral_add_adjacent_intervals
        (hf₀.intervalIntegrable (μ := volume) (a₀ : ℝ) (b₀ : ℝ))
        (hf₀.intervalIntegrable (μ := volume) (b₀ : ℝ) (b : ℝ))]
  rw [h1]
  linarith [abs_sub (∫ t in (b₀ : ℝ)..(b : ℝ), f₀ t) (∫ t in (a₀ : ℝ)..(a : ℝ), f₀ t),
    hbound b₀ b hb₀ hb, hbound a₀ a ha₀ ha]

private theorem abs_area_sub_le {x x₀ : C(ℝ≥0, ℝ)} {e e₀ : ℝ≥0 × ℝ≥0} {T : ℝ≥0} {M : ℝ}
    (hM : ∀ t ≤ T, reflected x₀ t ≤ M) (he : e.fst ≤ T ∧ e.snd ≤ T)
    (he₀ : e₀.fst ≤ T ∧ e₀.snd ≤ T) :
    |area x e - area x₀ e₀| ≤
      2 * (T : ℝ) * dist (x.restrict (Icc 0 T)) (x₀.restrict (Icc 0 T)) +
      M * (|((max e.fst e.snd : ℝ≥0) : ℝ) - ((max e₀.fst e₀.snd : ℝ≥0) : ℝ)| +
        |(e.fst : ℝ) - (e₀.fst : ℝ)|) := by
  have h1 := abs_integral_reflected_path_sub_le (x := x) (x₀ := x₀) (T := T)
    (le_max_left e.fst e.snd) (max_le he.1 he.2)
  have h2 := abs_integral_reflected_ends_sub_le (x₀ := x₀) (M := M) hM
    he.1 (max_le he.1 he.2) he₀.1 (max_le he₀.1 he₀.2)
  rw [area_eq_intervalIntegral_max x e, area_eq_intervalIntegral_max x₀ e₀]
  linarith [abs_sub_le
    (∫ t : ℝ in (e.fst : ℝ)..((max e.fst e.snd : ℝ≥0) : ℝ), reflected x t.toNNReal)
    (∫ t : ℝ in (e.fst : ℝ)..((max e.fst e.snd : ℝ≥0) : ℝ), reflected x₀ t.toNNReal)
    (∫ t : ℝ in (e₀.fst : ℝ)..((max e₀.fst e₀.snd : ℝ≥0) : ℝ), reflected x₀ t.toNNReal)]

/-- The excursion area is jointly continuous in the path and both finite endpoints, including
coincident (and reversed) endpoints. -/
theorem continuous_area : Continuous fun p : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0) ↦ area p.fst p.snd := by
  refine continuous_iff_continuousAt.2 fun ⟨x₀, e₀⟩ ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
  set T : ℝ≥0 := max e₀.fst e₀.snd + 1
  obtain ⟨tM, -, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ T))
    (continuous_reflected_apply x₀).continuousOn
  set M : ℝ := max 1 (reflected x₀ tM)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_pos : (0 : ℝ) < T := NNReal.coe_pos.2 (lt_of_le_of_lt zero_le (lt_add_one _))
  have hx_nhds : ∀ᶠ x : C(ℝ≥0, ℝ) in 𝓝 x₀,
      dist (x.restrict (Icc 0 T)) (x₀.restrict (Icc 0 T)) < ε / (4 * (T : ℝ)) :=
    (continuous_restrict_Icc 0 T).continuousAt.eventually (Metric.ball_mem_nhds _ (by positivity))
  have he_le : ∀ᶠ e : ℝ≥0 × ℝ≥0 in 𝓝 e₀, e.fst ≤ T ∧ e.snd ≤ T := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Iic_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one _)))
      (Iic_mem_nhds ((le_max_right _ _).trans_lt (lt_add_one _)))
  have he_max : ∀ᶠ e : ℝ≥0 × ℝ≥0 in 𝓝 e₀,
      |((max e.fst e.snd : ℝ≥0) : ℝ) - ((max e₀.fst e₀.snd : ℝ≥0) : ℝ)| < ε / (4 * M) := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.1
      ((NNReal.continuous_coe.comp (continuous_fst.max continuous_snd)).continuousAt (x := e₀))
      (ε / (4 * M)) (by positivity)
  have he_fst : ∀ᶠ e : ℝ≥0 × ℝ≥0 in 𝓝 e₀, |(e.fst : ℝ) - (e₀.fst : ℝ)| < ε / (4 * M) := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.1
      ((NNReal.continuous_coe.comp continuous_fst).continuousAt (x := e₀))
      (ε / (4 * M)) (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hx_nhds
    (Filter.inter_mem he_le (Filter.inter_mem he_max he_fst))] with ⟨x, e⟩ ⟨hx, hle, hbm, ham⟩
  dsimp only [mem_ofPred_eq] at hx hle hbm ham
  have hbound := abs_area_sub_le (x := x) (x₀ := x₀) (T := T) (M := M)
    (fun t ht ↦ (htM ⟨zero_le, ht⟩).trans (le_max_right _ _)) hle
    ⟨(le_max_left _ _).trans le_self_add, (le_max_right _ _).trans le_self_add⟩
  have ht1 := (mul_lt_mul_of_pos_left hx (by positivity : 0 < 2 * (T : ℝ))).trans_eq
    (show 2 * (T : ℝ) * (ε / (4 * (T : ℝ))) = ε / 2 by field_simp; ring)
  have ht2 := (mul_lt_mul_of_pos_left (add_lt_add hbm ham) hM_pos).trans_eq
    (show M * (ε / (4 * M) + ε / (4 * M)) = ε / 2 by field_simp; ring)
  rw [Real.dist_eq]; change |area x e - area x₀ e₀| < ε; linarith

/-! ### Strictly decreasing ranking and uniqueness -/

/-- Two sequences with the same range whose images under `d` are strictly antitone must be equal. -/
theorem eq_of_strictAnti_comp_range_eq {α β : Type*} [LinearOrder β] {d : α → β} {f g : ℕ → α}
    (hrange : range f = range g) (hf : StrictAnti (d ∘ f)) (hg : StrictAnti (d ∘ g)) : f = g := by
  have hstep (f₁ f₂ : ℕ → α) (hr : range f₁ = range f₂) (hf₁ : StrictAnti (d ∘ f₁))
      (hf₂ : StrictAnti (d ∘ f₂)) (n : ℕ) (ih : ∀ k < n, f₁ k = f₂ k) : d (f₁ n) ≤ d (f₂ n) := by
    obtain ⟨j, hj⟩ : f₁ n ∈ range f₂ := hr ▸ mem_range_self n
    have hnj : n ≤ j := by
      by_contra! hjn; exact hjn.ne (hf₁.injective (congrArg d (by rw [ih j hjn, hj])))
    simpa [hj] using hf₂.antitone hnj
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdeq := le_antisymm (hstep f g hrange hf hg n ih)
      (hstep g f hrange.symm hg hf n fun k hk ↦ (ih k hk).symm)
    obtain ⟨j, hj⟩ : f n ∈ range g := hrange ▸ mem_range_self n
    have hjn : j = n := hg.injective (by simpa [Function.comp_def, hj] using hdeq)
    rw [← hj, hjn]

/-- A sequence `es : ℕ → ℝ≥0 × ℝ≥0` strictly ranks all finite excursions of `x` if its range is
precisely `{e | IsExcursion x e}` and its durations are strictly decreasing. -/
def Ranks (x : C(ℝ≥0, ℝ)) (es : ℕ → ℝ≥0 × ℝ≥0) : Prop :=
  range es = {e | IsExcursion x e} ∧ StrictAnti fun i ↦ duration (es i)

/-- Whenever a strict ranking of all finite excursions exists, it is unique. -/
theorem Ranks.unique {x : C(ℝ≥0, ℝ)} {es₁ es₂ : ℕ → ℝ≥0 × ℝ≥0}
    (h₁ : Ranks x es₁) (h₂ : Ranks x es₂) : es₁ = es₂ :=
  eq_of_strictAnti_comp_range_eq (d := duration) (h₁.1.trans h₂.1.symm) h₁.2 h₂.2

open scoped Classical in
/-- The canonical excursion ranking: the unique strict ranking when one exists, and the constant
pair `(0, 0)` otherwise. -/
def ranked (x : C(ℝ≥0, ℝ)) : ℕ → ℝ≥0 × ℝ≥0 :=
  if h : ∃ es, Ranks x es then h.choose else fun _ ↦ (0, 0)

/-- Whenever `Ranks x es` holds, `ranked x` equals `es`. -/
theorem Ranks.ranked_eq {x : C(ℝ≥0, ℝ)} {es : ℕ → ℝ≥0 × ℝ≥0} (h : Ranks x es) : ranked x = es := by
  classical
  have hex : ∃ es', Ranks x es' := ⟨es, h⟩
  simp only [ranked, hex, dite_true]; exact hex.choose_spec.unique h

/-- On the existence locus, `ranked x` satisfies `Ranks x`. -/
theorem ranks_ranked {x : C(ℝ≥0, ℝ)} (h : ∃ es, Ranks x es) : Ranks x (ranked x) := by
  obtain ⟨es, hes⟩ := h; rwa [hes.ranked_eq]

/-- Outside the existence locus, `ranked x` is the constant zero pair sequence. -/
theorem ranked_of_not_exists {x : C(ℝ≥0, ℝ)} (h : ¬ ∃ es, Ranks x es) :
    ranked x = fun _ ↦ (0, 0) := by
  classical
  simp only [ranked, h, dite_false]

/-! ### Polish structure on `C(ℝ≥0, ℝ)` and Borel measurability -/

private def restrictNat (x : C(ℝ≥0, ℝ)) (n : ℕ) : C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ) :=
  x.restrict (Icc 0 (n : ℝ≥0))

private theorem isInducing_restrictNat : IsInducing restrictNat := by
  rw [isInducing_iff]
  have hcont : Continuous restrictNat := continuous_pi fun n ↦ continuous_restrict_Icc 0 n
  refine le_antisymm hcont.le_induced ?_
  rw [ContinuousMap.compactOpen_eq]
  refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.2 fun _ ⟨K, hK, U, hU, hEq⟩ ↦ hEq ▸ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (sSup K)
  have hKsub : K ⊆ Icc (0 : ℝ≥0) (n : ℝ≥0) :=
    fun t ht ↦ ⟨zero_le, (le_csSup hK.bddAbove ht).trans hn⟩
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set (Icc (0 : ℝ≥0) (n : ℝ≥0))) :=
    (hK.isClosed.preimage continuous_subtypeVal).isCompact
  refine ⟨(fun h : ∀ k : ℕ, C(Icc (0 : ℝ≥0) (k : ℝ≥0), ℝ) ↦ h n) ⁻¹'
      {f | MapsTo f (Subtype.val ⁻¹' K) U},
    (ContinuousMap.isOpen_setOfPred_mapsTo hK' hU).preimage (continuous_apply n), ?_⟩
  ext x; simp only [mem_preimage, mem_ofPred_eq, restrictNat]
  exact ⟨fun h t ht ↦ h (x := ⟨t, hKsub ht⟩) ht, fun h t ht ↦ h ht⟩

private theorem isClosed_range_restrictNat : IsClosed (range restrictNat) := by
  suffices hEq : range restrictNat =
      ⋂ (m : ℕ) (n : ℕ) (t : Icc (0 : ℝ≥0) (m : ℝ≥0)) (ht : t.val ≤ (n : ℝ≥0)),
        {h | h m t = h n ⟨t.val, zero_le, ht⟩} by
    exact hEq ▸ isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_iInter fun t ↦ isClosed_iInter fun ht ↦
        isClosed_eq ((continuous_eval_const t).comp (continuous_apply m))
          ((continuous_eval_const (⟨t.val, zero_le, ht⟩ : Icc (0 : ℝ≥0) (n : ℝ≥0))).comp
            (continuous_apply n))
  ext h; simp only [mem_iInter, mem_ofPred_eq, mem_range]
  refine ⟨by rintro ⟨x, rfl⟩ _ _ _ _; rfl, fun hcompat ↦ ?_⟩
  let f : ℝ≥0 → ℝ := fun t ↦ h ⌈t⌉₊ ⟨t, zero_le, Nat.le_ceil t⟩
  have hf_eq : ∀ (m : ℕ) (t : Icc (0 : ℝ≥0) (m : ℝ≥0)), f t.val = h m t := fun m t ↦
    hcompat ⌈t.val⌉₊ m ⟨t.val, zero_le, Nat.le_ceil t.val⟩ t.property.2
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t₀ ↦ by
    set m : ℕ := ⌈t₀⌉₊ + 1
    have hIio : Iio (m : ℝ≥0) ∈ 𝓝 t₀ :=
      Iio_mem_nhds ((Nat.le_ceil t₀).trans_lt (by norm_cast; omega))
    have hg : Continuous fun t : ℝ≥0 ↦ h m ⟨min t m, zero_le, min_le_right _ _⟩ :=
      (h m).continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const)
        fun _ ↦ ⟨zero_le, min_le_right _ _⟩)
    refine hg.continuousAt.congr ?_
    filter_upwards [hIio] with t ht
    rw [show (⟨min t m, zero_le, min_le_right _ _⟩ : Icc (0 : ℝ≥0) (m : ℝ≥0)) =
      ⟨t, zero_le, ht.le⟩ from Subtype.ext (min_eq_left ht.le), ← hf_eq m ⟨t, zero_le, ht.le⟩]
  exact ⟨⟨f, hf_cont⟩, funext fun m ↦ ContinuousMap.ext fun t ↦ hf_eq m t⟩

/-- The path space `C(ℝ≥0, ℝ)` with the compact-open topology is Polish. -/
theorem polishSpace_continuousMap_nnreal_real : PolishSpace C(ℝ≥0, ℝ) := by
  have : ∀ n : ℕ, PolishSpace C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ) := fun n ↦ by
    have : CompleteSpace C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ) :=
      (ContinuousMap.isometryEquivBoundedOfCompact _ ℝ).completeSpace_iff.2 inferInstance
    infer_instance
  have hinj : Function.Injective restrictNat := fun x y hxy ↦ ContinuousMap.ext fun t ↦
    congrFun (congrArg DFunLike.coe (congrFun hxy ⌈t⌉₊)) ⟨t, zero_le, Nat.le_ceil t⟩
  exact (⟨⟨isInducing_restrictNat, hinj⟩, isClosed_range_restrictNat⟩ :
    IsClosedEmbedding restrictNat).polishSpace

private theorem continuous_sInf_image_Icc {a b : ℝ≥0} (hab : a ≤ b) :
    Continuous fun f : C(ℝ≥0, ℝ) ↦ sInf (f '' Icc a b) := by
  have h1 : Continuous fun g : C(Icc a b, ℝ) ↦ sInf (range g) :=
    LipschitzWith.continuous (K := 1) fun g₁ g₂ ↦ by
      have : Nonempty (Icc a b) := (nonempty_Icc.2 hab).to_subtype
      have hmin (g : C(Icc a b, ℝ)) : ∃ t : Icc a b, sInf (range g) = g t ∧ ∀ u, g t ≤ g u := by
        obtain ⟨t, -, ht⟩ :=
          isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
        exact ⟨t, IsLeast.csInf_eq ⟨mem_range_self t, by rintro _ ⟨u, rfl⟩; exact ht (mem_univ u)⟩,
          fun u ↦ ht (mem_univ u)⟩
      obtain ⟨t₁, ht₁, hle₁⟩ := hmin g₁
      obtain ⟨t₂, ht₂, hle₂⟩ := hmin g₂
      have hd1 : |g₁ t₁ - g₂ t₁| ≤ dist g₁ g₂ := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) t₁
      have hd2 : |g₁ t₂ - g₂ t₂| ≤ dist g₁ g₂ := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) t₂
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
      refine ENNReal.ofReal_le_ofReal (by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hle₂ t₁, (abs_le.1 hd1).1], by linarith [hle₁ t₂, (abs_le.1 hd2).2]⟩)
  have hEq : (fun f : C(ℝ≥0, ℝ) ↦ sInf (f '' Icc a b)) =
      (fun g : C(Icc a b, ℝ) ↦ sInf (range g)) ∘ fun f ↦ f.restrict (Icc a b) :=
    funext fun f ↦ by simp [image_eq_range]
  exact hEq ▸ h1.comp (continuous_restrict_Icc a b)

private theorem forall_Ioo_reflected_pos_iff (x : C(ℝ≥0, ℝ)) (l r : ℝ≥0) :
    (∀ t ∈ Ioo l r, 0 < reflected x t) ↔
      ∀ a b : ℚ, l < (a : ℝ).toNNReal → (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal →
        (b : ℝ).toNNReal < r →
          0 < sInf (reflected x '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal) := by
  refine ⟨fun h a b hla hab hbr ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨t, ht, hleast⟩ := exists_isLeast_image_Icc (reflectedPath x) hab
    exact hleast.csInf_eq.symm ▸ h t ⟨hla.trans_le ht.1, ht.2.trans_lt hbr⟩
  · obtain ⟨a, hla, hat⟩ := exists_rat_toNNReal_btwn ht.1
    obtain ⟨b, htb, hbr⟩ := exists_rat_toNNReal_btwn ht.2
    have hpos := h a b hla (hat.trans htb).le hbr
    obtain ⟨u, -, hleast⟩ := exists_isLeast_image_Icc (reflectedPath x) (hat.trans htb).le
    rw [show reflected x '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal =
      reflectedPath x '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal from rfl, hleast.csInf_eq] at hpos
    exact hpos.trans_le (hleast.2 (mem_image_of_mem _ ⟨hat.le, htb.le⟩))

private abbrev PathPair := C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)

private abbrev PathSeq := C(ℝ≥0, ℝ) × (ℕ → ℝ≥0 × ℝ≥0)

private theorem measurableSet_forall_Ioo_reflected_pos :
    MeasurableSet {p : PathPair | ∀ t ∈ Ioo p.snd.fst p.snd.snd, 0 < reflected p.fst t} := by
  rw [show {p : PathPair | ∀ t ∈ Ioo p.snd.fst p.snd.snd, 0 < reflected p.fst t} =
      ⋂ (a : ℚ) (b : ℚ), ({p | ¬(p.snd.fst < (a : ℝ).toNNReal ∧
        (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal ∧ (b : ℝ).toNNReal < p.snd.snd)} ∪
        {p | 0 < sInf (reflected p.fst '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal)}) by
    ext ⟨x, l, r⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_union, forall_Ioo_reflected_pos_iff, ← imp_iff_not_or]
    exact ⟨fun h a b ⟨h1, h2, h3⟩ ↦ h a b h1 h2 h3, fun h a b h1 h2 h3 ↦ h a b ⟨h1, h2, h3⟩⟩]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
  by_cases hab : (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal
  · have hcond : MeasurableSet {p : PathPair | p.snd.fst < (a : ℝ).toNNReal ∧
        (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal ∧ (b : ℝ).toNNReal < p.snd.snd} :=
      ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_const.inter (isOpen_lt continuous_const
          (continuous_snd.comp continuous_snd)))).measurableSet
    have hinf : Continuous fun p : PathPair ↦
        sInf (reflected p.fst '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal) :=
      ((continuous_sInf_image_Icc hab).comp continuous_reflectedPath).comp continuous_fst
    exact hcond.compl.union (isOpen_lt continuous_const hinf).measurableSet
  · rw [show {p : PathPair | ¬(p.snd.fst < (a : ℝ).toNNReal ∧ (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal ∧
        (b : ℝ).toNNReal < p.snd.snd)} = univ by ext p; simp [hab], univ_union]
    exact MeasurableSet.univ

/-- The set of pairs `(x, e)` where `e` is a finite excursion of `x` is Borel measurable. -/
theorem measurableSet_isExcursion :
    MeasurableSet {p : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0) | IsExcursion p.fst p.snd} := by
  have h1 : MeasurableSet {p : PathPair | p.snd.fst < p.snd.snd} :=
    (isOpen_lt (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).measurableSet
  have h2 : MeasurableSet {p : PathPair | reflected p.fst p.snd.fst = 0} :=
    (isClosed_eq (continuous_reflected.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))) continuous_const).measurableSet
  have h3 : MeasurableSet {p : PathPair | reflected p.fst p.snd.snd = 0} :=
    (isClosed_eq (continuous_reflected.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))) continuous_const).measurableSet
  rw [show {p : PathPair | IsExcursion p.fst p.snd} = {p | p.snd.fst < p.snd.snd} ∩
      {p | reflected p.fst p.snd.fst = 0} ∩ {p | reflected p.fst p.snd.snd = 0} ∩
      {p | ∀ t ∈ Ioo p.snd.fst p.snd.snd, 0 < reflected p.fst t} by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, IsExcursion]; tauto]
  exact ((h1.inter h2).inter h3).inter measurableSet_forall_Ioo_reflected_pos

private theorem exists_zero_after_iff {x : C(ℝ≥0, ℝ)} {q : ℝ≥0} (hq : 0 < reflected x q) :
    (∃ u > q, reflected x u = 0) ↔
      ∃ m : ℕ, q ≤ (m : ℝ≥0) ∧ sInf (reflected x '' Icc q (m : ℝ≥0)) = 0 := by
  constructor
  · rintro ⟨u, hqu, hu0⟩
    obtain ⟨m, hum⟩ := exists_nat_ge u
    have hlow : ∀ y ∈ reflected x '' Icc q (m : ℝ≥0), 0 ≤ y := by
      rintro _ ⟨s, -, rfl⟩; exact reflected_nonneg x s
    exact ⟨m, hqu.le.trans hum, le_antisymm
      ((csInf_le ⟨0, hlow⟩ (mem_image_of_mem _ ⟨hqu.le, hum⟩)).trans_eq hu0)
      (le_csInf ((nonempty_Icc.2 (hqu.le.trans hum)).image _) hlow)⟩
  · rintro ⟨m, hqm, hinf⟩
    obtain ⟨u, hu, hleast⟩ := exists_isLeast_image_Icc (reflectedPath x) hqm
    have hu0 : reflected x u = 0 := hleast.csInf_eq.symm.trans hinf
    exact ⟨u, lt_of_le_of_ne hu.1 (fun h ↦ hq.ne' (h ▸ hu0)), hu0⟩

private def RationalCover (x : C(ℝ≥0, ℝ)) (es : ℕ → ℝ≥0 × ℝ≥0) : Prop :=
  ∀ q : ℚ, (0 < reflected x (q : ℝ).toNNReal ∧
    ∃ m : ℕ, (q : ℝ).toNNReal ≤ m ∧
      sInf (reflected x '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) = 0) →
      ∃ i : ℕ, (q : ℝ).toNNReal ∈ Ioo (es i).fst (es i).snd

private theorem exhaustive_iff_rationalCover {x : C(ℝ≥0, ℝ)} {es : ℕ → ℝ≥0 × ℝ≥0}
    (hall : ∀ i, IsExcursion x (es i)) :
    (∀ e, IsExcursion x e → ∃ i, es i = e) ↔ RationalCover x es := by
  refine ⟨fun hexh q ⟨hqpos, hzero⟩ ↦ ?_, fun hcov e he ↦ ?_⟩
  · obtain ⟨e, ⟨he, hqmem⟩, -⟩ := existsUnique_isExcursion_mem_Ioo hqpos
      ((exists_zero_after_iff hqpos).2 hzero)
    obtain ⟨i, rfl⟩ := hexh e he
    exact ⟨i, hqmem⟩
  · obtain ⟨q, hql, hqr⟩ := exists_rat_toNNReal_btwn he.1
    have hqpos : 0 < reflected x (q : ℝ).toNNReal := he.2.2.2 _ ⟨hql, hqr⟩
    obtain ⟨i, hi⟩ := hcov q ⟨hqpos, (exists_zero_after_iff hqpos).1 ⟨e.snd, hqr, he.2.2.1⟩⟩
    exact ⟨i, (hall i).eq_of_mem_Ioo he hi ⟨hql, hqr⟩⟩

private theorem measurableSet_rationalCover :
    MeasurableSet {p : PathSeq | RationalCover p.fst p.snd} := by
  rw [show {p : PathSeq | RationalCover p.fst p.snd} =
      ⋂ q : ℚ, ({p | 0 < reflected p.fst (q : ℝ).toNNReal} ∩
          ⋃ m : ℕ, {p | (q : ℝ).toNNReal ≤ m ∧
            sInf (reflected p.fst '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) = 0})ᶜ ∪
        ⋃ i : ℕ, {p | (p.snd i).fst < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < (p.snd i).snd} by
    ext ⟨x, es⟩
    simp only [RationalCover, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff,
      mem_iUnion, mem_Ioo, imp_iff_not_or]]
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.union ?_ ?_
  · refine (MeasurableSet.inter (isOpen_lt continuous_const
        (continuous_reflected.comp (continuous_fst.prodMk continuous_const))).measurableSet
      (MeasurableSet.iUnion fun m ↦ ?_)).compl
    by_cases hqm : (q : ℝ).toNNReal ≤ m
    · have hinf : Continuous fun p : PathSeq ↦
          sInf (reflected p.fst '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) :=
        ((continuous_sInf_image_Icc hqm).comp continuous_reflectedPath).comp continuous_fst
      rw [show {p : PathSeq | (q : ℝ).toNNReal ≤ m ∧
          sInf (reflected p.fst '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) = 0} =
          {p | sInf (reflected p.fst '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) = 0} by ext p; simp [hqm]]
      exact (isClosed_eq hinf continuous_const).measurableSet
    · rw [show {p : PathSeq | (q : ℝ).toNNReal ≤ m ∧
          sInf (reflected p.fst '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) = 0} = ∅ by ext p; simp [hqm]]
      exact MeasurableSet.empty
  · refine MeasurableSet.iUnion fun i ↦ ?_
    have hi : Continuous fun p : PathSeq ↦ p.snd i := (continuous_apply i).comp continuous_snd
    exact ((isOpen_lt (continuous_fst.comp hi) continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp hi))).measurableSet

/-- The graph `{(x, es) | Ranks x es}` is Borel measurable in `C(ℝ≥0, ℝ) × (ℕ → ℝ≥0 × ℝ≥0)`. -/
theorem measurableSet_ranks :
    MeasurableSet {p : C(ℝ≥0, ℝ) × (ℕ → ℝ≥0 × ℝ≥0) | Ranks p.fst p.snd} := by
  have hall : MeasurableSet {p : PathSeq | ∀ i, IsExcursion p.fst (p.snd i)} := by
    rw [show {p : PathSeq | ∀ i, IsExcursion p.fst (p.snd i)} =
        ⋂ i : ℕ, (fun p : PathSeq ↦ (p.fst, p.snd i)) ⁻¹' {q | IsExcursion q.fst q.snd} by
      ext p; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_isExcursion.preimage
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hanti : MeasurableSet {p : PathSeq | StrictAnti fun i ↦ duration (p.snd i)} := by
    rw [show {p : PathSeq | StrictAnti fun i ↦ duration (p.snd i)} =
        ⋂ i : ℕ, {p | duration (p.snd (i + 1)) < duration (p.snd i)} by
      ext ⟨x, es⟩; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i ↦ h (Nat.lt_succ_self i), fun h ↦ strictAnti_nat_of_succ_lt h⟩]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_lt (continuous_duration.comp ((continuous_apply (i + 1)).comp continuous_snd))
        (continuous_duration.comp ((continuous_apply i).comp continuous_snd))).measurableSet
  rw [show {p : PathSeq | Ranks p.fst p.snd} = {p | ∀ i, IsExcursion p.fst (p.snd i)} ∩
      {p | RationalCover p.fst p.snd} ∩ {p | StrictAnti fun i ↦ duration (p.snd i)} by
    ext ⟨x, es⟩; simp only [mem_ofPred_eq, mem_inter_iff, Ranks, Set.ext_iff, mem_range]
    refine ⟨fun ⟨hrange, hst⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hst⟩ ↦
      ⟨fun e ↦ ⟨by rintro ⟨i, rfl⟩; exact h1 i, (exhaustive_iff_rationalCover h1).2 h2 e⟩, hst⟩⟩
    have h1 : ∀ i, IsExcursion x (es i) := fun i ↦ (hrange (es i)).1 ⟨i, rfl⟩
    exact ⟨⟨h1, (exhaustive_iff_rationalCover h1).1 fun e he ↦ (hrange e).2 he⟩, hst⟩]
  exact (hall.inter measurableSet_rationalCover).inter hanti

private theorem injOn_fst_ranks : InjOn Prod.fst {p : PathSeq | Ranks p.fst p.snd} :=
  fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ (hEq : _ = _) ↦ by subst hEq; exact Prod.ext rfl (Ranks.unique h₁ h₂)

/-- The existence locus `{x | ∃ es, Ranks x es}` is a Borel subset of `C(ℝ≥0, ℝ)`. -/
theorem measurableSet_exists_ranks : MeasurableSet {x : C(ℝ≥0, ℝ) | ∃ es, Ranks x es} := by
  have : PolishSpace C(ℝ≥0, ℝ) := polishSpace_continuousMap_nnreal_real
  convert measurableSet_ranks.image_of_measurable_injOn measurable_fst injOn_fst_ranks using 1
  ext x; simp

/-- The canonical excursion ranking map `ranked : C(ℝ≥0, ℝ) → ℕ → ℝ≥0 × ℝ≥0` is Borel measurable,
including on its default branch outside the existence locus. -/
@[fun_prop]
theorem measurable_ranked : Measurable ranked := by
  classical
  have : PolishSpace C(ℝ≥0, ℝ) := polishSpace_continuousMap_nnreal_real
  intro S hS
  set G : Set PathSeq := {p | Ranks p.fst p.snd}
  set E : Set C(ℝ≥0, ℝ) := {x | ∃ es, Ranks x es}
  have himg : MeasurableSet (Prod.fst '' (G ∩ Prod.snd ⁻¹' S)) :=
    (measurableSet_ranks.inter (hS.preimage measurable_snd)).image_of_measurable_injOn
      measurable_fst (injOn_fst_ranks.mono inter_subset_left)
  have hdef : MeasurableSet (if (fun _ : ℕ ↦ ((0 : ℝ≥0), (0 : ℝ≥0))) ∈ S then Eᶜ else ∅) := by
    split_ifs; exacts [measurableSet_exists_ranks.compl, MeasurableSet.empty]
  convert himg.union hdef using 1
  ext x
  by_cases hx : ∃ es, Ranks x es
  · obtain ⟨es, hes⟩ := hx
    simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, Prod.exists, hes.ranked_eq, G]
    refine ⟨fun h ↦ Or.inl ⟨x, es, ⟨hes, h⟩, rfl⟩, ?_⟩
    rintro (⟨_, es', ⟨hes', h⟩, rfl⟩ | hmem)
    · exact hes.unique hes' ▸ h
    · split_ifs at hmem; exacts [absurd ⟨es, hes⟩ hmem, False.elim hmem]
  · have hnotG : x ∉ Prod.fst '' (G ∩ Prod.snd ⁻¹' S) := by
      rintro ⟨⟨_, es'⟩, ⟨hG', -⟩, rfl⟩; exact hx ⟨es', hG'⟩
    simp only [mem_preimage, ranked_of_not_exists hx, mem_union, hnotG, false_or]
    split_ifs with h0
    · exact ⟨fun _ ↦ hx, fun _ ↦ h0⟩
    · exact ⟨fun h ↦ absurd h h0, False.elim⟩

/-- The sequence of ranked excursion durations is Borel measurable. -/
theorem measurable_duration_ranked :
    Measurable fun (x : C(ℝ≥0, ℝ)) (i : ℕ) ↦ duration (ranked x i) :=
  Measurable.of_eval fun i ↦ continuous_duration.measurable.comp
    ((measurable_pi_apply i).comp measurable_ranked)

/-- The sequence of ranked excursion areas is Borel measurable. -/
theorem measurable_area_ranked : Measurable fun (x : C(ℝ≥0, ℝ)) (i : ℕ) ↦ area x (ranked x i) :=
  Measurable.of_eval fun i ↦ continuous_area.measurable.comp
    (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_ranked))

/-! ### Concrete checks and sharpness examples -/

/-- A constant path has no finite excursions and receives the default zero ranking. -/
example (c : ℝ) :
    (∀ e, ¬ IsExcursion (ContinuousMap.const ℝ≥0 c) e) ∧
      ranked (ContinuousMap.const ℝ≥0 c) = fun _ ↦ (0, 0) := by
  have href (t : ℝ≥0) : reflected (ContinuousMap.const ℝ≥0 c) t = 0 := by
    have hmin : runningMin (ContinuousMap.const ℝ≥0 c) t = c := le_antisymm
      (runningMin_le _ (zero_le : (0 : ℝ≥0) ≤ t)) ((le_runningMin_iff _ _ _).2 fun _ _ ↦ le_rfl)
    simp [reflected, hmin]
  have hno (e : ℝ≥0 × ℝ≥0) (he : IsExcursion (ContinuousMap.const ℝ≥0 c) e) : False := by
    obtain ⟨m, hm⟩ := exists_between he.1
    exact lt_irrefl 0 (href m ▸ he.2.2.2 m hm)
  exact ⟨hno, ranked_of_not_exists fun ⟨es, hes⟩ ↦
    hno (es 0) ((Set.ext_iff.1 hes.1 (es 0)).1 (mem_range_self 0))⟩

private theorem one_sub_abs_pos {a b : ℝ≥0} {c : ℝ} {t : ℝ≥0} (ht : t ∈ Ioo a b)
    (h1 : c - 1 ≤ 2 * (a : ℝ)) (h2 : 2 * (b : ℝ) ≤ c + 1) : 0 < 1 - |2 * (t : ℝ) - c| := by
  have ht1 : (a : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.2 ht.1
  have ht2 : (t : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.2 ht.2
  linarith [abs_lt.2 (show -(1 : ℝ) < 2 * (t : ℝ) - c ∧ 2 * (t : ℝ) - c < 1 from
    ⟨by linarith, by linarith⟩)]

/-- The unit triangle tent of height `1` on `[0, 1]`, zero elsewhere, has `[0, 1]` as a finite
excursion of area `1 / 2`. -/
example :
    let tent : C(ℝ≥0, ℝ) := ⟨fun t ↦ max 0 (1 - |(2 : ℝ) * (t : ℝ) - 1|), by fun_prop⟩
    IsExcursion tent (0, 1) ∧ area tent (0, 1) = 1 / 2 := by
  intro tent
  have href := reflected_eq_self_of_nonneg (x := tent) (by simp [tent]) fun _ ↦ le_max_left _ _
  refine ⟨⟨zero_lt_one, by simp [href, tent], by simp [href, tent]; norm_num, fun _ ht ↦ by
      rw [href]; exact lt_max_of_lt_right (one_sub_abs_pos ht (by norm_num) (by norm_num))⟩, ?_⟩
  simp only [area, NNReal.coe_zero, NNReal.coe_one, href]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : Continuous fun t : ℝ ↦ tent t.toNNReal := tent.continuous.comp continuous_real_toNNReal
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (1 / 2)) (hc.intervalIntegrable (μ := volume) (1 / 2) 1)]
  have hshift : ∫ t in (1 / 2 : ℝ)..1, tent t.toNNReal =
      ∫ t in (0 : ℝ)..(1 / 2), tent (t + 1 / 2).toNNReal := by
    have h := (intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ tent t.toNNReal)
      (1 / 2 : ℝ) (a := 0) (b := 1 / 2)).symm
    norm_num at h; exact h
  rw [hshift, ← intervalIntegral.integral_add (g := fun t : ℝ ↦ tent (t + 1 / 2).toNNReal)
    (hc.intervalIntegrable (μ := volume) 0 (1 / 2))
    ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable (μ := volume) 0 (1 / 2))]
  have hsum : ∫ t in (0 : ℝ)..(1 / 2), (tent t.toNNReal + tent (t + 1 / 2).toNNReal) =
      ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht; rcases ht with ⟨ht1, ht2⟩
    simp only [tent, ContinuousMap.coe_mk, Real.coe_toNNReal t ht1,
      Real.coe_toNNReal (t + 1 / 2) (by linarith)]
    rw [abs_of_nonpos (by linarith : 2 * t - 1 ≤ 0), max_eq_right (by linarith),
      abs_of_nonneg (by linarith : 0 ≤ 2 * (t + 1 / 2) - 1), max_eq_right (by linarith)]; ring
  rw [hsum, intervalIntegral.integral_const]; norm_num

/-- Two identical positive triangles on `[0, 1]` and `[1, 2]` (zero elsewhere) form two distinct
finite excursions of equal duration `1`, so no strict ranking exists and `ranked` returns the
default zero sequence. -/
example :
    let twoTents : C(ℝ≥0, ℝ) :=
      ⟨fun t ↦ max (max 0 (1 - |(2 : ℝ) * (t : ℝ) - 1|))
        (max 0 (1 - |(2 : ℝ) * (t : ℝ) - 3|)), by fun_prop⟩
    IsExcursion twoTents (0, 1) ∧ IsExcursion twoTents (1, 2) ∧
      duration ((0 : ℝ≥0), (1 : ℝ≥0)) = duration ((1 : ℝ≥0), (2 : ℝ≥0)) ∧
      ranked twoTents = fun _ ↦ (0, 0) := by
  intro twoTents
  have href := reflected_eq_self_of_nonneg (x := twoTents) (by simp [twoTents])
    fun _ ↦ le_trans (le_max_left _ _) (le_max_left _ _)
  have h1 : twoTents 1 = 0 := by simp [twoTents]; norm_num
  have hex1 : IsExcursion twoTents (0, 1) :=
    ⟨zero_lt_one, by simp [href, twoTents], by simp [href, h1], fun _ ht ↦ by
      rw [href]; exact lt_max_of_lt_left (lt_max_of_lt_right
        (one_sub_abs_pos ht (by norm_num) (by norm_num)))⟩
  have hex2 : IsExcursion twoTents (1, 2) :=
    ⟨one_lt_two, by simp [href, h1], by simp [href, twoTents]; norm_num, fun _ ht ↦ by
      rw [href]; exact lt_max_of_lt_right (lt_max_of_lt_right
        (one_sub_abs_pos ht (by norm_num) (by norm_num)))⟩
  have hdur : duration ((0 : ℝ≥0), (1 : ℝ≥0)) = duration ((1 : ℝ≥0), (2 : ℝ≥0)) := by
    simp [duration]; norm_num
  refine ⟨hex1, hex2, hdur, ranked_of_not_exists fun ⟨es, hrange, hanti⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ : ((0 : ℝ≥0), (1 : ℝ≥0)) ∈ range es := hrange ▸ hex1
  obtain ⟨j, hj⟩ : ((1 : ℝ≥0), (2 : ℝ≥0)) ∈ range es := hrange ▸ hex2
  exact (by simp : ((0 : ℝ≥0), (1 : ℝ≥0)) ≠ ((1 : ℝ≥0), (2 : ℝ≥0)))
    (hi.symm.trans ((congrArg es (hanti.injective (by simp [hi, hj, hdur]))).trans hj))

/-- Sharpness of the subsequent-zero hypothesis in `existsUnique_isExcursion_mem_Ioo`: the linear
path `t ↦ t` has strictly positive reflection at `t = 1`, yet admits no finite excursion. -/
example :
    let lin : C(ℝ≥0, ℝ) := ⟨fun t ↦ (t : ℝ), NNReal.continuous_coe⟩
    0 < reflected lin 1 ∧ ∀ e, ¬ IsExcursion lin e := by
  intro lin
  have href := reflected_eq_self_of_nonneg (x := lin) (by simp [lin]) fun s ↦ NNReal.coe_nonneg s
  exact ⟨by simp [href, lin], fun e he ↦
    (NNReal.coe_pos.2 (lt_of_le_of_lt zero_le he.1)).ne' (by simpa [href, lin] using he.2.2.1)⟩

end TauCeti.RandomGraph
