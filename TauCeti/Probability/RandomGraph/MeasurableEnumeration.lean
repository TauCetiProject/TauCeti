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
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.PathInf
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.Compact
import TauCeti.Data.Real.Supremum
import TauCeti.Order.WellFounded.Range

/-!
# Measurable enumeration of excursions of reflected continuous paths

For `x : C(ℝ≥0, ℝ)`, its running minimum is
`runningMin x t = (Cadlag.ofContinuous x).pathInf 0 t = sInf (x '' Icc 0 t)` and its reflection
above the running minimum is `reflected x t = x t - runningMin x t`. A finite excursion `(l, r)`
satisfies `l < r`, `reflected x l = reflected x r = 0`, and `0 < reflected x t` on `(l, r)`, with
`duration (l, r) = (r : ℝ) - l` and
`area x (l, r) = ∫ t in Ioc (l : ℝ) r, reflected x t.toNNReal`.

## Main results

* `TauCeti.RandomGraph.dist_restrict_reflectedPath_le`, `TauCeti.RandomGraph.continuous_reflected`:
  `2`-Lipschitz reflection on every `[0, T]` and joint continuity in `(x, t)`.
* `TauCeti.RandomGraph.runningMin_eq_of_forall_Ioo_reflected_pos`,
  `TauCeti.RandomGraph.IsExcursion.runningMin_eq`, `TauCeti.RandomGraph.IsExcursion.disjoint_Ioo`,
  `TauCeti.RandomGraph.countable_isExcursion`,
  `TauCeti.RandomGraph.existsUnique_isExcursion_mem_Ioo`: excursion geometry and countability.
* `TauCeti.RandomGraph.integrableOn_reflected_Ioc`, `TauCeti.RandomGraph.area_pos_iff`,
  `TauCeti.RandomGraph.IsExcursion.area_pos`, `TauCeti.RandomGraph.continuous_area`: finiteness,
  positivity, and joint continuity of areas.
* `TauCeti.RandomGraph.Ranks.unique`, `TauCeti.RandomGraph.measurableSet_exists_ranks`,
  `TauCeti.RandomGraph.measurable_ranked`: uniqueness of strict rankings and Lusin–Souslin Borel
  measurability of the existence locus and canonical ranking `ranked`.
* `TauCeti.RandomGraph.measurable_duration_ranked`,
  `TauCeti.RandomGraph.measurable_area_ranked`: Borel measurability of the ranked durations and
  areas, obtained by composing `ranked` with the continuous `duration` and `area` functionals.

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

/-- The running minimum of a continuous path `x : C(ℝ≥0, ℝ)` over `[0, t]`. -/
def runningMin (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ :=
  (Cadlag.ofContinuous x).pathInf 0 t

/-- The running minimum over `[0, t]` equals `sInf (x '' Icc 0 t)`. -/
theorem runningMin_eq_sInf (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    runningMin x t = sInf (x '' Icc 0 t) := by
  rw [runningMin, Cadlag.pathInf_def, Cadlag.coe_ofContinuous]

/-- The height of a continuous path `x : C(ℝ≥0, ℝ)` above its running minimum. -/
def reflected (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ := x t - runningMin x t

/-- The running minimum on `[0, t]` is attained at some time in `[0, t]`. -/
theorem exists_runningMin_eq (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ∃ s ∈ Icc 0 t, runningMin x t = x s :=
  runningMin_eq_sInf x t ▸
    isCompact_Icc.exists_sInf_image_eq (nonempty_Icc.2 zero_le) x.continuous.continuousOn

/-- The running minimum at `t` lies below `x s` for every `s ≤ t`. -/
theorem runningMin_le (x : C(ℝ≥0, ℝ)) {s t : ℝ≥0} (hst : s ≤ t) : runningMin x t ≤ x s := by
  simpa [runningMin] using (Cadlag.ofContinuous x).pathInf_le zero_le hst

/-- Lower bounds on `runningMin x t` match uniform lower bounds on `x` over `[0, t]`. -/
theorem le_runningMin_iff (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) (c : ℝ) :
    c ≤ runningMin x t ↔ ∀ s ≤ t, c ≤ x s := by
  simpa [runningMin] using
    (Cadlag.ofContinuous x).le_pathInf_iff (zero_le : (0 : ℝ≥0) ≤ t) (a := c)

/-- At time `0`, the running minimum equals `x 0`. -/
@[simp] theorem runningMin_zero (x : C(ℝ≥0, ℝ)) : runningMin x 0 = x 0 := by
  simp [runningMin]

/-- The running minimum is antitone in time. -/
theorem runningMin_antitone (x : C(ℝ≥0, ℝ)) : Antitone (runningMin x) := fun s t hst ↦
  (Cadlag.ofContinuous x).antitoneOn_pathInf_right 0 (zero_le : (0 : ℝ≥0) ≤ s)
    (zero_le : (0 : ℝ≥0) ≤ t) hst

/-- The reflected path is everywhere nonnegative. -/
theorem reflected_nonneg (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) : 0 ≤ reflected x t :=
  sub_nonneg.2 (runningMin_le x le_rfl)

/-- At time `0`, the reflected path vanishes. -/
@[simp] theorem reflected_zero (x : C(ℝ≥0, ℝ)) : reflected x 0 = 0 := by simp [reflected]

/-- The reflection vanishes at `t` precisely when `x t` equals the running minimum. -/
@[simp] theorem reflected_eq_zero_iff (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    reflected x t = 0 ↔ x t = runningMin x t := sub_eq_zero

/-- The running minimum is `1`-Lipschitz with respect to the uniform norm on `[0, t]`. -/
theorem abs_runningMin_sub_le {x y : C(ℝ≥0, ℝ)} {t : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ t, |x s - y s| ≤ C) : |runningMin x t - runningMin y t| ≤ C := by
  rw [runningMin_eq_sInf, runningMin_eq_sInf]
  exact Real.abs_sInf_image_sub_sInf_image_le_of_abs_le ((abs_nonneg _).trans (h 0 zero_le))
    fun s hs ↦ h s hs.2

/-- The reflection is `2`-Lipschitz with respect to the uniform norm on `[0, t]`. -/
theorem abs_reflected_sub_le {x y : C(ℝ≥0, ℝ)} {t : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ t, |x s - y s| ≤ C) : |reflected x t - reflected y t| ≤ 2 * C := by
  rw [show reflected x t - reflected y t = (x t - y t) - (runningMin x t - runningMin y t) by
    simp only [reflected]; ring]
  linarith [abs_sub (x t - y t) (runningMin x t - runningMin y t),
    h t le_rfl, abs_runningMin_sub_le h]

/-- The running minimum is jointly continuous in the path and the time parameter. -/
theorem continuous_runningMin : Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ runningMin p.fst p.snd := by
  have hEq : (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ runningMin p.fst p.snd) =
      fun p ↦ sInf ((fun s : ℝ≥0 ↦ p.fst (p.snd * s)) '' Icc 0 1) := by
    ext ⟨x, t⟩
    have himg : (fun s : ℝ≥0 ↦ x (t * s)) '' Icc 0 1 = x '' Icc 0 t := by
      rw [← image_image,
        Set.image_mul_left_Icc (zero_le : (0 : ℝ≥0) ≤ t) (zero_le_one : (0 : ℝ≥0) ≤ 1),
        mul_zero, mul_one]
    rw [runningMin_eq_sInf, himg]
  rw [hEq]
  exact isCompact_Icc.continuous_sInf (f := fun (p : C(ℝ≥0, ℝ) × ℝ≥0) (s : ℝ≥0) ↦ p.fst (p.snd * s))
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd)))

/-- The running minimum of a continuous path is continuous in time. -/
theorem continuous_runningMin_apply (x : C(ℝ≥0, ℝ)) : Continuous (runningMin x) :=
  continuous_runningMin.comp (continuous_const.prodMk continuous_id)

/-- The reflected height is jointly continuous in the path and the time parameter. -/
theorem continuous_reflected : Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ reflected p.fst p.snd :=
  continuous_eval.sub continuous_runningMin

/-- The reflected height of a continuous path is continuous in time. -/
theorem continuous_reflected_apply (x : C(ℝ≥0, ℝ)) : Continuous (reflected x) :=
  x.continuous.sub (continuous_runningMin_apply x)

/-- The reflected trajectory bundled as a continuous path in `C(ℝ≥0, ℝ)`. -/
def reflectedPath (x : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨reflected x, continuous_reflected_apply x⟩

/-- Evaluating `reflectedPath x` at `t` gives `reflected x t`. -/
@[simp] theorem reflectedPath_apply (x : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    reflectedPath x t = reflected x t := (rfl)

/-- A continuous path equals its reflection if and only if it starts at `0` and stays
nonnegative. -/
theorem reflectedPath_eq_self_iff (x : C(ℝ≥0, ℝ)) :
    reflectedPath x = x ↔ x 0 = 0 ∧ ∀ t, 0 ≤ x t := by
  refine ⟨fun h ↦ ⟨?_, fun t ↦ ?_⟩, fun ⟨h0, hnonneg⟩ ↦ ContinuousMap.ext fun t ↦ ?_⟩
  · have h0 := DFunLike.congr_fun h 0
    simpa using h0.symm
  · have ht : reflected x t = x t := DFunLike.congr_fun h t
    exact ht ▸ reflected_nonneg x t
  · have hmin : runningMin x t = 0 :=
      le_antisymm ((runningMin_le x (zero_le : (0 : ℝ≥0) ≤ t)).trans_eq h0)
        ((le_runningMin_iff x t 0).2 fun s _ ↦ hnonneg s)
    simp [reflected, hmin]

/-- The reflection operator is continuous on `C(ℝ≥0, ℝ)` in the compact-open topology. -/
theorem continuous_reflectedPath : Continuous reflectedPath :=
  ContinuousMap.continuous_of_continuous_uncurry reflectedPath continuous_reflected

/-- On every compact initial interval `[0, T]`, reflection is `2`-Lipschitz in the uniform norm. -/
theorem dist_restrict_reflectedPath_le (x y : C(ℝ≥0, ℝ)) (T : ℝ≥0) :
    dist ((reflectedPath x).restrict (Icc 0 T)) ((reflectedPath y).restrict (Icc 0 T)) ≤
      2 * dist (x.restrict (Icc 0 T)) (y.restrict (Icc 0 T)) :=
  (ContinuousMap.dist_le (by positivity)).2 fun t ↦ by
    simpa [Real.dist_eq] using abs_reflected_sub_le (t := t.val) fun s hs ↦ by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist
        (f := x.restrict (Icc 0 T)) (g := y.restrict (Icc 0 T)) ⟨s, zero_le, hs.trans t.property.2⟩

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

/-- The duration of `(l, r)` is strictly positive if and only if `l < r`. -/
theorem duration_pos_iff (e : ℝ≥0 × ℝ≥0) : 0 < duration e ↔ e.fst < e.snd :=
  sub_pos.trans NNReal.coe_lt_coe

/-- Every finite excursion has strictly positive duration. -/
theorem IsExcursion.duration_pos {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e) :
    0 < duration e := (duration_pos_iff e).2 he.1

/-- On a closed interval `[l, r]` whose open interior has strictly positive reflection, the
running minimum is constant and equals `runningMin x l`. -/
theorem runningMin_eq_of_forall_Ioo_reflected_pos {x : C(ℝ≥0, ℝ)} {l r : ℝ≥0}
    (hpos : ∀ s ∈ Ioo l r, 0 < reflected x s) {t : ℝ≥0} (ht : t ∈ Icc l r) :
    runningMin x t = runningMin x l := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hlr
  · rw [le_antisymm ht.2 ht.1]
  · have hIco : ∀ u ∈ Ico l r, runningMin x u = runningMin x l := fun u hu ↦ by
      apply le_antisymm (runningMin_antitone x hu.1)
      by_contra! hlt
      obtain ⟨s, hs, hEq⟩ := exists_runningMin_eq x u
      have hls : l < s := by by_contra! hsl; linarith [runningMin_le x hsl]
      exact (hpos s ⟨hls, hs.2.trans_lt hu.2⟩).ne' ((reflected_eq_zero_iff x s).2
        (le_antisymm (hEq ▸ runningMin_antitone x hs.2) (runningMin_le x le_rfl)))
    exact (isClosed_eq (continuous_runningMin_apply x) continuous_const).closure_subset_iff.2
      hIco (closure_Ico hlr.ne ▸ ht)

/-- The running minimum is constant throughout the closed interval of a finite excursion. -/
theorem IsExcursion.runningMin_eq {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e)
    {t : ℝ≥0} (ht : t ∈ Icc e.fst e.snd) : runningMin x t = x e.fst := by
  rw [runningMin_eq_of_forall_Ioo_reflected_pos he.2.2.2 ht,
    ← (reflected_eq_zero_iff x e.fst).1 he.2.1]

/-- At both endpoints of a finite excursion, the path takes the same value. -/
theorem IsExcursion.apply_snd_eq {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e) :
    x e.snd = x e.fst := by
  rw [(reflected_eq_zero_iff x e.snd).1 he.2.2.1, he.runningMin_eq (right_mem_Icc.2 he.1.le)]

/-- Two intervals on which `reflected x` vanishes at both endpoints and is strictly positive on
the open interior coincide as soon as their interiors share a point. -/
theorem eq_of_reflected_eq_zero_of_mem_Ioo {x : C(ℝ≥0, ℝ)} {e₁ e₂ : ℝ≥0 × ℝ≥0}
    (hl₁ : reflected x e₁.fst = 0) (hr₁ : reflected x e₁.snd = 0)
    (hpos₁ : ∀ s ∈ Ioo e₁.fst e₁.snd, 0 < reflected x s)
    (hl₂ : reflected x e₂.fst = 0) (hr₂ : reflected x e₂.snd = 0)
    (hpos₂ : ∀ s ∈ Ioo e₂.fst e₂.snd, 0 < reflected x s)
    {t : ℝ≥0} (ht₁ : t ∈ Ioo e₁.fst e₁.snd) (ht₂ : t ∈ Ioo e₂.fst e₂.snd) : e₁ = e₂ := by
  refine Prod.ext (by_contra fun hne ↦ ?_) (by_contra fun hne ↦ ?_)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hpos₁ e₂.fst ⟨hlt, ht₂.1.trans ht₁.2⟩).ne' hl₂
    · exact (hpos₂ e₁.fst ⟨hgt, ht₁.1.trans ht₂.2⟩).ne' hl₁
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hpos₂ e₁.snd ⟨ht₂.1.trans ht₁.2, hlt⟩).ne' hr₁
    · exact (hpos₁ e₂.snd ⟨ht₁.1.trans ht₂.2, hgt⟩).ne' hr₂

/-- Two finite excursions whose interiors meet must coincide. -/
theorem IsExcursion.eq_of_mem_Ioo {x : C(ℝ≥0, ℝ)} {e₁ e₂ : ℝ≥0 × ℝ≥0}
    (h₁ : IsExcursion x e₁) (h₂ : IsExcursion x e₂) {t : ℝ≥0}
    (ht₁ : t ∈ Ioo e₁.fst e₁.snd) (ht₂ : t ∈ Ioo e₂.fst e₂.snd) : e₁ = e₂ :=
  eq_of_reflected_eq_zero_of_mem_Ioo h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₂.2.1 h₂.2.2.1 h₂.2.2.2 ht₁ ht₂

/-- Distinct finite excursions have disjoint open interiors. -/
theorem IsExcursion.disjoint_Ioo {x : C(ℝ≥0, ℝ)} {e₁ e₂ : ℝ≥0 × ℝ≥0}
    (h₁ : IsExcursion x e₁) (h₂ : IsExcursion x e₂) (hne : e₁ ≠ e₂) :
    Disjoint (Ioo e₁.fst e₁.snd) (Ioo e₂.fst e₂.snd) :=
  Set.disjoint_left.2 fun _ ht₁ ht₂ ↦ hne (h₁.eq_of_mem_Ioo h₂ ht₁ ht₂)

/-- The set of finite excursions of any continuous path is countable. -/
theorem countable_isExcursion (x : C(ℝ≥0, ℝ)) : {e | IsExcursion x e}.Countable :=
  Set.PairwiseDisjoint.countable_of_isOpen (s := fun e : ℝ≥0 × ℝ≥0 ↦ Ioo e.fst e.snd)
    (fun _ h₁ _ h₂ hne ↦ h₁.disjoint_Ioo h₂ hne) (fun _ _ ↦ isOpen_Ioo)
    fun _ he ↦ nonempty_Ioo.2 he.1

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

/-- The excursion area over `(e.fst, e.snd]` is strictly positive if and only if `e.fst < e.snd`
and `reflected x` is strictly positive somewhere in `[e.fst, e.snd]`. -/
theorem area_pos_iff (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) :
    0 < area x e ↔ e.fst < e.snd ∧ ∃ t ∈ Icc e.fst e.snd, 0 < reflected x t := by
  constructor
  · intro hpos
    have hlt : e.fst < e.snd := lt_of_not_ge fun hle ↦ hpos.ne' (area_eq_zero_of_le x hle)
    refine ⟨hlt, ?_⟩
    by_contra! hle
    have h0 : area x e = 0 := setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      le_antisymm (hle t.toNNReal ⟨(Real.le_toNNReal_iff_coe_le
        ((NNReal.coe_nonneg e.fst).trans ht.1.le)).2 ht.1.le,
        Real.toNNReal_le_iff_le_coe.2 ht.2⟩) (reflected_nonneg x _)
    exact hpos.ne' h0
  · rintro ⟨hlt, t, ht, hpos⟩
    have hlt' : (e.fst : ℝ) < (e.snd : ℝ) := NNReal.coe_lt_coe.2 hlt
    rw [area, ← intervalIntegral.integral_of_le hlt'.le]
    exact intervalIntegral.integral_pos hlt'
      ((continuous_reflected_apply x).comp continuous_real_toNNReal).continuousOn
      (fun s _ ↦ reflected_nonneg x s.toNNReal)
      ⟨(t : ℝ), ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩, by simpa using hpos⟩

/-- Every finite excursion has strictly positive area. -/
theorem IsExcursion.area_pos {x : C(ℝ≥0, ℝ)} {e : ℝ≥0 × ℝ≥0} (he : IsExcursion x e) :
    0 < area x e :=
  let ⟨m, hm⟩ := exists_between he.1
  (area_pos_iff x e).2 ⟨he.1, m, Ioo_subset_Icc_self hm, he.2.2.2 m hm⟩

private theorem area_eq_intervalIntegral_max (x : C(ℝ≥0, ℝ)) (e : ℝ≥0 × ℝ≥0) :
    area x e = ∫ t : ℝ in (e.fst : ℝ)..((max e.fst e.snd : ℝ≥0) : ℝ), reflected x t.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 (le_max_left _ _)), area]
  rcases le_total e.fst e.snd with hle | hle
  · rw [max_eq_right hle]
  · rw [max_eq_left hle, Ioc_eq_empty_of_le (NNReal.coe_le_coe.2 hle), Ioc_self]

/-- The excursion area is jointly continuous in the path and both finite endpoints, including
coincident (and reversed) endpoints. -/
theorem continuous_area : Continuous fun p : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0) ↦ area p.fst p.snd := by
  set f : (C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) → ℝ → ℝ := fun p t ↦ reflected p.fst t.toNNReal
  have hf : Continuous f.uncurry := continuous_reflected.comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hsplit : (fun p : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0) ↦ area p.fst p.snd) =
      fun p ↦ (∫ t : ℝ in (0 : ℝ)..((max p.snd.fst p.snd.snd : ℝ≥0) : ℝ), f p t) -
        ∫ t : ℝ in (0 : ℝ)..(p.snd.fst : ℝ), f p t := by
    ext ⟨x, e⟩
    have hc : Continuous (f (x, e)) := (continuous_reflected_apply x).comp continuous_real_toNNReal
    rw [area_eq_intervalIntegral_max,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  rw [hsplit]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hf
      (NNReal.continuous_coe.comp ((continuous_fst.comp continuous_snd).max
        (continuous_snd.comp continuous_snd)))).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hf
      (NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)))

/-! ### Strictly decreasing ranking and uniqueness -/

/-- A sequence `es : ℕ → ℝ≥0 × ℝ≥0` strictly ranks all finite excursions of `x` if its range is
precisely `{e | IsExcursion x e}` and its durations are strictly decreasing. -/
def Ranks (x : C(ℝ≥0, ℝ)) (es : ℕ → ℝ≥0 × ℝ≥0) : Prop :=
  range es = {e | IsExcursion x e} ∧ StrictAnti fun i ↦ duration (es i)

/-- Whenever a strict ranking of all finite excursions exists, it is unique. -/
theorem Ranks.unique {x : C(ℝ≥0, ℝ)} {es₁ es₂ : ℕ → ℝ≥0 × ℝ≥0}
    (h₁ : Ranks x es₁) (h₂ : Ranks x es₂) : es₁ = es₂ :=
  (StrictAnti.comp_range_inj_of_wellFoundedLT (d := duration) h₁.2 h₂.2).1
    (h₁.1.trans h₂.1.symm)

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

/-! ### Borel measurability of the excursion ranking -/

example : PolishSpace C(ℝ≥0, ℝ) := inferInstance

private theorem forall_Ioo_reflected_pos_iff (x : C(ℝ≥0, ℝ)) (l r : ℝ≥0) :
    (∀ t ∈ Ioo l r, 0 < reflected x t) ↔
      ∀ a b : ℚ, l < (a : ℝ).toNNReal → (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal →
        (b : ℝ).toNNReal < r →
          0 < sInf (reflected x '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal) := by
  refine ⟨fun h a b hla hab hbr ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨t, ht, hEq, -⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
      (nonempty_Icc.2 hab) (continuous_reflected_apply x).continuousOn
    exact hEq.symm ▸ h t ⟨hla.trans_le ht.1, ht.2.trans_lt hbr⟩
  · obtain ⟨a, -, hla, hat⟩ := (NNReal.lt_iff_exists_rat_btwn l t).1 ht.1
    obtain ⟨b, -, htb, hbr⟩ := (NNReal.lt_iff_exists_rat_btwn t r).1 ht.2
    have hpos := h a b hla (hat.trans htb).le hbr
    obtain ⟨u, -, hEq, hle⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
      (nonempty_Icc.2 (hat.trans htb).le) (continuous_reflected_apply x).continuousOn
    exact (hEq ▸ hpos).trans_le (hle t ⟨hat.le, htb.le⟩)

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
  have hcond : MeasurableSet {p : PathPair | p.snd.fst < (a : ℝ).toNNReal ∧
      (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal ∧ (b : ℝ).toNNReal < p.snd.snd} :=
    ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
      (isOpen_const.inter (isOpen_lt continuous_const
        (continuous_snd.comp continuous_snd)))).measurableSet
  have hinf : Continuous fun p : PathPair ↦
      sInf (reflected p.fst '' Icc (a : ℝ).toNNReal (b : ℝ).toNNReal) :=
    (isCompact_Icc.continuous_sInf (f := reflected) continuous_reflected).comp continuous_fst
  exact hcond.compl.union (isOpen_lt continuous_const hinf).measurableSet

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
    obtain ⟨u, hu, hEq⟩ := isCompact_Icc.exists_sInf_image_eq
      (nonempty_Icc.2 hqm) (continuous_reflected_apply x).continuousOn
    have hu0 : reflected x u = 0 := hEq.symm.trans hinf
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
  · obtain ⟨q, -, hql, hqr⟩ := (NNReal.lt_iff_exists_rat_btwn e.fst e.snd).1 he.1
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
    have hinf : Continuous fun p : PathSeq ↦
        sInf (reflected p.fst '' Icc (q : ℝ).toNNReal (m : ℝ≥0)) :=
      (isCompact_Icc.continuous_sInf (f := reflected) continuous_reflected).comp continuous_fst
    exact (MeasurableSet.const ((q : ℝ).toNNReal ≤ m)).inter
      (isClosed_eq hinf continuous_const).measurableSet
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
  convert measurableSet_ranks.image_of_measurable_injOn measurable_fst injOn_fst_ranks using 1
  ext x; simp

/-- The canonical excursion ranking map `ranked : C(ℝ≥0, ℝ) → ℕ → ℝ≥0 × ℝ≥0` is Borel measurable,
including on its default branch outside the existence locus. -/
@[fun_prop]
theorem measurable_ranked : Measurable ranked := by
  classical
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

/-- The unit triangle tent of height `1` on `[0, 1]`, zero elsewhere, has `[0, 1]` as a finite
excursion of area `1 / 2`. -/
example :
    let tent : C(ℝ≥0, ℝ) := ⟨fun t ↦ max 0 (1 - |(2 : ℝ) * (t : ℝ) - 1|), by fun_prop⟩
    IsExcursion tent (0, 1) ∧ area tent (0, 1) = 1 / 2 := by
  intro tent
  have href : ∀ t, reflected tent t = tent t := DFunLike.congr_fun
    ((reflectedPath_eq_self_iff tent).2 ⟨by simp [tent], fun _ ↦ le_max_left _ _⟩)
  refine ⟨⟨zero_lt_one, by simp [href, tent], by simp [href, tent]; norm_num, fun t ht ↦ by
      rw [href]; refine lt_max_of_lt_right (sub_pos.2 (abs_lt.2 ⟨?_, ?_⟩))
      · linarith [show (0 : ℝ) < (t : ℝ) by simpa using NNReal.coe_lt_coe.2 ht.1]
      · linarith [show (t : ℝ) < 1 by simpa using NNReal.coe_lt_coe.2 ht.2]⟩, ?_⟩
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
  have href : ∀ t, reflected twoTents t = twoTents t :=
    DFunLike.congr_fun ((reflectedPath_eq_self_iff twoTents).2
      ⟨by simp [twoTents], fun _ ↦ le_trans (le_max_left _ _) (le_max_left _ _)⟩)
  have h1 : twoTents 1 = 0 := by simp [twoTents]; norm_num
  have hex1 : IsExcursion twoTents (0, 1) :=
    ⟨zero_lt_one, by simp [href, twoTents], by simp [href, h1], fun t ht ↦ by
      rw [href]; refine lt_max_of_lt_left (lt_max_of_lt_right (sub_pos.2 (abs_lt.2 ⟨?_, ?_⟩)))
      · linarith [show (0 : ℝ) < (t : ℝ) by simpa using NNReal.coe_lt_coe.2 ht.1]
      · linarith [show (t : ℝ) < 1 by simpa using NNReal.coe_lt_coe.2 ht.2]⟩
  have hex2 : IsExcursion twoTents (1, 2) :=
    ⟨one_lt_two, by simp [href, h1], by simp [href, twoTents]; norm_num, fun t ht ↦ by
      rw [href]; refine lt_max_of_lt_right (lt_max_of_lt_right (sub_pos.2 (abs_lt.2 ⟨?_, ?_⟩)))
      · linarith [show (1 : ℝ) < (t : ℝ) by simpa using NNReal.coe_lt_coe.2 ht.1]
      · linarith [show (t : ℝ) < 2 by simpa using NNReal.coe_lt_coe.2 ht.2]⟩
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
  have href : ∀ t, reflected lin t = lin t :=
    DFunLike.congr_fun ((reflectedPath_eq_self_iff lin).2 ⟨by simp [lin], NNReal.coe_nonneg⟩)
  exact ⟨by simp [href, lin], fun e he ↦
    (NNReal.coe_pos.2 (lt_of_le_of_lt zero_le he.1)).ne' (by simpa [href, lin] using he.2.2.1)⟩

end TauCeti.RandomGraph
