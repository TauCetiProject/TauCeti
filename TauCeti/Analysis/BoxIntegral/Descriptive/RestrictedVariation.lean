/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Order.Interval.Set.UnorderedInterval
import TauCeti.Topology.EMetricSpace.Bounded

/-!
# Restricted variation: the classes VB*, VBG*, AC* and ACG*

For a function `F : ℝ → ℝ` and an arbitrary set `E ⊆ ℝ`, a *family of intervals with endpoints
in `E`* is a finite family of nonoverlapping closed intervals `[cᵢ, dᵢ]` with `cᵢ, dᵢ ∈ E`,
encoded as in Mathlib's `AbsolutelyContinuousOnInterval` by a length `n` and endpoint pairs
(`TauCeti.IsIntervalFamilyIn`). The oscillation of `F` on `[c, d]` is
`Metric.ediam (F '' Icc c d)`; it sees `F` on all of `[c, d]`, not only on `E`.

* The *restricted variation* `TauCeti.eVariationStarOn F E` is the supremum of the oscillation
  sums over families with endpoints in `E`; `F` is VB* on `E` when it is finite.
* `F` is *VBG** on `E` (`TauCeti.IsVBGStarOn`) when `E` is a countable union of sets on which `F`
  is VB*.
* `F` is *AC** on `E` (`TauCeti.AbsContStarOn`) when the oscillation sums of families with
  endpoints in `E` tend to `0` with their total length.
* `F` is *ACG** on `E` (`TauCeti.IsACGStarOn`) when it is continuous on `E` and `E` is a
  countable union of sets on which `F` is AC*.

These are the classes of A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph
Series 5, AMS 1994, Chapter V, Definitions 4.2 and 4.4, pp. 82–83, and of B. S. Thomson,
*Real Functions*, LNM 1170, Springer 1985, §40, p. 93.

## Main results

* `TauCeti.not_absContStarOn_spikes`: the spikes `|sin (π / x)|`, which vanish on
  `{0} ∪ {1/(n+1)}`, are not AC* there;
* `TauCeti.absContStarOn_Icc_iff`: on an interval `[a, b]`, AC* is Mathlib's absolute continuity
  `AbsolutelyContinuousOnInterval`;
* `TauCeti.AbsContStarOn.eVariationStarOn_ne_top`: a function continuous on `[a, b]` and AC* on
  `E ⊆ [a, b]` is VB* on `E`;
* `TauCeti.AbsContStarOn.isVBGStarOn`, `TauCeti.IsACGStarOn.isVBGStarOn`: AC* and ACG* functions
  are VBG*;
* `TauCeti.eVariationStarOn_mono`, `TauCeti.AbsContStarOn.mono`, `TauCeti.IsVBGStarOn.mono`,
  `TauCeti.IsACGStarOn.mono`: the restricted variation is monotone in `E`, and the four classes
  pass to subsets;
* `TauCeti.IsVBGStarOn.iUnion`: `VBG*` passes to countable unions;
* `TauCeti.sum_ediam_image_Icc_le_eVariationStarOn`, `TauCeti.AbsContStarOn.exists_sum_ediam_lt`:
  the bound by the restricted variation, and the AC* condition, for families indexed by an
  arbitrary finite set of indices;
* `TauCeti.eVariationStarOn_add_le_union`: the restricted variation is superadditive over sets one
  of which lies to the left of the other;
* `TauCeti.eVariationOn_le_eVariationStarOn`: the variation on `E` is at most the restricted
  variation;
* `TauCeti.AbsContStarOn.of_ediam_le_lintegral`: `F` is AC* on `E` if its oscillation on every
  interval `[c, d]` with endpoints in `E` is at most the integral over `[c, d]` of a fixed function
  with finite integral;
* `TauCeti.AbsContStarOn.of_ediam_le`: `F` is AC* on `E` if its oscillation on every interval
  `[c, d]` with endpoints in `E` is at most `K (d - c)`;
* `Set.Subsingleton.absContStarOn`: every function is AC* on a set with at most one point;
* `TauCeti.IsACGStarOn.of_subset_iUnion`: a function continuous on `E` is ACG* on `E` if countably
  many sets on which it is AC* cover `E`.
-/

public section

noncomputable section

namespace TauCeti

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Families of intervals and the four classes -/

/-- The finite families of nonoverlapping closed intervals with endpoints in `E`, encoded as in
Mathlib's `AbsolutelyContinuousOnInterval`: a length `n` and endpoint pairs `I i`, `i < n`. -/
@[expose] def IsIntervalFamilyIn (E : Set ℝ) (p : ℕ × (ℕ → ℝ × ℝ)) : Prop :=
  (∀ i < p.1, (p.2 i).1 ∈ E ∧ (p.2 i).2 ∈ E ∧ (p.2 i).1 ≤ (p.2 i).2) ∧
    (Finset.range p.1 : Set ℕ).PairwiseDisjoint fun i ↦ Ioo (p.2 i).1 (p.2 i).2

/-- The restricted variation of `F` on `E`: the supremum, over finite families of
nonoverlapping intervals with endpoints in `E`, of the sum of the oscillations of `F` on those
intervals, valued in `ℝ≥0∞`. The oscillation on `[c, d]` sees `F` on all of `[c, d]`, not only on
`E`. -/
@[expose] def eVariationStarOn (F : ℝ → ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : {p : ℕ × (ℕ → ℝ × ℝ) // IsIntervalFamilyIn E p},
    ∑ i ∈ Finset.range p.val.1, Metric.ediam (F '' Icc (p.val.2 i).1 (p.val.2 i).2)

/-- `F` is of generalized bounded variation in the restricted sense (`VBG*`) on `E`: `E` is a
countable union of sets on each of which the restricted variation of `F` is finite. -/
@[expose] def IsVBGStarOn (F : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∃ S : ℕ → Set ℝ, ⋃ n, S n = E ∧ ∀ n, eVariationStarOn F (S n) ≠ ⊤

/-- `F` is absolutely continuous in the restricted sense (`AC*`) on `E`: for every `ε > 0` there
is `δ > 0` such that every finite family of nonoverlapping intervals with endpoints in `E` and
total length `< δ` has sum of oscillations of `F` `< ε`. -/
@[expose] def AbsContStarOn (F : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : ℕ × (ℕ → ℝ × ℝ), IsIntervalFamilyIn E p →
    ∑ i ∈ Finset.range p.1, ((p.2 i).2 - (p.2 i).1) < δ →
      ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2) < ENNReal.ofReal ε

/-- `F` is generalized absolutely continuous in the restricted sense (`ACG*`) on `E`: `F` is
continuous on `E` and `E` is a countable union of sets on each of which `F` is `AC*`. -/
@[expose] def IsACGStarOn (F : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ContinuousOn F E ∧ ∃ S : ℕ → Set ℝ, ⋃ n, S n = E ∧ ∀ n, AbsContStarOn F (S n)

variable {F : ℝ → ℝ} {a b : ℝ} {E E' : Set ℝ} {p : ℕ × (ℕ → ℝ × ℝ)}

/-- Finite restricted variation gives generalized bounded variation, using a constant cover. -/
theorem IsVBGStarOn.of_eVariationStarOn_ne_top (h : eVariationStarOn F E ≠ ⊤) :
    IsVBGStarOn F E :=
  ⟨fun _ ↦ E, iUnion_const E, fun _ ↦ h⟩

/-- A continuous function that is `AC*` is `ACG*`, using a constant cover. -/
theorem AbsContStarOn.isACGStarOn (h : AbsContStarOn F E) (hc : ContinuousOn F E) :
    IsACGStarOn F E :=
  ⟨hc, fun _ ↦ E, iUnion_const E, fun _ ↦ h⟩

/-- A family with endpoints in `E` has endpoints in every superset of `E`. -/
theorem IsIntervalFamilyIn.mono (hp : IsIntervalFamilyIn E p) (hE : E ⊆ E') :
    IsIntervalFamilyIn E' p :=
  ⟨fun i hi ↦ ⟨hE (hp.1 i hi).1, hE (hp.1 i hi).2.1, (hp.1 i hi).2.2⟩, hp.2⟩

/-- The oscillation sum of a family with endpoints in `E` is at most the restricted variation. -/
theorem sum_ediam_le_eVariationStarOn (hp : IsIntervalFamilyIn E p) :
    ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2) ≤
      eVariationStarOn F E :=
  le_iSup (fun q : {q : ℕ × (ℕ → ℝ × ℝ) // IsIntervalFamilyIn E q} ↦
    ∑ i ∈ Finset.range q.val.1, Metric.ediam (F '' Icc (q.val.2 i).1 (q.val.2 i).2)) ⟨p, hp⟩

/-- The restricted variation is at most `c` iff every family with endpoints in `E` has oscillation
sum at most `c`. -/
theorem eVariationStarOn_le_iff {c : ℝ≥0∞} :
    eVariationStarOn F E ≤ c ↔ ∀ p, IsIntervalFamilyIn E p →
      ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2) ≤ c :=
  iSup_le_iff.trans Subtype.forall

/-- The restricted variation is nondecreasing in the set. -/
theorem eVariationStarOn_mono (hE : E ⊆ E') : eVariationStarOn F E ≤ eVariationStarOn F E' :=
  eVariationStarOn_le_iff.2 fun _ hp ↦ sum_ediam_le_eVariationStarOn (hp.mono hE)

/-- `AC*` passes to subsets. -/
theorem AbsContStarOn.mono (h : AbsContStarOn F E') (hE : E ⊆ E') : AbsContStarOn F E :=
  fun ε hε ↦ (h ε hε).imp fun _ ⟨hδ, h'⟩ ↦ ⟨hδ, fun p hp ↦ h' p (hp.mono hE)⟩

/-- `VBG*` passes to subsets. -/
theorem IsVBGStarOn.mono (h : IsVBGStarOn F E') (hE : E ⊆ E') : IsVBGStarOn F E := by
  obtain ⟨S, hS, hS'⟩ := h
  refine ⟨fun n ↦ S n ∩ E, by rw [← iUnion_inter, hS, inter_eq_right.2 hE], fun n ↦ ?_⟩
  exact ne_top_of_le_ne_top (hS' n) (eVariationStarOn_mono inter_subset_left)

/-- **`VBG*` passes to countable unions.** -/
theorem IsVBGStarOn.iUnion {ι : Type*} [Countable ι] {S : ι → Set ℝ}
    (h : ∀ i, IsVBGStarOn F (S i)) : IsVBGStarOn F (⋃ i, S i) := by
  choose T hT hT' using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- No family has endpoints in `∅`, except the empty one.
    rw [iUnion_of_empty]
    refine .of_eVariationStarOn_ne_top (ne_top_of_le_ne_top ENNReal.zero_ne_top
      (eVariationStarOn_le_iff.2 fun p hp ↦ ?_))
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · simp [h0]
    · exact absurd (hp.1 0 h0).1 (notMem_empty _)
  -- Enumerate the countably many pieces `T i n` by `ℕ`.
  obtain ⟨g, hg⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨fun k ↦ T (g k).1 (g k).2, ?_, fun k ↦ hT' _ _⟩
  rw [hg.iUnion_comp fun q ↦ T q.1 q.2, iUnion_prod']
  exact iUnion_congr hT

/-- `ACG*` passes to subsets. -/
theorem IsACGStarOn.mono (h : IsACGStarOn F E') (hE : E ⊆ E') : IsACGStarOn F E := by
  obtain ⟨hc, S, hS, hS'⟩ := h
  exact ⟨hc.mono hE, fun n ↦ S n ∩ E, by rw [← iUnion_inter, hS, inter_eq_right.2 hE],
    fun n ↦ (hS' n).mono inter_subset_left⟩

/-- A finite family of nonoverlapping intervals with endpoints in `E`, indexed by an arbitrary
finite set `s`, can be renumbered as a family in the sense of `IsIntervalFamilyIn`, with the same
sums over its intervals. -/
private theorem exists_isIntervalFamilyIn_sum_eq {ι : Type*} {s : Finset ι} {I : ι → ℝ × ℝ}
    (hI : ∀ i ∈ s, (I i).1 ∈ E ∧ (I i).2 ∈ E ∧ (I i).1 ≤ (I i).2)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (I i).1 (I i).2) :
    ∃ p, IsIntervalFamilyIn E p ∧ ∀ {M : Type} [AddCommMonoid M] (g : ℝ × ℝ → M),
      ∑ j ∈ Finset.range p.1, g (p.2 j) = ∑ i ∈ s, g (I i) := by
  classical
  set e := s.equivFin.symm
  set J : ℕ → ℝ × ℝ := fun j ↦ if hj : j < s.card then I (e ⟨j, hj⟩) else 0
  have hJ (j : Fin s.card) : J j = I (e j) := by simp [J]
  refine ⟨(s.card, J), ⟨fun j hj ↦ ?_, fun j hj k hk hjk ↦ ?_⟩, fun g ↦ ?_⟩
  · have h₁ : J j = I (e ⟨j, hj⟩) := hJ ⟨j, hj⟩
    dsimp only
    rw [h₁]
    exact hI _ (e ⟨j, hj⟩).property
  · have hj' : j < s.card := Finset.mem_range.1 hj
    have hk' : k < s.card := Finset.mem_range.1 hk
    have h₁ : J j = I (e ⟨j, hj'⟩) := hJ ⟨j, hj'⟩
    have h₂ : J k = I (e ⟨k, hk'⟩) := hJ ⟨k, hk'⟩
    simp only [Function.onFun, h₁, h₂]
    refine hdisj (e ⟨j, hj'⟩).property (e ⟨k, hk'⟩).property fun hek ↦ hjk ?_
    simpa using e.injective (Subtype.ext hek)
  · rw [Finset.sum_range, ← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e _ _ fun j ↦ congrArg g (hJ j)

/-- The oscillation sum of a finite family of nonoverlapping intervals with endpoints in `E`,
indexed by an arbitrary finite set, is at most the restricted variation. -/
theorem sum_ediam_image_Icc_le_eVariationStarOn {ι : Type*} {s : Finset ι} {I : ι → ℝ × ℝ}
    (hI : ∀ i ∈ s, (I i).1 ∈ E ∧ (I i).2 ∈ E ∧ (I i).1 ≤ (I i).2)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (I i).1 (I i).2) :
    ∑ i ∈ s, Metric.ediam (F '' Icc (I i).1 (I i).2) ≤ eVariationStarOn F E := by
  obtain ⟨p, hp, hsum⟩ := exists_isIntervalFamilyIn_sum_eq hI hdisj
  rw [← hsum fun q ↦ Metric.ediam (F '' Icc q.1 q.2)]
  exact sum_ediam_le_eVariationStarOn hp

/-- The oscillation of `F` on an interval `[c, d]` with endpoints in `E` is at most the restricted
variation. -/
theorem ediam_image_Icc_le_eVariationStarOn {c d : ℝ} (hc : c ∈ E) (hd : d ∈ E) :
    Metric.ediam (F '' Icc c d) ≤ eVariationStarOn F E := by
  rcases lt_or_ge d c with hdc | hcd
  · simp [Icc_eq_empty_of_lt hdc]
  simpa using sum_ediam_image_Icc_le_eVariationStarOn (F := F) (s := {()}) (I := fun _ ↦ (c, d))
    (fun _ _ ↦ ⟨hc, hd, hcd⟩) (by simp)

/-- **The restricted variation is superadditive.** If no point of `s` is greater than a point of
`t`, the restricted variations on `s` and on `t` add up to at most the restricted variation on
`s ∪ t`. For the identity function on `s = {0}` and `t = {1}`, each singleton has zero
restricted variation while the union admits the interval `[0, 1]` of oscillation one. -/
theorem eVariationStarOn_add_le_union {s t : Set ℝ} (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    eVariationStarOn F s + eVariationStarOn F t ≤ eVariationStarOn F (s ∪ t) := by
  have hne (E : Set ℝ) : Nonempty {p // IsIntervalFamilyIn E p} :=
    ⟨(0, fun _ ↦ 0), by simp [IsIntervalFamilyIn]⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_
  have hpq (i : ℕ) (hi : i < p.1) (j : ℕ) (hj : j < q.1) :
      Disjoint (Ioo (p.2 i).1 (p.2 i).2) (Ioo (q.2 j).1 (q.2 j).2) :=
    disjoint_left.2 fun _ hx hx' ↦
      (hx'.1.trans hx.2).not_ge (h _ (hp.1 i hi).2.1 _ (hq.1 j hj).1)
  have := sum_ediam_image_Icc_le_eVariationStarOn (F := F) (E := s ∪ t)
    (s := (Finset.range p.1).disjSum (Finset.range q.1)) (I := Sum.elim p.2 q.2) ?_ ?_
  · simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] using this
  · rintro (i | j) hi
    · have := hp.1 i (by simpa using hi)
      exact ⟨.inl this.1, .inl this.2.1, this.2.2⟩
    · have := hq.1 j (by simpa using hi)
      exact ⟨.inr this.1, .inr this.2.1, this.2.2⟩
  · rintro (i | i) hi (j | j) hj hij
    · exact hp.2 (by simpa using hi) (by simpa using hj) (by simpa using hij)
    · exact hpq i (by simpa using hi) j (by simpa using hj)
    · exact (hpq j (by simpa using hj) i (by simpa using hi)).symm
    · exact hq.2 (by simpa using hi) (by simpa using hj) (by simpa using hij)

/-- If `F` has finite restricted variation on `E`, there is a monotone function `w` on the line
such that `|F y - F x| ≤ w x - w y` for `x ∈ E` and `y ≤ x`, unless `y` lies to the left of all
of `E`. -/
theorem exists_monotone_abs_sub_le_of_eVariationStarOn_ne_top (h : eVariationStarOn F E ≠ ∞) :
    ∃ w : ℝ → ℝ, Monotone w ∧
      ∀ u ∈ E, ∀ x ∈ E, ∀ y ∈ Icc u x, |F y - F x| ≤ w x - w y := by
  let W (y : ℝ) : ℝ≥0∞ := ⨆ u ∈ E ∩ Iic y, eVariationStarOn F (E ∩ Iic u)
  have hfin (y : ℝ) : W y ≠ ∞ :=
    ne_top_of_le_ne_top h (iSup₂_le fun _ _ ↦ eVariationStarOn_mono inter_subset_left)
  have hmono : Monotone W := fun y z hyz ↦ biSup_mono fun _ hu ↦ ⟨hu.1, hu.2.trans hyz⟩
  refine ⟨fun y ↦ (W y).toReal, fun y z hyz ↦ ENNReal.toReal_mono (hfin z) (hmono hyz),
    fun u₀ hu₀ x hx y hy ↦ ?_⟩
  have hW : W y + edist (F y) (F x) ≤ W x := by
    rw [ENNReal.biSup_add (show (E ∩ Iic y).Nonempty from ⟨u₀, hu₀, hy.1⟩)]
    refine iSup₂_le fun u hu ↦ ?_
    have hux : u ≤ x := hu.2.trans hy.2
    calc eVariationStarOn F (E ∩ Iic u) + edist (F y) (F x)
        ≤ eVariationStarOn F (E ∩ Iic u) + eVariationStarOn F {u, x} := by
          gcongr
          exact (Metric.edist_le_ediam_of_mem (mem_image_of_mem F (mem_Icc.2 ⟨hu.2, hy.2⟩))
            (mem_image_of_mem F (right_mem_Icc.2 hux))).trans
              (ediam_image_Icc_le_eVariationStarOn (by simp) (by simp))
      _ ≤ eVariationStarOn F (E ∩ Iic u ∪ {u, x}) :=
          eVariationStarOn_add_le_union <| by
            rintro a ha b (rfl | rfl)
            exacts [ha.2, ha.2.trans hux]
      _ ≤ eVariationStarOn F (E ∩ Iic x) := eVariationStarOn_mono <| by
          rintro a (ha | rfl | rfl)
          exacts [⟨ha.1, ha.2.trans hux⟩, ⟨hu.1, hux⟩, ⟨hx, le_rfl⟩]
      _ ≤ W x := le_iSup₂_of_le x ⟨hx, le_rfl⟩ le_rfl
  have := ENNReal.toReal_mono (hfin x) hW
  rw [ENNReal.toReal_add (hfin y) (edist_ne_top _ _), ← dist_edist, Real.dist_eq] at this
  exact le_sub_iff_add_le'.2 this

/-- The variation of `F` on `E`, which only sees the values on `E`, is at most the restricted
variation. -/
theorem eVariationOn_le_eVariationStarOn : eVariationOn F E ≤ eVariationStarOn F E := by
  refine iSup_le fun ⟨n, u, hu, huE⟩ ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (sum_ediam_image_Icc_le_eVariationStarOn (s := Finset.range n) (I := fun i ↦ (u i, u (i + 1)))
      (fun i _ ↦ ⟨huE i, huE (i + 1), hu i.le_succ⟩)
      ((Monotone.pairwise_disjoint_on_Ioo_succ hu).set_pairwise _))
  exact Metric.edist_le_ediam_of_mem (mem_image_of_mem F (right_mem_Icc.2 (hu i.le_succ)))
    (mem_image_of_mem F (left_mem_Icc.2 (hu i.le_succ)))

/-- The `AC*` condition for finite families indexed by an arbitrary finite set `s` of indices. -/
theorem AbsContStarOn.exists_sum_ediam_lt {ι : Type*} (h : AbsContStarOn F E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (s : Finset ι) (I : ι → ℝ × ℝ),
      (∀ i ∈ s, (I i).1 ∈ E ∧ (I i).2 ∈ E ∧ (I i).1 ≤ (I i).2) →
      (s : Set ι).PairwiseDisjoint (fun i ↦ Ioo (I i).1 (I i).2) →
      ∑ i ∈ s, ((I i).2 - (I i).1) < δ →
        ∑ i ∈ s, Metric.ediam (F '' Icc (I i).1 (I i).2) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h'⟩ := h ε hε
  refine ⟨δ, hδ, fun s I hI hdisj hlen ↦ ?_⟩
  obtain ⟨p, hp, hsum⟩ := exists_isIntervalFamilyIn_sum_eq hI hdisj
  rw [← hsum fun q ↦ q.2 - q.1] at hlen
  rw [← hsum fun q ↦ Metric.ediam (F '' Icc q.1 q.2)]
  exact h' p hp hlen

/-- If the oscillation of `F` on every interval `[c, d]` with endpoints in `E` is at most the
integral over `[c, d]` of a fixed function with finite integral, then `F` is `AC*` on `E`. -/
theorem AbsContStarOn.of_ediam_le_lintegral {g : ℝ → ℝ≥0∞} (hg : ∫⁻ x, g x ≠ ∞)
    (h : ∀ c ∈ E, ∀ d ∈ E, c ≤ d → Metric.ediam (F '' Icc c d) ≤ ∫⁻ x in Icc c d, g x) :
    AbsContStarOn F E := by
  intro ε hε
  obtain ⟨δ, hδ, hg'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨δ', hδ', hδδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  refine ⟨δ', NNReal.coe_pos.2 (ENNReal.coe_pos.1 hδ'), fun p hp hlen ↦ ?_⟩
  have hnonneg : ∀ i ∈ Finset.range p.1, 0 ≤ (p.2 i).2 - (p.2 i).1 := fun i hi ↦
    sub_nonneg.2 (hp.1 i (Finset.mem_range.1 hi)).2.2
  refine lt_of_le_of_lt ?_ (hg' (⋃ i ∈ Finset.range p.1, Ioo (p.2 i).1 (p.2 i).2) ?_)
  · rw [lintegral_biUnion_finset hp.2 fun _ _ ↦ measurableSet_Ioo]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := hp.1 i (Finset.mem_range.1 hi)
    rw [setLIntegral_congr Ioo_ae_eq_Icc]
    exact h _ hi'.1 _ hi'.2.1 hi'.2.2
  · refine (measure_biUnion_finset_le _ _).trans_lt (lt_of_le_of_lt ?_ hδδ')
    simp only [Real.volume_Ioo]
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hlen.le

/-- If the oscillation of `F` on every interval `[c, d]` with endpoints in `E` is at most
`K (d - c)`, then `F` is `AC*` on `E`. -/
theorem AbsContStarOn.of_ediam_le {K : NNReal}
    (h : ∀ c ∈ E, ∀ d ∈ E, c ≤ d → Metric.ediam (F '' Icc c d) ≤ K * ENNReal.ofReal (d - c)) :
    AbsContStarOn F E := by
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨ε / (K + 1), by positivity, fun p hp hlen ↦ ?_⟩
  have hnonneg : ∀ i ∈ Finset.range p.1, 0 ≤ (p.2 i).2 - (p.2 i).1 := fun i hi ↦
    sub_nonneg.2 (hp.1 i (Finset.mem_range.1 hi)).2.2
  calc ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)
      ≤ ∑ i ∈ Finset.range p.1, K * ENNReal.ofReal ((p.2 i).2 - (p.2 i).1) :=
        Finset.sum_le_sum fun i hi ↦
          have hi' := hp.1 i (Finset.mem_range.1 hi)
          h _ hi'.1 _ hi'.2.1 hi'.2.2
    _ = ENNReal.ofReal (K * ∑ i ∈ Finset.range p.1, ((p.2 i).2 - (p.2 i).1)) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg hnonneg,
          ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        rw [lt_div_iff₀ hK] at hlen
        linarith [Finset.sum_nonneg hnonneg]

/-- Every function is `AC*` on a set with at most one point. -/
theorem _root_.Set.Subsingleton.absContStarOn (hE : E.Subsingleton) : AbsContStarOn F E :=
  .of_ediam_le (K := 0) fun c hc d hd _ ↦ by simp [hE hc hd]

/-- A function continuous on `E` is `ACG*` on `E` if `E` is covered by countably many sets on each
of which it is `AC*`. -/
theorem IsACGStarOn.of_subset_iUnion {ι : Type*} [Countable ι] {S : ι → Set ℝ}
    (hc : ContinuousOn F E) (hE : E ⊆ ⋃ i, S i) (hS : ∀ i, AbsContStarOn F (S i)) :
    IsACGStarOn F E := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty, subset_empty_iff] at hE
    exact (hE ▸ subsingleton_empty : E.Subsingleton).absContStarOn.isACGStarOn hc
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine ⟨hc, fun n ↦ S (e n) ∩ E, ?_, fun n ↦ (hS _).mono inter_subset_left⟩
  rw [← iUnion_inter, he.iUnion_comp S, inter_eq_right.2 hE]

/-- **Sanity check of the definition.** The spikes `|sin (π / x)|` vanish on
`E = {0} ∪ {1/(n+1)}`, but they are not `AC*` on `E`: the intervals `[1/(n+2), 1/(n+1)]` have
endpoints in `E`, small length for large `n`, and oscillation `1` each. A definition by increments
`|F d - F c|` instead of oscillations would accept this function. -/
theorem not_absContStarOn_spikes :
    ¬ AbsContStarOn (fun x ↦ |Real.sin (Real.pi / x)|)
      (insert 0 (Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))) := by
  intro h
  obtain ⟨δ, hδ, h'⟩ := h 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  set c : ℝ := 1 / (((m + 1 : ℕ) : ℝ) + 1)
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hc : c = 1 / ((m : ℝ) + 2) := by simp only [c]; push_cast; ring
  have hcd : c ≤ d := by
    rw [hc]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hfam : IsIntervalFamilyIn (insert 0 (Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)))
      (1, fun _ ↦ (c, d)) :=
    ⟨fun _ _ ↦ ⟨Or.inr ⟨m + 1, rfl⟩, Or.inr ⟨m, rfl⟩, hcd⟩, by simp⟩
  have hd : d < δ := (one_div_lt (by positivity) hδ).2 (by linarith)
  have hlen : ∑ _i ∈ Finset.range (1, fun _ : ℕ ↦ (c, d)).1, (d - c) < δ := by
    simp only [Finset.range_one, Finset.sum_singleton]
    linarith [show 0 < c by positivity]
  have hlt := h' _ hfam hlen
  simp only [Finset.range_one, Finset.sum_singleton] at hlt
  set x : ℝ := 1 / ((m : ℝ) + 3 / 2)
  have hx₁ : c ≤ x := by
    rw [hc]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hx₂ : x ≤ d := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hx : x ∈ Icc c d := ⟨hx₁, hx₂⟩
  have hFx : |Real.sin (Real.pi / x)| = 1 := by
    have : Real.pi / x = ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      simp only [x]; push_cast; field_simp; ring
    rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    simp [abs_pow]
  have hFd : |Real.sin (Real.pi / d)| = 0 := by
    have : Real.pi / d = ((m + 1 : ℕ) : ℝ) * Real.pi := by
      simp only [d]; push_cast; field_simp
    rw [this, Real.sin_nat_mul_pi, abs_zero]
  have hle := Metric.edist_le_ediam_of_mem (mem_image_of_mem
    (fun x ↦ |Real.sin (Real.pi / x)|) hx) (mem_image_of_mem _ (right_mem_Icc.2 hcd))
  simp only [edist_dist, Real.dist_eq, hFx, hFd] at hle
  norm_num at hle hlt
  exact (hle.trans_lt hlt).false

/-- A function `AC*` on `uIcc a b` is absolutely continuous there in Mathlib's sense. -/
theorem AbsContStarOn.absolutelyContinuousOnInterval
    (h : AbsContStarOn F (uIcc a b)) : AbsolutelyContinuousOnInterval F a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h'⟩ := h ε hε
  refine ⟨δ, hδ, fun p hp hlen ↦ ?_⟩
  rw [AbsolutelyContinuousOnInterval.disjWithin] at hp
  set I : ℕ → ℝ × ℝ := fun i ↦ (min (p.2 i).1 (p.2 i).2, max (p.2 i).1 (p.2 i).2)
  have hfam : IsIntervalFamilyIn (uIcc a b) (p.1, I) := by
    refine ⟨fun i hi ↦ ?_, hp.2.mono fun i ↦ Ioo_subset_Ioc_self⟩
    obtain ⟨h₁, h₂⟩ := hp.1 i (Finset.mem_range.2 hi)
    exact ⟨⟨le_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2⟩,
      ⟨h₁.1.trans (le_max_left _ _), max_le h₁.2 h₂.2⟩, min_le_max⟩
  have hlen' : ∑ i ∈ Finset.range p.1, ((I i).2 - (I i).1) < δ := by
    simpa only [I, max_sub_min_eq_abs', Real.dist_eq] using hlen
  have hle : ENNReal.ofReal (∑ i ∈ Finset.range p.1, dist (F (p.2 i).1) (F (p.2 i).2)) ≤
      ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (I i).1 (I i).2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← edist_dist]
    exact Metric.edist_le_ediam_of_mem (mem_image_of_mem F ⟨min_le_left _ _, le_max_left _ _⟩)
      (mem_image_of_mem F ⟨min_le_right _ _, le_max_right _ _⟩)
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (hle.trans_lt (h' _ hfam hlen'))

/-- A function absolutely continuous on `uIcc a b` in Mathlib's sense is `AC*` there. -/
theorem _root_.AbsolutelyContinuousOnInterval.absContStarOn_uIcc
    (h : AbsolutelyContinuousOnInterval F a b) : AbsContStarOn F (uIcc a b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIcc_comm]
    exact this h.symm (le_of_not_ge hab)
  rw [uIcc_of_le hab]
  intro ε hε
  have hcont : ContinuousOn F (Icc a b) := by simpa [uIcc_of_le hab] using h.continuousOn
  obtain ⟨δ, hδ, h'⟩ := (absolutelyContinuousOnInterval_iff F a b).1 h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p hp hlen ↦ ?_⟩
  have hex (i : ℕ) : ∃ q : ℝ × ℝ, i < p.1 → q.1 ∈ Icc (p.2 i).1 (p.2 i).2 ∧
      q.2 ∈ Icc (p.2 i).1 (p.2 i).2 ∧ Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2) =
        ENNReal.ofReal (dist (F q.1) (F q.2)) := by
    by_cases hi : i < p.1
    · have hcont' := hcont.mono (Icc_subset_Icc (hp.1 i hi).1.1 (hp.1 i hi).2.1.2)
      obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, heq⟩ :=
        (isCompact_Icc.image_of_continuousOn hcont').exists_mem_ediam_eq_edist
          ((nonempty_Icc.2 (hp.1 i hi).2.2).image F)
      exact ⟨(s, t), fun _ ↦ ⟨hs, ht, by simpa only [edist_dist] using heq⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose q hq using hex
  have hE : (p.1, q) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
    rw [AbsolutelyContinuousOnInterval.disjWithin, uIcc_of_le hab]
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have hi' := Finset.mem_range.1 hi
      exact ⟨Icc_subset_Icc (hp.1 i hi').1.1 (hp.1 i hi').2.1.2 (hq i hi').1,
        Icc_subset_Icc (hp.1 i hi').1.1 (hp.1 i hi').2.1.2 (hq i hi').2.1⟩
    · have hi' := Finset.mem_range.1 hi
      have hj' := Finset.mem_range.1 hj
      exact disjoint_uIoc_of_disjoint_Ioo (hq i hi').1 (hq i hi').2.1 (hq j hj').1
        (hq j hj').2.1 (hp.2 hi hj hij)
  have hlen' : ∑ i ∈ Finset.range p.1, dist (q i).1 (q i).2 < δ :=
    (Finset.sum_le_sum fun i hi ↦ Real.dist_le_of_mem_Icc (hq i (Finset.mem_range.1 hi)).1
      (hq i (Finset.mem_range.1 hi)).2.1).trans_lt hlen
  have hlt := h' _ hE hlen'
  calc ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)
      = ∑ i ∈ Finset.range p.1, ENNReal.ofReal (dist (F (q i).1) (F (q i).2)) :=
        Finset.sum_congr rfl fun i hi ↦ (hq i (Finset.mem_range.1 hi)).2.2
    _ = ENNReal.ofReal (∑ i ∈ Finset.range p.1, dist (F (q i).1) (F (q i).2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

/-- On an unordered interval, `AC*` is absolute continuity in Mathlib's sense. -/
theorem absContStarOn_uIcc_iff :
    AbsContStarOn F (uIcc a b) ↔ AbsolutelyContinuousOnInterval F a b :=
  ⟨AbsContStarOn.absolutelyContinuousOnInterval,
    AbsolutelyContinuousOnInterval.absContStarOn_uIcc⟩

/-- **On intervals, `AC*` is absolute continuity.** For `a ≤ b`, `F` is `AC*` on `[a, b]` iff it
is absolutely continuous on `[a, b]` in Mathlib's sense. -/
theorem absContStarOn_Icc_iff (hab : a ≤ b) :
    AbsContStarOn F (Icc a b) ↔ AbsolutelyContinuousOnInterval F a b := by
  simpa only [uIcc_of_le hab] using (absContStarOn_uIcc_iff (F := F) (a := a) (b := b))

/-- In a family with endpoints in `E ⊆ [a, b]`, the intervals whose left endpoints lie in a
window `[u, w)` of length `< δ` have oscillation sum at most `1 + ediam (F '' Icc a b)`, when the
families with endpoints in `E` of total length `< δ` have oscillation sum `< 1`. -/
private lemma sum_ediam_le_one_add {n : ℕ} {I : ℕ → ℝ × ℝ} (hp : IsIntervalFamilyIn E (n, I))
    (hE : E ⊆ Icc a b) {δ : ℝ} (h' : ∀ (s : Finset ℕ) (I : ℕ → ℝ × ℝ),
      (∀ i ∈ s, (I i).1 ∈ E ∧ (I i).2 ∈ E ∧ (I i).1 ≤ (I i).2) →
      (s : Set ℕ).PairwiseDisjoint (fun i ↦ Ioo (I i).1 (I i).2) →
      ∑ i ∈ s, ((I i).2 - (I i).1) < δ →
        ∑ i ∈ s, Metric.ediam (F '' Icc (I i).1 (I i).2) < ENNReal.ofReal 1)
    {u w : ℝ} (huw : w - u < δ) {s : Finset ℕ} (hsn : s ⊆ Finset.range n)
    (hs : ∀ i ∈ s, u ≤ (I i).1 ∧ (I i).1 < w) :
    ∑ i ∈ s, Metric.ediam (F '' Icc (I i).1 (I i).2) ≤ 1 + Metric.ediam (F '' Icc a b) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact bot_le
  obtain ⟨j, hj, hjmax⟩ := s.exists_max_image (fun i ↦ (I i).2) hne
  have hjn : j < n := Finset.mem_range.1 (hsn hj)
  have hsub : s.erase j ⊆ Finset.range n := (Finset.erase_subset j s).trans hsn
  have hsmall : ∑ i ∈ s.erase j, ((I i).2 - (I i).1) < δ := by
    refine (sum_sub_le_of_pairwiseDisjoint_Ioo (u := u) (v := w) ((hs j hj).1.trans (hs j hj).2.le)
      (fun i hi ↦ ?_) (hp.2.subset hsub)).trans_lt huw
    obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
    have hin : i < n := Finset.mem_range.1 (hsn hi)
    have hsep := Ioo_disjoint_Ioo.1 (hp.2 (hsn hi) (hsn hj) hij)
    rw [min_eq_left (hjmax i hi)] at hsep
    exact ⟨(hs i hi).1, (hp.1 i hin).2.2,
      hsep.trans (max_le (hs i hi).2.le (hs j hj).2.le)⟩
  have hlt := h' (s.erase j) I (fun i hi ↦ hp.1 i (Finset.mem_range.1 (hsub hi)))
    (hp.2.subset hsub) hsmall
  rw [← Finset.add_sum_erase s _ hj, add_comm (1 : ℝ≥0∞)]
  refine add_le_add (Metric.ediam_mono (image_mono (Icc_subset_Icc (hE (hp.1 j hjn).1).1
    (hE (hp.1 j hjn).2.1).2))) ?_
  simpa using hlt.le

/-- **`AC*` gives `VB*`.** A function continuous on `[a, b]` and `AC*` on a subset `E` of
`[a, b]` has finite restricted variation on `E`. -/
theorem AbsContStarOn.eVariationStarOn_ne_top (hF : ContinuousOn F (Icc a b))
    (hE : E ⊆ Icc a b) (h : AbsContStarOn F E) : eVariationStarOn F E ≠ ⊤ := by
  obtain ⟨δ, hδ, h'⟩ := h.exists_sum_ediam_lt one_pos
  set M := Metric.ediam (F '' Icc a b)
  have hM : M ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.1 (isCompact_Icc.image_of_continuousOn hF).isBounded
  set η := δ / 2
  have hη : 0 < η := half_pos hδ
  have hηδ : η < δ := half_lt_self hδ
  set N := ⌊(b - a) / η⌋₊ + 1
  refine ne_top_of_le_ne_top (b := N * (1 + M))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM⟩))
    (eVariationStarOn_le_iff.2 fun ⟨n, I⟩ hp ↦ ?_)
  set κ : ℕ → ℕ := fun i ↦ ⌊((I i).1 - a) / η⌋₊
  have hκ : ∀ i ∈ Finset.range n, κ i ∈ Finset.range N := fun i hi ↦ by
    have h₁ := hE (hp.1 i (Finset.mem_range.1 hi)).1
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (by linarith [h₁.2]) hη.le)))
  rw [← Finset.sum_fiberwise_of_maps_to hκ]
  refine (Finset.sum_le_sum fun (k : ℕ) _ ↦ sum_ediam_le_one_add hp hE h' (u := a + k * η)
    (w := a + (k + 1) * η) (by linarith) (Finset.filter_subset (fun i ↦ κ i = k) _)
    fun i hi ↦ ?_).trans_eq ?_
  · obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.1 hi
    have ha := (hE (hp.1 i (Finset.mem_range.1 hi₁)).1).1
    have hk₁ : (k : ℝ) ≤ ((I i).1 - a) / η := hi₂ ▸ Nat.floor_le (div_nonneg (by linarith) hη.le)
    have hk₂ : ((I i).1 - a) / η < k + 1 := hi₂ ▸ Nat.lt_floor_add_one _
    rw [le_div_iff₀ hη] at hk₁
    rw [div_lt_iff₀ hη] at hk₂
    constructor <;> linarith
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`AC*` gives `VBG*`.** A function `AC*` on `E` is `VBG*` on `E`. -/
theorem AbsContStarOn.isVBGStarOn (h : AbsContStarOn F E) : IsVBGStarOn F E := by
  obtain ⟨δ, hδ, h'⟩ := h 1 one_pos
  -- on the part of `E` in each cell `[k η, (k + 1) η)`, `η = δ / 2`, the variation is at most `1`
  have hη : 0 < δ / 2 := half_pos hδ
  rw [← inter_univ E, ← iUnion_Ico_zsmul hη, inter_iUnion]
  refine IsVBGStarOn.iUnion fun k : ℤ ↦ .of_eVariationStarOn_ne_top ?_
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eVariationStarOn_le_iff.2 fun p hp ↦ (h' p (hp.mono inter_subset_left) ?_).le)
  refine (sum_sub_le_of_pairwiseDisjoint_Ioo (u := k • (δ / 2)) (v := (k + 1) • (δ / 2))
    (by simp only [zsmul_eq_mul]; push_cast; linarith) (fun i hi ↦ ?_) hp.2).trans_lt
    (by simp only [zsmul_eq_mul]; push_cast; linarith)
  obtain ⟨h₁, h₂, h₃⟩ := hp.1 i (Finset.mem_range.1 hi)
  exact ⟨h₁.2.1, h₃, h₂.2.2.le⟩

/-- **`ACG*` gives `VBG*`.** -/
theorem IsACGStarOn.isVBGStarOn (h : IsACGStarOn F E) : IsVBGStarOn F E := by
  obtain ⟨-, S, hS, hS'⟩ := h
  rw [← hS]
  exact IsVBGStarOn.iUnion fun n ↦ (hS' n).isVBGStarOn

end TauCeti
