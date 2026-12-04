/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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
* `TauCeti.eVariationStarOn_mono`, `TauCeti.AbsContStarOn.mono`, `TauCeti.IsVBGStarOn.mono`,
  `TauCeti.IsACGStarOn.mono`: the restricted variation is monotone in `E`, and the four classes
  pass to subsets;
* `TauCeti.AbsContStarOn.exists_sum_ediam_lt`: the AC* condition for families indexed by an
  arbitrary finite set of indices.
-/

public section

noncomputable section

namespace TauCeti

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Two facts about intervals of the real line -/

/-- The oscillation `Metric.ediam (F '' Icc c d)` of a function continuous on `[c, d]` is
attained: it is `dist (F s) (F t)` for two points `s, t` of `[c, d]`. -/
theorem _root_.ContinuousOn.exists_mem_Icc_ediam_image_eq {F : ℝ → ℝ} {c d : ℝ}
    (hF : ContinuousOn F (Icc c d)) (hcd : c ≤ d) :
    ∃ s ∈ Icc c d, ∃ t ∈ Icc c d,
      Metric.ediam (F '' Icc c d) = ENNReal.ofReal (dist (F s) (F t)) := by
  have hK : IsCompact (F '' Icc c d) := isCompact_Icc.image_of_continuousOn hF
  have hne : (F '' Icc c d).Nonempty := (nonempty_Icc.2 hcd).image F
  obtain ⟨s, hs, hs'⟩ := hK.sSup_mem hne
  obtain ⟨t, ht, ht'⟩ := hK.sInf_mem hne
  refine ⟨s, hs, t, ht, ?_⟩
  have hle : sInf (F '' Icc c d) ≤ sSup (F '' Icc c d) :=
    (csInf_le hK.bddBelow (mem_image_of_mem F hs)).trans
      (le_csSup hK.bddAbove (mem_image_of_mem F hs))
  rw [Real.ediam_eq hK.isBounded, Real.dist_eq, hs', ht', abs_of_nonneg (sub_nonneg.2 hle)]

/-- Intervals `[cᵢ, dᵢ] ⊆ [u, v]` with pairwise disjoint interiors have total length at most
`v - u`. -/
theorem sum_sub_le_of_pairwiseDisjoint_Ioo {ι : Type*} {s : Finset ι} {I : ι → ℝ × ℝ}
    {u v : ℝ} (huv : u ≤ v) (hI : ∀ i ∈ s, u ≤ (I i).1 ∧ (I i).1 ≤ (I i).2 ∧ (I i).2 ≤ v)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (I i).1 (I i).2) :
    ∑ i ∈ s, ((I i).2 - (I i).1) ≤ v - u := by
  have h := measure_biUnion_finset (μ := volume) hdisj fun i _ ↦ measurableSet_Ioo
  simp only [Real.volume_Ioo] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ sub_nonneg.2 (hI i hi).2.1] at h
  have hsub : (⋃ i ∈ s, Ioo (I i).1 (I i).2) ⊆ Icc u v :=
    iUnion₂_subset fun i hi ↦ Ioo_subset_Icc_self.trans (Icc_subset_Icc (hI i hi).1 (hI i hi).2.2)
  have h2 := measure_mono (μ := volume) hsub
  rw [h, Real.volume_Icc] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 huv)).1 h2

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

/-- `ACG*` passes to subsets. -/
theorem IsACGStarOn.mono (h : IsACGStarOn F E') (hE : E ⊆ E') : IsACGStarOn F E := by
  obtain ⟨hc, S, hS, hS'⟩ := h
  exact ⟨hc.mono hE, fun n ↦ S n ∩ E, by rw [← iUnion_inter, hS, inter_eq_right.2 hE],
    fun n ↦ (hS' n).mono inter_subset_left⟩

/-- The `AC*` condition for finite families indexed by an arbitrary finite set `s` of indices. -/
theorem AbsContStarOn.exists_sum_ediam_lt (h : AbsContStarOn F E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (s : Finset ℕ) (I : ℕ → ℝ × ℝ),
      (∀ i ∈ s, (I i).1 ∈ E ∧ (I i).2 ∈ E ∧ (I i).1 ≤ (I i).2) →
      (s : Set ℕ).PairwiseDisjoint (fun i ↦ Ioo (I i).1 (I i).2) →
      ∑ i ∈ s, ((I i).2 - (I i).1) < δ →
        ∑ i ∈ s, Metric.ediam (F '' Icc (I i).1 (I i).2) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h'⟩ := h ε hε
  refine ⟨δ, hδ, fun s I hI hdisj hlen ↦ ?_⟩
  set e := s.orderIsoOfFin rfl
  set J : ℕ → ℝ × ℝ := fun j ↦ if hj : j < s.card then I (e ⟨j, hj⟩) else 0
  have hJ (j : Fin s.card) : J j = I (e j) := by simp [J]
  have hsum {M : Type} [AddCommMonoid M] (g : ℝ × ℝ → M) :
      ∑ j ∈ Finset.range s.card, g (J j) = ∑ i ∈ s, g (I i) := by
    rw [Finset.sum_range, ← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e.toEquiv _ _ fun j ↦ by rw [hJ]; rfl
  have hfam : IsIntervalFamilyIn E (s.card, J) := by
    refine ⟨fun j hj ↦ ?_, fun j hj k hk hjk ↦ ?_⟩
    · have h₁ : J j = I (e ⟨j, hj⟩) := hJ ⟨j, hj⟩
      dsimp only
      rw [h₁]
      exact hI _ (e ⟨j, hj⟩).property
    have hj' : j < s.card := Finset.mem_range.1 hj
    have hk' : k < s.card := Finset.mem_range.1 hk
    have h₁ : J j = I (e ⟨j, hj'⟩) := hJ ⟨j, hj'⟩
    have h₂ : J k = I (e ⟨k, hk'⟩) := hJ ⟨k, hk'⟩
    simp only [Function.onFun, h₁, h₂]
    refine hdisj (e ⟨j, hj'⟩).property (e ⟨k, hk'⟩).property fun hek ↦ hjk ?_
    simpa using e.injective (Subtype.ext hek)
  have e₁ : ∑ j ∈ Finset.range s.card, ((J j).2 - (J j).1) = ∑ i ∈ s, ((I i).2 - (I i).1) :=
    hsum fun q ↦ q.2 - q.1
  have e₂ : ∑ j ∈ Finset.range s.card, Metric.ediam (F '' Icc (J j).1 (J j).2) =
      ∑ i ∈ s, Metric.ediam (F '' Icc (I i).1 (I i).2) :=
    hsum fun q ↦ Metric.ediam (F '' Icc q.1 q.2)
  have := h' _ hfam (by dsimp only; rw [e₁]; exact hlen)
  dsimp only at this
  rwa [e₂] at this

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
    rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
  have hFd : |Real.sin (Real.pi / d)| = 0 := by
    have : Real.pi / d = ((m + 1 : ℕ) : ℝ) * Real.pi := by
      simp only [d]; push_cast; field_simp
    rw [this, Real.sin_nat_mul_pi, abs_zero]
  have hle := Metric.edist_le_ediam_of_mem (mem_image_of_mem
    (fun x ↦ |Real.sin (Real.pi / x)|) hx) (mem_image_of_mem _ (right_mem_Icc.2 hcd))
  rw [edist_dist, Real.dist_eq, hFx, hFd, sub_zero, abs_one] at hle
  exact (hle.trans_lt hlt).false

/-- Two intervals `uIoc s t` and `uIoc s' t'` inside `[c, d]` and `[c', d']` are disjoint when the
open intervals `(c, d)` and `(c', d')` are. -/
private lemma disjoint_uIoc_of_disjoint_Ioo {c d c' d' s t s' t' : ℝ} (hs : s ∈ Icc c d)
    (ht : t ∈ Icc c d) (hs' : s' ∈ Icc c' d') (ht' : t' ∈ Icc c' d')
    (h : Disjoint (Ioo c d) (Ioo c' d')) : Disjoint (uIoc s t) (uIoc s' t') := by
  refine disjoint_left.2 fun z hz hz' ↦ ?_
  have h₁ : c < z := (le_inf hs.1 ht.1).trans_lt hz.1
  have h₂ : z ≤ d := hz.2.trans (sup_le hs.2 ht.2)
  have h₃ : c' < z := (le_inf hs'.1 ht'.1).trans_lt hz'.1
  have h₄ : z ≤ d' := hz'.2.trans (sup_le hs'.2 ht'.2)
  have hm : max c c' < z := max_lt h₁ h₃
  have hm₁ : (max c c' + z) / 2 ∈ Ioo c d := ⟨by linarith [le_max_left c c'], by linarith⟩
  have hm₂ : (max c c' + z) / 2 ∈ Ioo c' d' := ⟨by linarith [le_max_right c c'], by linarith⟩
  exact disjoint_left.1 h hm₁ hm₂

/-- A function `AC*` on `[a, b]`, `a ≤ b`, is absolutely continuous on `[a, b]` in Mathlib's
sense. -/
theorem AbsContStarOn.absolutelyContinuousOnInterval (hab : a ≤ b)
    (h : AbsContStarOn F (Icc a b)) : AbsolutelyContinuousOnInterval F a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h'⟩ := h ε hε
  refine ⟨δ, hδ, fun p hp hlen ↦ ?_⟩
  rw [AbsolutelyContinuousOnInterval.disjWithin, uIcc_of_le hab] at hp
  set I : ℕ → ℝ × ℝ := fun i ↦ (min (p.2 i).1 (p.2 i).2, max (p.2 i).1 (p.2 i).2)
  have hfam : IsIntervalFamilyIn (Icc a b) (p.1, I) := by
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
    · obtain ⟨s, hs, t, ht, heq⟩ := ContinuousOn.exists_mem_Icc_ediam_image_eq
        (hcont.mono (Icc_subset_Icc (hp.1 i hi).1.1 (hp.1 i hi).2.1.2)) (hp.1 i hi).2.2
      exact ⟨(s, t), fun _ ↦ ⟨hs, ht, heq⟩⟩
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

/-- **On intervals, `AC*` is absolute continuity.** For `a ≤ b`, `F` is `AC*` on `[a, b]` iff it
is absolutely continuous on `[a, b]` in Mathlib's sense. -/
theorem absContStarOn_Icc_iff (hab : a ≤ b) :
    AbsContStarOn F (Icc a b) ↔ AbsolutelyContinuousOnInterval F a b :=
  ⟨AbsContStarOn.absolutelyContinuousOnInterval hab,
    fun h ↦ uIcc_of_le hab ▸ AbsolutelyContinuousOnInterval.absContStarOn_uIcc h⟩

/-- In a family with endpoints in `E`, the intervals other than the one reaching furthest to the
right whose left endpoints lie in `[u, w)` lie in `[u, w]`. -/
private lemma snd_le_of_fst_lt {n : ℕ} {I : ℕ → ℝ × ℝ}
    (hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint fun i ↦ Ioo (I i).1 (I i).2)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) {w : ℝ} (hiw : (I i).1 < w)
    (hjw : (I j).1 < w) (hji : (I i).2 ≤ (I j).2) : (I i).2 ≤ w := by
  by_contra hw
  have hm₀ : w < (I i).2 := not_le.1 hw
  have hm : max (I i).1 (I j).1 < w := max_lt hiw hjw
  have hm₁ : (max (I i).1 (I j).1 + w) / 2 ∈ Ioo (I i).1 (I i).2 :=
    ⟨by linarith [le_max_left (I i).1 (I j).1], by linarith [hm₀]⟩
  have hm₂ : (max (I i).1 (I j).1 + w) / 2 ∈ Ioo (I j).1 (I j).2 :=
    ⟨by linarith [le_max_right (I i).1 (I j).1], by linarith [hm₀]⟩
  exact disjoint_left.1 (hdisj (Finset.mem_range.2 hi) (Finset.mem_range.2 hj) hij) hm₁ hm₂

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
    exact ⟨(hs i hi).1, (hp.1 i hin).2.2,
      snd_le_of_fst_lt hp.2 hin hjn hij (hs i hi).2 (hs j hj).2 (hjmax i hi)⟩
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

end TauCeti
