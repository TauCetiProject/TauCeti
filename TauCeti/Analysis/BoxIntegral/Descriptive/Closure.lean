/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation

/-!
# VB* and AC* pass to the closure

Let `F : ℝ → ℝ` be continuous on `[a, b]` and `E ⊆ [a, b]`. Then the restricted variation of `F`
on the closure of `E` equals its restricted variation on `E`, and `F` is AC* on the closure of `E`
as soon as it is AC* on `E`. The endpoints of a family of intervals with endpoints in the closure
of `E` are moved to nearby points of `E` by a map that preserves the order of the finitely many
endpoints, so that the moved intervals are still nonoverlapping; uniform continuity of `F` on
`[a, b]` controls the change of the oscillations, and the total length changes little.

This is part of the theory of the restricted variation classes of A. M. Bruckner,
*Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994, Chapter V, §4, pp. 82–83.

## Main results

* `ContinuousOn.exists_ediam_image_Icc_le_add`: for `F` continuous on `[a, b]`, the oscillation
  of `F` on `[c, d] ⊆ [a, b]` exceeds that on `[c', d'] ⊆ [a, b]` by at most `ε` when the
  endpoints are close enough.
* `TauCeti.exists_monotoneOn_approx_of_subset_closure`: the points of a finite subset of the
  closure of `E` can be moved by less than `η` into `E` by a map monotone on that subset.
* `TauCeti.IsIntervalFamilyIn.exists_approx_of_closure`: a family of intervals with endpoints in
  the closure of `E` is approximated, endpoint by endpoint, by a family with endpoints in `E`.
* `TauCeti.IsIntervalFamilyIn.exists_of_closure`: for `F` continuous on `[a, b] ⊇ E`, the
  approximating family has almost the same total length and almost at least the same
  oscillation sum.
* `TauCeti.eVariationStarOn_closure`: `F` has the same restricted variation on `E` and on its
  closure; in particular, VB* passes to the closure.
* `TauCeti.AbsContStarOn.closure`, `TauCeti.absContStarOn_closure_iff`: AC* passes to the
  closure.
-/

public section

open Set Filter Topology Finset
open scoped ENNReal

variable {F : ℝ → ℝ} {a b : ℝ}

/-- For `F` continuous on `[a, b]` and `ε > 0`, there is `η > 0` such that for intervals with
endpoints in `[a, b]` and corresponding endpoints closer than `η`, the oscillation of `F` on
`[c, d]` is at most its oscillation on `[c', d']` plus `ε`. -/
theorem ContinuousOn.exists_ediam_image_Icc_le_add (hF : ContinuousOn F (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ c ∈ Icc a b, ∀ d ∈ Icc a b, ∀ c' ∈ Icc a b, ∀ d' ∈ Icc a b,
      |c' - c| < η → |d' - d| < η →
        Metric.ediam (F '' Icc c d) ≤ Metric.ediam (F '' Icc c' d') + ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun c hc d hd c' hc' d' hd' hcc hdd => ?_⟩
  rw [abs_sub_lt_iff] at hcc hdd
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 hd.2
  have hsub' : Icc c' d' ⊆ Icc a b := Icc_subset_Icc hc'.1 hd'.2
  have hU' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      edist (F x) (F y) ≤ ENNReal.ofReal (ε / 2) := fun x hx y hy hxy =>
    (edist_le_ofReal (half_pos hε).le).2 (hU x hx y hy (by rwa [Real.dist_eq])).le
  refine Metric.ediam_image_le_iff.2 fun s hs t ht => ?_
  rcases le_or_gt c' d' with hcd' | hcd'
  · -- Clamp a point of `[c, d]` to `[c', d']`; this moves it by less than `δ / 2`.
    have key : ∀ x ∈ Icc c d, ∃ x' ∈ Icc c' d', edist (F x) (F x') ≤ ENNReal.ofReal (ε / 2) := by
      intro x hx
      refine ⟨max c' (min x d'), ⟨le_max_left _ _, max_le hcd' (min_le_right _ _)⟩,
        hU' x (hsub hx) _ (hsub' ⟨le_max_left _ _, max_le hcd' (min_le_right _ _)⟩) ?_⟩
      rw [abs_sub_lt_iff]
      constructor
      · linarith [le_max_right c' (min x d'),
          lt_min (show x - δ < x by linarith) (show x - δ < d' by linarith [hx.2])]
      · linarith [max_lt (show c' < x + δ by linarith [hx.1])
          (show min x d' < x + δ by linarith [min_le_left x d'])]
    obtain ⟨s', hs', hss'⟩ := key s hs
    obtain ⟨t', ht', htt'⟩ := key t ht
    calc edist (F s) (F t) ≤ edist (F s) (F s') + edist (F s') (F t') + edist (F t') (F t) :=
          edist_triangle4 _ _ _ _
      _ ≤ ENNReal.ofReal (ε / 2) + Metric.ediam (F '' Icc c' d') + ENNReal.ofReal (ε / 2) := by
          gcongr
          · exact Metric.edist_le_ediam_of_mem (mem_image_of_mem F hs') (mem_image_of_mem F ht')
          · rwa [edist_comm]
      _ = Metric.ediam (F '' Icc c' d') + ENNReal.ofReal ε := by
          rw [add_comm (ENNReal.ofReal _), add_assoc, ← ENNReal.ofReal_add (half_pos hε).le
            (half_pos hε).le, add_halves]
  · -- Here `[c, d]` has length less than `δ`.
    refine (hU' s (hsub hs) t (hsub ht) ?_).trans
      ((ENNReal.ofReal_le_ofReal (half_le_self hε.le)).trans le_add_self)
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

namespace TauCeti

variable {E : Set ℝ} {p : ℕ × (ℕ → ℝ × ℝ)}

/-- The points of a finite subset `S` of the closure of `E` can be moved by less than `η` into
`E` by a map that is monotone on `S`. -/
theorem exists_monotoneOn_approx_of_subset_closure {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ closure E)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, (∀ x ∈ S, φ x ∈ E ∧ |φ x - x| < η) ∧ MonotoneOn φ S := by
  -- A radius `η'` below `η` and below half of every gap between points of `S`.
  obtain ⟨η', ⟨hη'η, hgap⟩, hη'⟩ : ∃ η', (η' ≤ η ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * η' < y - x) ∧
      0 < η' := by
    refine (Filter.Eventually.and ?_ self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    refine nhdsWithin_le_nhds ((eventually_le_nhds hη).and ?_)
    refine (Filter.eventually_all_finset S).2 fun x _ => (Filter.eventually_all_finset S).2
      fun y _ => ?_
    by_cases hxy : x < y
    · have h : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
      exact (h.eventually (gt_mem_nhds (sub_pos.2 hxy))).mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  choose! φ hφE hφ using fun x (hx : x ∈ closure E) => Metric.mem_closure_iff.1 hx η' hη'
  refine ⟨φ, fun x hx => ⟨hφE x (hS hx), ?_⟩, fun x hx y hy hxy => ?_⟩
  · rw [← Real.dist_eq, dist_comm]
    exact (hφ x (hS hx)).trans_le hη'η
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h₁ := hφ x (hS hx)
  have h₂ := hφ y (hS hy)
  rw [Real.dist_eq, abs_sub_lt_iff] at h₁ h₂
  linarith [hgap x hx y hy hlt]

/-- A family of intervals with endpoints in the closure of `E` is approximated by a family with
endpoints in `E` and the same number of intervals, each endpoint moving by less than `η`. -/
theorem IsIntervalFamilyIn.exists_approx_of_closure (hp : IsIntervalFamilyIn (closure E) p)
    {η : ℝ} (hη : 0 < η) : ∃ q : ℕ × (ℕ → ℝ × ℝ), IsIntervalFamilyIn E q ∧ q.1 = p.1 ∧
      ∀ i < p.1, |(q.2 i).1 - (p.2 i).1| < η ∧ |(q.2 i).2 - (p.2 i).2| < η := by
  set S : Finset ℝ :=
    (range p.1).image (fun i => (p.2 i).1) ∪ (range p.1).image (fun i => (p.2 i).2)
  have hS₁ : ∀ i < p.1, (p.2 i).1 ∈ S := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  have hS₂ : ∀ i < p.1, (p.2 i).2 ∈ S := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  have hS : (S : Set ℝ) ⊆ closure E := by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h <;>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exacts [(hp.1 i (Finset.mem_range.1 hi)).1, (hp.1 i (Finset.mem_range.1 hi)).2.1]
  obtain ⟨φ, hφ, hmono⟩ := exists_monotoneOn_approx_of_subset_closure hS hη
  refine ⟨(p.1, fun i => (φ (p.2 i).1, φ (p.2 i).2)), ⟨fun i hi => ⟨(hφ _ (hS₁ i hi)).1,
    (hφ _ (hS₂ i hi)).1, hmono (hS₁ i hi) (hS₂ i hi) (hp.1 i hi).2.2⟩, ?_⟩, rfl,
    fun i hi => ⟨?_, ?_⟩⟩
  · intro i hi j hj hij
    have h := hp.2 hi hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [Function.onFun, Set.Ioo_disjoint_Ioo, min_le_iff, le_max_iff] at h ⊢
    rcases h with (h | h) | (h | h)
    exacts [.inl (.inl (hmono (hS₂ i hi) (hS₁ i hi) h)),
      .inl (.inr (hmono (hS₂ j hj) (hS₁ i hi) h)),
      .inr (.inl (hmono (hS₂ i hi) (hS₁ j hj) h)),
      .inr (.inr (hmono (hS₂ j hj) (hS₁ j hj) h))]
  exacts [(hφ _ (hS₁ i hi)).2, (hφ _ (hS₂ i hi)).2]

/-- For `F` continuous on `[a, b] ⊇ E`, a family with endpoints in the closure of `E` is matched
by a family with endpoints in `E` whose total length exceeds its own by less than `η`, and whose
oscillation sum falls short of its own by at most `ε`. -/
theorem IsIntervalFamilyIn.exists_of_closure (hF : ContinuousOn F (Icc a b))
    (hE : E ⊆ Icc a b) (hp : IsIntervalFamilyIn (closure E) p) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) : ∃ q : ℕ × (ℕ → ℝ × ℝ), IsIntervalFamilyIn E q ∧
      ∑ i ∈ range q.1, ((q.2 i).2 - (q.2 i).1) < ∑ i ∈ range p.1, ((p.2 i).2 - (p.2 i).1) + η ∧
      ∑ i ∈ range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2) ≤
        ∑ i ∈ range q.1, Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) + ENNReal.ofReal ε := by
  have hn : (0 : ℝ) < p.1 + 1 := by positivity
  obtain ⟨η₁, hη₁, hosc⟩ := hF.exists_ediam_image_Icc_le_add (div_pos hε hn)
  obtain ⟨q, hq, hqn, hclose⟩ :=
    hp.exists_approx_of_closure (lt_min hη₁ (div_pos hη (mul_pos two_pos hn)))
  have hcl : closure E ⊆ Icc a b := closure_minimal hE isClosed_Icc
  refine ⟨q, hq, ?_, ?_⟩ <;> rw [hqn]
  · set η' := min η₁ (η / (2 * (p.1 + 1)))
    calc ∑ i ∈ range p.1, ((q.2 i).2 - (q.2 i).1)
        ≤ ∑ i ∈ range p.1, ((p.2 i).2 - (p.2 i).1 + 2 * η') := by
          refine sum_le_sum fun i hi => ?_
          have h := hclose i (mem_range.1 hi)
          rw [abs_sub_lt_iff, abs_sub_lt_iff] at h
          linarith [h.1.1, h.2.2]
      _ = ∑ i ∈ range p.1, ((p.2 i).2 - (p.2 i).1) + p.1 * (2 * η') := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ < ∑ i ∈ range p.1, ((p.2 i).2 - (p.2 i).1) + η := by
          have h₁ : η' ≤ η / (2 * (p.1 + 1)) := min_le_right _ _
          have h₂ : (p.1 : ℝ) * (2 * (η / (2 * (p.1 + 1)))) < η := by
            rw [show (p.1 : ℝ) * (2 * (η / (2 * (p.1 + 1)))) = η * (p.1 / (p.1 + 1)) by
              field_simp]
            exact mul_lt_of_lt_one_right hη ((div_lt_one hn).2 (lt_add_one _))
          have h₃ : (p.1 : ℝ) * (2 * η') ≤ p.1 * (2 * (η / (2 * (p.1 + 1)))) := by gcongr
          linarith
  · calc ∑ i ∈ range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)
        ≤ ∑ i ∈ range p.1, (Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) +
            ENNReal.ofReal (ε / (p.1 + 1))) := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.1 hi
          exact hosc _ (hcl (hp.1 i hi).1) _ (hcl (hp.1 i hi).2.1) _ (hE (hq.1 i (hqn ▸ hi)).1) _
            (hE (hq.1 i (hqn ▸ hi)).2.1) ((hclose i hi).1.trans_le (min_le_left _ _))
            ((hclose i hi).2.trans_le (min_le_left _ _))
      _ ≤ ∑ i ∈ range p.1, Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) + ENNReal.ofReal ε := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          gcongr
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ hn]
          nlinarith

/-- **VB* passes to the closure.** For `F` continuous on `[a, b]` and `E ⊆ [a, b]`, the restricted
variation of `F` on the closure of `E` equals that on `E`. -/
theorem eVariationStarOn_closure (hF : ContinuousOn F (Icc a b)) (hE : E ⊆ Icc a b) :
    eVariationStarOn F (closure E) = eVariationStarOn F E := by
  refine le_antisymm (eVariationStarOn_le_iff.2 fun p hp => ?_)
    (eVariationStarOn_mono subset_closure)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨q, hq, -, hsum⟩ := hp.exists_of_closure hF hE (NNReal.coe_pos.2 hε) one_pos
  rw [ENNReal.ofReal_coe_nnreal] at hsum
  exact hsum.trans (add_le_add_left (sum_ediam_le_eVariationStarOn hq) _)

/-- **AC* passes to the closure.** If `F` is continuous on `[a, b]` and AC* on `E ⊆ [a, b]`, then
it is AC* on the closure of `E`, with the same `δ` for each `ε`. -/
theorem AbsContStarOn.closure (h : AbsContStarOn F E) (hF : ContinuousOn F (Icc a b))
    (hE : E ⊆ Icc a b) : AbsContStarOn F (closure E) := by
  intro ε hε
  obtain ⟨δ, hδ, hδE⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p hp hlen => ?_⟩
  obtain ⟨q, hq, hqlen, hosc⟩ := hp.exists_of_closure hF hE (half_pos hε) (sub_pos.2 hlen)
  calc ∑ i ∈ range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)
      ≤ ∑ i ∈ range q.1, Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) +
          ENNReal.ofReal (ε / 2) := hosc
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hδE q hq (by linarith))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- For `F` continuous on `[a, b]` and `E ⊆ [a, b]`, `F` is AC* on the closure of `E` iff it is
AC* on `E`. -/
theorem absContStarOn_closure_iff (hF : ContinuousOn F (Icc a b)) (hE : E ⊆ Icc a b) :
    AbsContStarOn F (closure E) ↔ AbsContStarOn F E :=
  ⟨fun h => h.mono subset_closure, fun h => h.closure hF hE⟩

end TauCeti
