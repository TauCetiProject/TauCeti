/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
import TauCeti.Topology.Instances.Real.Interval.Oscillation
import TauCeti.Topology.Instances.Real.MonotoneApprox

/-!
# VB* and AC* pass to the closure

Let `F : ℝ → ℝ` be continuous on an order-connected set containing the closure of `E`.
Then `F` has the same restricted variation on `E` and its closure. If `F` is AC* on `E`, it is
also AC* on its closure. We move the endpoints of each finite family of intervals from the
closure of `E` into `E`, preserving their order so the intervals remain nonoverlapping.
For each family, we restrict `E`
to a ball containing its endpoints. Uniform continuity on a compact interval containing the
truncated set controls the change in oscillation.

This is part of the theory of the restricted variation classes of A. M. Bruckner,
*Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994, Chapter V, §4, pp. 82–83.

## Main results

* `TauCeti.IsIntervalFamilyIn.exists_approx_of_closure`: a family of intervals with endpoints in
  the closure of `E` is approximated, endpoint by endpoint, by a family with endpoints in `E`.
* `TauCeti.IsIntervalFamilyIn.exists_sum_ediam_le_add_of_closure`: the approximating family has
  total length less than the original length plus `η`, and its oscillation sum falls short
  of the original by at most `ε`.
* `TauCeti.eVariationStarOn_closure`: `F` has the same restricted variation on `E` and on its
  closure; in particular, VB* passes to the closure.
* `TauCeti.AbsContStarOn.closure`, `TauCeti.absContStarOn_closure_iff`: AC* passes to the
  closure.
-/

public section

open Set Finset
open scoped ENNReal

variable {F : ℝ → ℝ} {s : Set ℝ}

namespace TauCeti

variable {E : Set ℝ} {p : ℕ × (ℕ → ℝ × ℝ)}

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

-- Truncate E to a ball around the finite family before taking the interval hull.
private theorem IsIntervalFamilyIn.exists_bounded_restriction
    (hp : IsIntervalFamilyIn (closure E) p)
    (hs : s.OrdConnected) (hE : closure E ⊆ s) :
    ∃ (T : Set ℝ) (a b : ℝ), T ⊆ E ∧ IsIntervalFamilyIn (closure T) p ∧
      T ⊆ Icc a b ∧ Icc a b ⊆ s := by
  have hfin := (Set.finite_range fun i : Fin p.1 => (p.2 i).1).union
    (Set.finite_range fun i : Fin p.1 => (p.2 i).2)
  obtain ⟨r, hr⟩ := hfin.isBounded.subset_ball 0
  let T := E ∩ Metric.ball 0 r
  have hT : T ⊆ E := inter_subset_left
  have hp' : IsIntervalFamilyIn (closure T) p := by
    refine ⟨fun i hi => ?_, hp.2⟩
    obtain ⟨hl, hu, hle⟩ := hp.1 i hi
    exact ⟨Metric.isOpen_ball.closure_inter ⟨hl, hr (.inl ⟨⟨i, hi⟩, rfl⟩)⟩,
      Metric.isOpen_ball.closure_inter ⟨hu, hr (.inr ⟨⟨i, hi⟩, rfl⟩)⟩, hle⟩
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨T, 1, 0, hT, hp', by simp [h], by simp⟩
  have hb : Bornology.IsBounded T := Metric.isBounded_ball.subset inter_subset_right
  have hsub := (closure_mono hT).trans hE
  exact ⟨T, sInf T, sSup T, hT, hp', hb.subset_Icc_sInf_sSup,
    hs.out (hsub (csInf_mem_closure h hb.bddBelow)) (hsub (csSup_mem_closure h hb.bddAbove))⟩

/-- For `F` continuous on an order-connected set containing the closure of `E`, a family with
endpoints in the closure of `E` can be approximated by one with endpoints in `E`. Its total length
is less than the original length plus `η`, and its oscillation sum falls short of the original
by at most `ε`. -/
theorem IsIntervalFamilyIn.exists_sum_ediam_le_add_of_closure
    (hs : s.OrdConnected) (hF : ContinuousOn F s) (hE : closure E ⊆ s)
    (hp : IsIntervalFamilyIn (closure E) p) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) : ∃ q : ℕ × (ℕ → ℝ × ℝ), IsIntervalFamilyIn E q ∧
      ∑ i ∈ range q.1, ((q.2 i).2 - (q.2 i).1) < ∑ i ∈ range p.1, ((p.2 i).2 - (p.2 i).1) + η ∧
      ∑ i ∈ range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2) ≤
        ∑ i ∈ range q.1, Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) + ENNReal.ofReal ε := by
  have hn : (0 : ℝ) < p.1 + 1 := by positivity
  obtain ⟨T, a, b, hTE, hp, hT, hab⟩ := hp.exists_bounded_restriction hs hE
  obtain ⟨η₁, hη₁, hosc⟩ := (hF.mono hab).exists_ediam_image_Icc_le_add (div_pos hε hn)
  obtain ⟨q, hq, hqn, hclose⟩ :=
    hp.exists_approx_of_closure (lt_min hη₁ (div_pos hη (mul_pos two_pos hn)))
  have hcl : closure T ⊆ Icc a b := closure_minimal hT isClosed_Icc
  refine ⟨q, hq.mono hTE, ?_, ?_⟩ <;> rw [hqn]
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
          exact hosc _ (hcl (hp.1 i hi).1) _ (hcl (hp.1 i hi).2.1) _ (hT (hq.1 i (hqn ▸ hi)).1) _
            (hT (hq.1 i (hqn ▸ hi)).2.1) ((hclose i hi).1.trans_le (min_le_left _ _))
            ((hclose i hi).2.trans_le (min_le_left _ _))
      _ ≤ ∑ i ∈ range p.1, Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) + ENNReal.ofReal ε := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          gcongr
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ hn]
          nlinarith

/-- **VB* passes to the closure.** For `F` continuous on an order-connected set
containing the closure of `E`, the restricted variations on `E` and its closure agree. -/
theorem eVariationStarOn_closure (hs : s.OrdConnected) (hF : ContinuousOn F s)
    (hE : closure E ⊆ s) :
    eVariationStarOn F (closure E) = eVariationStarOn F E := by
  refine le_antisymm (eVariationStarOn_le_iff.2 fun p hp => ?_)
    (eVariationStarOn_mono subset_closure)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨q, hq, -, hsum⟩ :=
    hp.exists_sum_ediam_le_add_of_closure hs hF hE (NNReal.coe_pos.2 hε) one_pos
  rw [ENNReal.ofReal_coe_nnreal] at hsum
  exact hsum.trans (add_le_add_left (sum_ediam_le_eVariationStarOn hq) _)

/-- **AC* passes to the closure.** If `F` is AC* on `E` and continuous on an order-connected
set containing the closure of `E`, then it is AC* on the closure of `E`. -/
theorem AbsContStarOn.closure (h : AbsContStarOn F E) (hs : s.OrdConnected)
    (hF : ContinuousOn F s) (hE : closure E ⊆ s) : AbsContStarOn F (closure E) := by
  intro ε hε
  obtain ⟨δ, hδ, hδE⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p hp hlen => ?_⟩
  obtain ⟨q, hq, hqlen, hosc⟩ :=
    hp.exists_sum_ediam_le_add_of_closure hs hF hE (half_pos hε) (sub_pos.2 hlen)
  calc ∑ i ∈ range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)
      ≤ ∑ i ∈ range q.1, Metric.ediam (F '' Icc (q.2 i).1 (q.2 i).2) +
          ENNReal.ofReal (ε / 2) := hosc
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hδE q hq (by linarith))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- For `F` continuous on an order-connected set containing the closure of `E`, `F` is AC*
on the closure of `E` iff it is AC* on `E`. -/
theorem absContStarOn_closure_iff (hs : s.OrdConnected) (hF : ContinuousOn F s)
    (hE : closure E ⊆ s) :
    AbsContStarOn F (closure E) ↔ AbsContStarOn F E :=
  ⟨fun h => h.mono subset_closure, fun h => h.closure hs hF hE⟩

end TauCeti
