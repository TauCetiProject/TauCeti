/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Exponential races

Let `X j` be independent exponential clocks of rates `r j` indexed by a finite type, and let
`R = ∑ j, r j`. On the event that clock `i` rings strictly before every other clock, the time
`X i` of the first ring and the residual times `X j - X i` of all clocks are again independent:
the first ring has the exponential law of rate `R`, the residual of the winner is zero, and the
residual of every other clock `j` has its original exponential law of rate `r j`. The total mass
of this event is `r i / R`.

Integrating on the slice `X i = t`, each other clock contributes its survival probability
`exp (-(r j * t))` times an independent fresh exponential by memorylessness
(`TauCeti.Probability.expMeasure_Ioi_inter_preimage_sub`), and the remaining integral against
the law of `X i` is an exponential tilt
(`TauCeti.Probability.withDensity_exp_neg_mul_expMeasure`).

Since the masses `r i / R` sum to one, almost surely exactly one clock rings first: ties for the
minimum have probability zero.

This is the step that drives continuous-time constructions with competing exponential clocks,
such as the embedding of random recursive trees in birth processes, where after each event the
winning clock is renewed and all other clocks continue with fresh exponential residuals.

## Main results

* `TauCeti.Probability.map_restrict_pi_expMeasure`: the joint law of the winning time and all
  residual times, restricted to the event that a given clock wins.
* `TauCeti.Probability.pi_expMeasure_setOf_forall_lt`: clock `i` wins with probability `r i / R`.
* `TauCeti.Probability.ae_exists_forall_lt_pi_expMeasure`: almost surely some clock rings strictly
  before all others.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1 (2024), Proposition 11.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The clocks other than `i`, all exceeding a nonnegative time `t` by residuals in `B j`: the
survival probabilities multiply to `exp (-((∑ j, r j - r i) * t))`, and by memorylessness the
residuals keep their exponential laws. -/
private lemma pi_expMeasure_pi_Ioi_inter_preimage_sub [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ j, 0 < r j) (i : ι) {t : ℝ} (ht : 0 ≤ t) {B : ι → Set ℝ}
    (hB : ∀ j, MeasurableSet (B j)) :
    Measure.pi (fun j : {j // j ≠ i} => expMeasure (r j))
        (univ.pi fun j => Ioi t ∩ (fun x => x - t) ⁻¹' B j) =
      ENNReal.ofReal (exp (-((∑ j, r j - r i) * t))) *
        ∏ j : {j // j ≠ i}, expMeasure (r j) (B j) := by
  have _ (j : ι) : IsProbabilityMeasure (expMeasure (r j)) := isProbabilityMeasure_expMeasure (hr j)
  rw [Measure.pi_pi, Finset.prod_congr rfl fun (j : {j // j ≠ i}) _ =>
    expMeasure_Ioi_inter_preimage_sub (r := r j) ht (hB j), Finset.prod_mul_distrib]
  congr 1
  simp only [measure_Ioi_expMeasure (hr _), ht, ↓reduceIte]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (exp_pos _).le, ← Real.exp_sum,
    Fintype.sum_eq_add_sum_subtype_ne r i, add_sub_cancel_left, Finset.sum_mul,
    ← Finset.sum_neg_distrib]

omit [Fintype ι] in
/-- The section of the race rectangle at a time `t` of the clock `i`, after splitting the clocks
into clock `i` and the others. -/
private lemma preimage_symm_piSplitAt_race [DecidableEq ι] (i : ι) (s : Set ℝ) (B : ι → Set ℝ)
    (t : ℝ) :
    Prod.mk t ⁻¹' ((MeasurableEquiv.piSplitAt i fun _ : ι => ℝ).symm ⁻¹'
        ({x | x i ∈ s ∧ ∀ j, x j - x i ∈ B j} ∩ {x | ∀ j, j ≠ i → x i < x j})) =
      {_y | t ∈ s ∧ 0 ∈ B i} ∩
        univ.pi fun j : {j // j ≠ i} => Ioi t ∩ (fun x => x - t) ⁻¹' B j := by
  ext y
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_pi, mem_univ, true_implies,
    mem_Ioi, MeasurableEquiv.piSplitAt_symm_apply_self]
  constructor
  · rintro ⟨⟨hts, hBj⟩, hlt⟩
    refine ⟨⟨hts, by simpa using hBj i⟩, fun j => ?_⟩
    simpa [j.property] using And.intro (hlt j j.property) (hBj j)
  · rintro ⟨⟨hts, h0⟩, hy⟩
    refine ⟨⟨hts, fun j => ?_⟩, fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simpa using h0
      · simpa [hj] using (hy ⟨j, hj⟩).2
    · simpa [hj] using (hy ⟨j, hj⟩).1

/-- The race on a rectangle: the probability that clock `i` wins at a time in `s` while every
residual `X j - X i` lies in `B j`. -/
private lemma pi_expMeasure_race_rectangle [DecidableEq ι] {r : ι → ℝ} (hr : ∀ j, 0 < r j)
    (i : ι) {s : Set ℝ} (hs : MeasurableSet s) {B : ι → Set ℝ} (hB : ∀ j, MeasurableSet (B j)) :
    Measure.pi (fun j => expMeasure (r j))
        ({x | x i ∈ s ∧ ∀ j, x j - x i ∈ B j} ∩ {x | ∀ j, j ≠ i → x i < x j}) =
      ENNReal.ofReal (r i / ∑ j, r j) * expMeasure (∑ j, r j) s *
        (Measure.dirac (0 : ℝ) (B i) * ∏ j : {j // j ≠ i}, expMeasure (r j) (B j)) := by
  have _ (j : ι) : IsProbabilityMeasure (expMeasure (r j)) := isProbabilityMeasure_expMeasure (hr j)
  set E : Set (ι → ℝ) := {x | x i ∈ s ∧ ∀ j, x j - x i ∈ B j} ∩ {x | ∀ j, j ≠ i → x i < x j}
  have hE : MeasurableSet E := by
    refine MeasurableSet.inter ?_ ?_
    · simp only [ofPred_and, ofPred_forall]
      exact (measurable_pi_apply i hs).inter
        (.iInter fun j => (measurable_pi_apply j).sub (measurable_pi_apply i) (hB j))
    · simp only [ofPred_forall]
      exact .iInter fun j => .iInter fun _ =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  set R := ∑ j, r j
  have hRpos : 0 < R := Finset.sum_pos (fun j _ => hr j) ⟨i, Finset.mem_univ i⟩
  -- After splitting off the coordinate `i`, the section at a time `t ≥ 0` has measure `G t`.
  set G : ℝ → ℝ≥0∞ := fun t => s.indicator (fun t => ENNReal.ofReal (exp (-((R - r i) * t)))) t *
    (Measure.dirac (0 : ℝ) (B i) * ∏ j : {j // j ≠ i}, expMeasure (r j) (B j))
  set e := MeasurableEquiv.piSplitAt i fun _ : ι => ℝ
  set N := Measure.pi fun j : {j // j ≠ i} => expMeasure (r j)
  have hsec (t : ℝ) (ht : 0 ≤ t) : N (Prod.mk t ⁻¹' (e.symm ⁻¹' E)) = G t := by
    rw [preimage_symm_piSplitAt_race]
    by_cases hc : t ∈ s ∧ 0 ∈ B i
    · simp only [hc, and_self, ofPred_true, univ_inter, G, indicator_of_mem hc.1,
        Measure.dirac_apply_of_mem hc.2, one_mul]
      exact pi_expMeasure_pi_Ioi_inter_preimage_sub hr i ht hB
    · rw [show {_y : {j // j ≠ i} → ℝ | t ∈ s ∧ 0 ∈ B i} = ∅ from
          eq_empty_of_forall_notMem fun _ h => hc h, empty_inter, measure_empty]
      by_cases hts : t ∈ s
      · have h0 : 0 ∉ B i := fun h => hc ⟨hts, h⟩
        simp [G, Measure.dirac_apply' _ (hB i), h0]
      · simp [G, indicator_of_notMem hts]
  have hg : Measurable fun t : ℝ => ENNReal.ofReal (exp (-((R - r i) * t))) := by fun_prop
  calc Measure.pi (fun j => expMeasure (r j)) E = ((expMeasure (r i)).prod N) (e.symm ⁻¹' E) :=
        ((MeasurePreserving.symm e (measurePreserving_piSplitAt _ i)).measure_preimage
          hE.nullMeasurableSet).symm
    _ = ∫⁻ t, N (Prod.mk t ⁻¹' (e.symm ⁻¹' E)) ∂expMeasure (r i) :=
        Measure.prod_apply (e.symm.measurable hE)
    _ = ∫⁻ t, G t ∂expMeasure (r i) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos_expMeasure (r i)] with t ht
        exact hsec t ht.le
    _ = ((expMeasure (r i)).withDensity fun t => ENNReal.ofReal (exp (-((R - r i) * t)))) s *
          (Measure.dirac (0 : ℝ) (B i) * ∏ j : {j // j ≠ i}, expMeasure (r j) (B j)) := by
        rw [lintegral_mul_const _ (hg.indicator hs), lintegral_indicator hs,
          withDensity_apply _ hs]
    _ = _ := by
        rw [withDensity_exp_neg_mul_expMeasure (by rwa [add_sub_cancel]), add_sub_cancel,
          smul_apply, smul_eq_mul]

/-- A product of exponential laws is zero as soon as one rate is nonpositive. -/
private lemma pi_expMeasure_eq_zero {r : ι → ℝ} {k : ι} (hk : r k ≤ 0) :
    Measure.pi (fun j => expMeasure (r j)) = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ univ]
  refine le_antisymm ((Measure.pi_pi_le _ _).trans_eq ?_) bot_le
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [expMeasure_of_nonpos hk])

/-- **The exponential race.** Let the coordinates of `x : ι → ℝ` be independent exponential
clocks of rates `r j`, and restrict to the event that clock `i` rings strictly first. The pair
formed by the winning time `x i` and the vector of residual times `x j - x i` then has total
mass `r i / R`, where `R = ∑ j, r j`, and is distributed as the product of the exponential law
of rate `R` with independent residuals: the point mass at zero for the winner and the original
exponential law of rate `r j` for every other clock `j`.

No positivity of the rates is assumed: if some rate is nonpositive, then both sides vanish. -/
theorem map_restrict_pi_expMeasure [DecidableEq ι] (r : ι → ℝ) (i : ι) :
    ((Measure.pi fun j => expMeasure (r j)).restrict {x | ∀ j, j ≠ i → x i < x j}).map
        (fun x => (x i, fun j => x j - x i)) =
      ENNReal.ofReal (r i / ∑ j, r j) •
        (expMeasure (∑ j, r j)).prod
          (Measure.pi fun j => if j = i then Measure.dirac 0 else expMeasure (r j)) := by
  by_cases hr : ∀ j, 0 < r j
  swap
  · -- Some exponential law is zero, so both sides vanish.
    push Not at hr
    obtain ⟨k, hk⟩ := hr
    rw [pi_expMeasure_eq_zero hk, Measure.restrict_zero, Measure.map_zero]
    by_cases hki : k = i
    · subst hki
      rcases le_or_gt (∑ j, r j) 0 with hR | hR
      · rw [expMeasure_of_nonpos hR, Measure.zero_prod, smul_zero]
      · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hk hR.le), zero_smul]
    · -- The factor at `k` of the residual law is zero.
      have hzero : Measure.pi (fun j => if j = i then Measure.dirac (0 : ℝ) else
          expMeasure (r j)) univ = 0 := by
        rw [← Set.pi_univ univ]
        refine le_antisymm ((Measure.pi_pi_le _ _).trans_eq ?_) bot_le
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, expMeasure_of_nonpos hk])
      rw [Measure.measure_univ_eq_zero.1 hzero, Measure.prod_zero, smul_zero]
  have _ (j : ι) : IsProbabilityMeasure (expMeasure (r j)) := isProbabilityMeasure_expMeasure (hr j)
  have _ (j : ι) : IsProbabilityMeasure (if j = i then Measure.dirac (0 : ℝ) else
      expMeasure (r j)) := by
    split_ifs <;> infer_instance
  have hF : Measurable fun x : ι → ℝ => (x i, fun j => x j - x i) := by fun_prop
  have := isProbabilityMeasure_expMeasure
    (Finset.sum_pos (fun j _ => hr j) ⟨i, Finset.mem_univ i⟩ : 0 < ∑ j, r j)
  have := Measure.smul_finite (expMeasure (∑ j, r j)) (ENNReal.ofReal_ne_top (r := r i / ∑ j, r j))
  rw [← Measure.prod_smul_left]
  refine (Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet generateFrom_pi
    MeasurableSpace.isPiSystem_measurableSet isPiSystem_pi (Measure.toFiniteSpanningSetsIn _)
    (Measure.FiniteSpanningSetsIn.pi fun j => Measure.toFiniteSpanningSetsIn _) ?_).symm
  rintro s hs _ ⟨B, hB, rfl⟩
  replace hB : ∀ j, MeasurableSet (B j) := fun j => hB j (mem_univ j)
  have hpre : (fun x : ι → ℝ => (x i, fun j => x j - x i)) ⁻¹' (s ×ˢ univ.pi B) =
      {x | x i ∈ s ∧ ∀ j, x j - x i ∈ B j} := by
    ext x
    simp
  rw [Measure.map_apply hF (hs.prod (.univ_pi hB)), Measure.restrict_apply (hF (hs.prod
    (.univ_pi hB))), hpre, pi_expMeasure_race_rectangle hr i hs hB, Measure.pi_pi, smul_apply,
    smul_eq_mul, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have hprod : ∏ j : {j // j ≠ i},
      (if (j : ι) = i then Measure.dirac (0 : ℝ) else expMeasure (r j)) (B j) =
        ∏ j : {j // j ≠ i}, expMeasure (r j) (B j) :=
    Finset.prod_congr rfl fun j _ => by rw [ite_eq_right j.property]
  simp only [↓reduceIte, hprod]

/-- **The winner of an exponential race.** Among independent exponential clocks of positive
rates `r j`, clock `i` rings strictly before all others with probability `r i / ∑ j, r j`. -/
theorem pi_expMeasure_setOf_forall_lt {r : ι → ℝ} (hr : ∀ j, 0 < r j) (i : ι) :
    Measure.pi (fun j => expMeasure (r j)) {x | ∀ j, j ≠ i → x i < x j} =
      ENNReal.ofReal (r i / ∑ j, r j) := by
  classical
  have _ (j : ι) : IsProbabilityMeasure (expMeasure (r j)) := isProbabilityMeasure_expMeasure (hr j)
  have _ (j : ι) : IsProbabilityMeasure (if j = i then Measure.dirac (0 : ℝ) else
      expMeasure (r j)) := by
    split_ifs <;> infer_instance
  have := isProbabilityMeasure_expMeasure
    (Finset.sum_pos (fun j _ => hr j) ⟨i, Finset.mem_univ i⟩ : 0 < ∑ j, r j)
  have h := congrArg (· univ) (map_restrict_pi_expMeasure r i)
  simp only [Measure.map_apply (by fun_prop : Measurable fun x : ι → ℝ =>
    (x i, fun j => x j - x i)) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  exact h

/-- **Exponential races have no ties.** Almost surely, among finitely many independent exponential
clocks, exactly one clock rings strictly before all others. If some rate is nonpositive, the
product measure is zero and the statement is trivial. -/
theorem ae_exists_forall_lt_pi_expMeasure [Nonempty ι] (r : ι → ℝ) :
    ∀ᵐ x ∂Measure.pi (fun j => expMeasure (r j)), ∃ i, ∀ j, j ≠ i → x i < x j := by
  by_cases hr : ∀ j, 0 < r j
  swap
  · push Not at hr
    obtain ⟨k, hk⟩ := hr
    rw [pi_expMeasure_eq_zero hk]
    simp
  have _ (j : ι) : IsProbabilityMeasure (expMeasure (r j)) := isProbabilityMeasure_expMeasure (hr j)
  set W : ι → Set (ι → ℝ) := fun i => {x | ∀ j, j ≠ i → x i < x j}
  have hW (i : ι) : MeasurableSet (W i) := by
    simp only [W, ofPred_forall]
    exact .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hdisj : Pairwise fun i k => Disjoint (W i) (W k) := fun i k hik => by
    refine disjoint_left.2 fun x hi hk => ?_
    exact lt_asymm (hi k hik.symm) (hk i hik)
  have hR : 0 < ∑ j, r j := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have hunion : Measure.pi (fun j => expMeasure (r j)) (⋃ i, W i) = 1 := by
    rw [measure_iUnion hdisj hW, tsum_fintype]
    simp only [W, pi_expMeasure_setOf_forall_lt hr]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (hr j).le hR.le, ← Finset.sum_div,
      div_self hR.ne', ENNReal.ofReal_one]
  rw [ae_iff]
  have hcompl : {x : ι → ℝ | ¬∃ i, ∀ j, j ≠ i → x i < x j} = (⋃ i, W i)ᶜ := by
    ext x
    simp [W]
  rw [hcompl, prob_compl_eq_zero_iff (.iUnion hW)]
  exact hunion

end TauCeti.Probability
