/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.RandomWalk.Killed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.ProductMeasure

/-!
# Killed-walk convolution identity and expected running maximum

For a real random walk `S_j = w 0 + ⋯ + w (j - 1)` with i.i.d. increments of law `μ`, splitting at
the distinguished maximizer factors `μ.convolutionPower n` into the Cauchy convolution of
`μ.killedWalk strict 0` and `(μ.neg.killedWalk (!strict) 0 ·).neg`
(`MeasureTheory.Measure.convolutionPower_eq_sum_killedWalk_conv`). Differentiating via
`(δ A)_n = n • A_n` yields `MeasureTheory.Measure.nsmul_killedWalk_eq_sum_conv` and
`MeasureTheory.Measure.mul_survivalProb_eq_sum`. Integrating `ENNReal.ofReal` gives
`MeasureTheory.Measure.lintegral_ofReal_killedWalk_eq_sum` and Spitzer's identities
(`MeasureTheory.Measure.lintegral_ofReal_maxPartialSum_eq_sum`,
`MeasureTheory.Measure.integral_maxPartialSum_eq_sum`,
`MeasureTheory.Measure.integral_sup'_partialSum_eq_sum`) with sharp integrability criterion
`MeasureTheory.Measure.integrable_maxPartialSum_iff`.

## References

* F. Caravenna, *A local limit theorem for random walks conditioned to stay positive*,
  arXiv:math/0406182v2, Section 3.1.
* F. Spitzer, *A combinatorial lemma and its application to probability theory*,
  Trans. Amer. Math. Soc. 82 (1956), 323–339.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace TauCeti.Probability.RandomWalk

/-! ### Running maximum and pathwise maximum split -/

/-- The running maximum of the walk started at zero through time `n`: `max_{0 ≤ j ≤ n} S_j`. -/
def maxPartialSum (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (position 0 · w)

@[simp] theorem maxPartialSum_zero (w : ℕ → ℝ) : maxPartialSum 0 w = 0 := by simp [maxPartialSum]

theorem le_maxPartialSum {j n : ℕ} (hj : j ≤ n) (w : ℕ → ℝ) :
    position 0 j w ≤ maxPartialSum n w :=
  Finset.le_sup' (f := fun i ↦ position 0 i w) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem maxPartialSum_succ (n : ℕ) (w : ℕ → ℝ) :
    maxPartialSum (n + 1) w = max (maxPartialSum n w) (position 0 (n + 1) w) := by
  have h := Finset.sup'_congr (f := fun j ↦ position 0 j w) Finset.nonempty_range_add_one
    (Finset.range_add_one (n := n + 1)) (fun _ _ ↦ rfl)
  simpa only [maxPartialSum, Finset.sup'_insert Finset.nonempty_range_add_one, sup_comm] using h

theorem maxPartialSum_nonneg (n : ℕ) (w : ℕ → ℝ) : 0 ≤ maxPartialSum n w := by
  simpa using le_maxPartialSum (Nat.zero_le n) w

theorem maxPartialSum_le_sum_max_zero (n : ℕ) (w : ℕ → ℝ) :
    maxPartialSum n w ≤ ∑ i ∈ Finset.range n, max (w i) 0 :=
  Finset.sup'_le _ _ fun _ hj ↦ by
    rw [position_eq_add_sum, zero_add]
    exact (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        fun _ _ _ ↦ le_max_right _ _

@[fun_prop] theorem measurable_maxPartialSum (n : ℕ) : Measurable (maxPartialSum n) := by
  induction n with
  | zero => rw [show maxPartialSum 0 = fun _ ↦ (0 : ℝ) from funext maxPartialSum_zero]; fun_prop
  | succ n ih =>
    simpa only [show maxPartialSum (n + 1) = fun w ↦ max (maxPartialSum n w) (position 0 (n + 1) w)
      from funext (maxPartialSum_succ n)] using ih.max (measurable_position_right 0 (n + 1))

theorem mem_compl_allowed_iff (strict : Bool) (x : ℝ) :
    x ∈ (allowed strict)ᶜ ↔ -x ∈ allowed (!strict) :=
  by cases strict <;> simp [allowed_true, allowed_false]

/-- The event that time `k` is the distinguished maximizer through time `n`: the last maximizer
for `strict = false` and the first maximizer for `strict = true`. -/
def isMaxSplit (strict : Bool) (n k : ℕ) : Set (ℕ → ℝ) :=
  {w | (∀ j < k, position 0 k w - position 0 j w ∈ allowed strict) ∧
    (∀ j, k < j → j ≤ n → position 0 j w - position 0 k w ∈ (allowed strict)ᶜ)}

theorem measurableSet_isMaxSplit (strict : Bool) (n k : ℕ) :
    MeasurableSet (isMaxSplit strict n k) := by
  simp only [isMaxSplit, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ((measurable_position_right 0 k)
    |>.sub (measurable_position_right 0 j)) (measurableSet_allowed strict)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_position_right 0 j).sub (measurable_position_right 0 k))
        (measurableSet_allowed strict).compl)

theorem pairwiseDisjoint_isMaxSplit (strict : Bool) (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (isMaxSplit strict n) := by
  intro k₁ hk₁ k₂ hk₂ hne; refine disjoint_left.mpr fun _ hw₁ hw₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact hw₁.right k₂ h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)) (hw₂.left k₁ h)
  · exact hw₂.right k₁ h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) (hw₁.left k₂ h)

theorem iUnion_isMaxSplit (strict : Bool) (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), isMaxSplit strict n k) = univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  set T := (Finset.range (n + 1)).filter fun j ↦ position 0 j w = maxPartialSum n w
  have hT : T.Nonempty :=
    let ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (position 0 · w)
    ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  have hlt (j : ℕ) (hjn : j ≤ n) (hn : j ∉ T) : position 0 j w < maxPartialSum n w :=
    lt_of_le_of_ne (le_maxPartialSum hjn w) fun he ↦
      hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), he⟩)
  cases strict
  · obtain ⟨hm, hmax⟩ := Finset.mem_filter.mp (T.max'_mem hT)
    refine mem_iUnion₂.mpr ⟨T.max' hT, hm, fun j hj ↦ ?_, fun j hj hjn ↦ ?_⟩
    · simp only [allowed_false, mem_Ici]
      linarith [le_maxPartialSum (hj.le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) w]
    · simp only [allowed_false, mem_compl_iff, mem_Ici, not_le]
      linarith [hlt j hjn fun h ↦ not_lt_of_ge (T.le_max' j h) hj]
  · obtain ⟨hm, hmax⟩ := Finset.mem_filter.mp (T.min'_mem hT)
    refine mem_iUnion₂.mpr ⟨T.min' hT, hm, fun j hj ↦ ?_, fun j _ hjn ↦ ?_⟩
    · simp only [allowed_true, mem_Ioi]
      linarith [hlt j (hj.le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) fun h ↦
        not_lt_of_ge (T.min'_le j h) hj]
    · simp only [allowed_true, mem_compl_iff, mem_Ioi, not_lt]; linarith [le_maxPartialSum hjn w]

theorem position_eq_maxPartialSum_of_mem_isMaxSplit {strict : Bool} {n k : ℕ} (hk : k ≤ n)
    {w : ℕ → ℝ} (hw : w ∈ isMaxSplit strict n k) : position 0 k w = maxPartialSum n w := by
  refine le_antisymm (le_maxPartialSum hk w) (Finset.sup'_le _ _ fun j hj ↦ ?_)
  rcases lt_trichotomy j k with h | rfl | h
  · have h' := hw.left j h
    cases strict <;> simp only [allowed_false, allowed_true, mem_Ici, mem_Ioi] at h' <;> linarith
  · exact le_rfl
  · have h' := (mem_compl_allowed_iff strict _).mp
      (hw.right j h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    cases strict <;> simp only [Bool.not_false, Bool.not_true, allowed_false, allowed_true,
      mem_Ici, mem_Ioi] at h' <;> linarith

theorem mem_isMaxSplit_iff {strict : Bool} {n k : ℕ} {w : ℕ → ℝ} :
    w ∈ isMaxSplit strict n k ↔ k.reversePrefix w ∈ survives strict 0 k ∧
      (fun i ↦ -w (k + i)) ∈ survives (!strict) 0 (n - k) := by
  have hneg (r : ℕ) :
      position 0 r (fun i ↦ -w (k + i)) = -(position 0 (k + r) w - position 0 k w) := by
    have h := position_neg 0 r (fun i ↦ w (k + i)); rw [neg_zero] at h
    rw [h]; simp only [position_eq_add_sum, zero_add, Finset.sum_range_add]; ring
  refine ⟨fun ⟨hp, hs⟩ ↦ ⟨mem_survives.mpr fun r ⟨_, hrk⟩ ↦ ?_, mem_survives.mpr fun r ⟨_, _⟩ ↦ ?_⟩,
    fun ⟨hp, hs⟩ ↦ ⟨fun j hj ↦ ?_, fun j hkj _ ↦ ?_⟩⟩
  · rw [position_reversePrefix 0 hrk w, zero_add]; exact hp (k - r) (by omega)
  · rw [hneg r, ← mem_compl_allowed_iff]; exact hs (k + r) (by omega) (by omega)
  · have h := mem_survives.mp hp (k - j) ⟨by omega, by omega⟩
    rwa [position_reversePrefix 0 (by omega) w, zero_add, Nat.sub_sub_self hj.le] at h
  · have h := mem_survives.mp hs (j - k) ⟨by omega, by omega⟩
    rwa [hneg (j - k), Nat.add_sub_cancel' hkj.le, ← mem_compl_allowed_iff] at h

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ}

/-! ### Support properties and master maximum-split integral -/

/-- Under the product law of `μ`, `position 0 n` has law `μ.convolutionPower n`. -/
theorem infinitePi_map_position_zero [IsProbabilityMeasure μ] (n : ℕ) :
    (infinitePi fun _ : ℕ ↦ μ).map (position 0 n) = μ.convolutionPower n := by
  simpa [show position 0 n = fun w : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, w i from
    funext fun w ↦ by simp [position_eq_add_sum]] using
    (hasLaw_finset_sum_infinitePi_convolutionPower μ (Finset.range n)).map_eq

private abbrev dualWalk (μ : Measure ℝ) (s : Bool) (n : ℕ) : Measure ℝ :=
  (μ.neg.killedWalk (!s) 0 n).neg

private def restrictPow (μ : Measure ℝ) (s : Set ℝ) (k : ℕ) : Measure ℝ :=
  if k = 0 then 0 else (μ.convolutionPower k).restrict s

private theorem infinitePi_const_zero_of_not_prob (hμ : ¬ IsProbabilityMeasure μ) :
    infinitePi (fun _ : ℕ ↦ μ) = 0 :=
  TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure (fun h ↦ hμ (h 0))

private theorem killedWalk_zero_of_not_prob (hμ : ¬ IsProbabilityMeasure μ) (s : Bool) (x : ℝ)
    (n : ℕ) : μ.killedWalk s x n = 0 := by
  rw [killedWalk_def, infinitePi_const_zero_of_not_prob hμ]; simp

private instance isFiniteMeasure_restrictPow [IsProbabilityMeasure μ] (s : Set ℝ) (k : ℕ) :
    IsFiniteMeasure (restrictPow μ s k) := by unfold restrictPow; split_ifs <;> infer_instance

/-- For `1 ≤ n`, the killed endpoint measure started at zero vanishes outside `allowed strict`. -/
theorem killedWalk_apply_compl_allowed (strict : Bool) {n : ℕ} (hn : 1 ≤ n) :
    μ.killedWalk strict 0 n (allowed strict)ᶜ = 0 := by
  rw [killedWalk_apply strict 0 n (measurableSet_allowed strict).compl,
    show survives strict 0 n ∩ position 0 n ⁻¹' (allowed strict)ᶜ = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ ⟨hw, h⟩ ↦ h (mem_survives.mp hw n ⟨hn, le_rfl⟩),
    measure_empty]

/-- Started at zero, the killed endpoint measure is concentrated on `[0, ∞)` for every `n`. -/
theorem killedWalk_apply_compl_Ici_zero (strict : Bool) (n : ℕ) :
    μ.killedWalk strict 0 n (Ici 0)ᶜ = 0 := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [killedWalk_zero_of_not_prob hμ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [killedWalk_zero, dirac_apply' _ measurableSet_Ici.compl]; simp
  · refine measure_mono_null (t := (allowed strict)ᶜ) (fun _ hx hB ↦ hx (by
      cases strict <;> simp only [allowed_false, allowed_true, mem_Ici, mem_Ioi] at hB ⊢ <;>
        linarith)) (killedWalk_apply_compl_allowed strict hn)

private theorem conv_apply_compl_eq_zero {S T U : Set ℝ} (hU : MeasurableSet U)
    (hadd : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ U) {ν₁ ν₂ : Measure ℝ} [SFinite ν₂]
    (h₁ : ν₁ Sᶜ = 0) (h₂ : ν₂ Tᶜ = 0) : (ν₁ ∗ ν₂) Uᶜ = 0 := by
  rw [conv_apply_eq_lintegral_left hU.compl]; exact (lintegral_eq_zero_iff'
    (measurable_measure_prodMk_left (hU.compl.preimage measurable_add)).aemeasurable).mpr
    ((measure_eq_zero_iff_ae_notMem.mp h₁).mono fun x hx ↦ measure_mono_null
      (show _ ⊆ Tᶜ from fun y hy hyT ↦ hy (hadd x (not_not.mp hx) y hyT)) h₂)

private theorem position_piecewise_lt (k : ℕ) (u v : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    position 0 j (({i : ℕ | i < k} : Set ℕ).piecewise u v) = position 0 j u := by
  simp only [position_eq_add_sum, zero_add]
  exact Finset.sum_congr rfl fun _ h ↦
    Set.piecewise_eq_of_mem _ _ _ ((Finset.mem_range.mp h).trans_le hj)

private theorem lintegral_isMaxSplit_inner [IsProbabilityMeasure μ] (strict : Bool) {k n : ℕ}
    (hk : k ≤ n) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) (u : ℕ → ℝ) :
    ∫⁻ v, (isMaxSplit strict n k).indicator (fun w ↦ Φ (position 0 k w,
        position 0 n w - position 0 k w)) (({i : ℕ | i < k} : Set ℕ).piecewise (k.reversePrefix u)
        fun i ↦ -v i) ∂(infinitePi fun _ : ℕ ↦ μ.neg) = (survives strict 0 k).indicator
        (fun u ↦ ∫⁻ y, Φ (position 0 k u, y) ∂dualWalk μ strict (n - k)) u := by
  have _ : IsProbabilityMeasure μ.neg := by rw [neg_def]; infer_instance
  set ψ : (ℕ → ℝ) → ℕ → ℝ := fun v ↦ ({i : ℕ | i < k} : Set ℕ).piecewise (k.reversePrefix u) (-v ·)
  have hrev (v : ℕ → ℝ) :
      k.reversePrefix (ψ v) ∈ survives strict 0 k ↔ u ∈ survives strict 0 k := by
    simp only [mem_survives]; refine forall₂_congr fun j hj ↦ ?_
    rw [position_reversePrefix 0 hj.right, position_piecewise_lt k _ _ le_rfl,
      position_piecewise_lt k _ _ (Nat.sub_le k j), ← position_reversePrefix 0 hj.right,
      Nat.reversePrefix_reversePrefix]
  have hsuf (v : ℕ → ℝ) (i : ℕ) : ψ v (k + i) = -v (k + i) :=
    Set.piecewise_eq_of_notMem _ _ _ (by simp)
  by_cases hu : u ∈ survives strict 0 k
  · rw [indicator_of_mem hu, dualWalk, neg_def (μ.neg.killedWalk (!strict) 0 (n - k)),
      lintegral_map (f := fun y ↦ Φ (position 0 k u, y)) (hΦ.comp (measurable_const.prodMk
        measurable_id)) measurable_neg, killedWalk_def, lintegral_map (f := fun a ↦
        Φ (position 0 k u, -a)) (hΦ.comp (measurable_const.prodMk measurable_neg))
        (measurable_position_right 0 (n - k)), ← lintegral_indicator (measurableSet_survives
        (!strict) 0 (n - k)), ← (TauCeti.measurePreserving_infinitePi_comp_of_injective
        (fun _ : ℕ ↦ μ.neg) (add_right_injective k)).lintegral_comp (f := (survives (!strict) 0
        (n - k)).indicator fun v ↦ Φ (position 0 k u, -position 0 (n - k) v)) ((hΦ.comp
        (measurable_const.prodMk (measurable_position_right 0 (n - k)).neg)).indicator
        (measurableSet_survives (!strict) 0 (n - k)))]
    refine lintegral_congr fun v ↦ ?_
    have hm : ψ v ∈ isMaxSplit strict n k ↔ (fun i ↦ v (k + i)) ∈ survives (!strict) 0 (n - k) := by
      rw [mem_isMaxSplit_iff, hrev]; simp only [hsuf, neg_neg]; exact and_iff_right hu
    by_cases hv : (fun i ↦ v (k + i)) ∈ survives (!strict) 0 (n - k)
    · have hpk : position 0 k (ψ v) = position 0 k u := by rw [position_piecewise_lt k _ _ le_rfl,
        position_reversePrefix 0 le_rfl, Nat.sub_self, position_zero, sub_zero, zero_add]
      rw [indicator_of_mem (hm.mpr hv), indicator_of_mem hv, hpk, show position 0 n (ψ v) -
        position 0 k u = -position 0 (n - k) (fun i ↦ v (k + i)) by
          rw [← Nat.add_sub_cancel' hk, ← hpk]
          simp only [position_eq_add_sum, zero_add, Finset.sum_range_add, add_sub_cancel_left, hsuf,
            Finset.sum_neg_distrib, Nat.add_sub_cancel_left]]
    · rw [indicator_of_notMem (mt hm.mp hv), indicator_of_notMem hv]
  · rw [indicator_of_notMem hu]; exact (lintegral_congr fun v ↦ indicator_of_notMem
      (by rw [mem_isMaxSplit_iff, hrev]; exact fun h ↦ hu h.left) _).trans lintegral_zero

/-- **Master integral identity for the maximum split.** -/
theorem lintegral_isMaxSplit (strict : Bool) {k n : ℕ} (hk : k ≤ n)
    {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w in isMaxSplit strict n k, Φ (position 0 k w, position 0 n w - position 0 k w)
        ∂(infinitePi fun _ : ℕ ↦ μ) = ∫⁻ x, ∫⁻ y, Φ (x, y)
          ∂(μ.neg.killedWalk (!strict) 0 (n - k)).neg ∂μ.killedWalk strict 0 k := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [infinitePi_const_zero_of_not_prob hμ, killedWalk_zero_of_not_prob hμ]
  have _ : IsProbabilityMeasure μ.neg := by rw [neg_def]; infer_instance
  set P := infinitePi fun _ : ℕ ↦ μ; set Pneg := infinitePi fun _ : ℕ ↦ μ.neg
  set S : Set ℕ := {i | i < k}
  have hφ : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ S.piecewise (k.reversePrefix p.fst)
      fun i ↦ -p.snd i) (P.prod Pneg) P := (TauCeti.measurePreserving_piecewise_infinitePi
    (fun _ : ℕ ↦ μ) S).comp ((TauCeti.measurePreserving_reversePrefix μ k).prod (⟨by fun_prop, by
      rw [TauCeti.MeasureTheory.Measure.infinitePi_map_pi' (f := fun _ ↦ Neg.neg) _
        (fun _ ↦ measurable_neg)]; congr 1; ext1 _; exact Measure.neg_neg μ⟩ :
      MeasurePreserving (fun v : ℕ → ℝ ↦ fun i ↦ -v i) Pneg P))
  have hm : Measurable ((isMaxSplit strict n k).indicator fun w ↦
      Φ (position 0 k w, position 0 n w - position 0 k w)) :=
    (hΦ.comp ((measurable_position_right 0 k).prodMk ((measurable_position_right 0 n).sub
      (measurable_position_right 0 k)))).indicator (measurableSet_isMaxSplit strict n k)
  rw [← lintegral_indicator (measurableSet_isMaxSplit strict n k), ← hφ.lintegral_comp hm,
    lintegral_prod (f := fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ (isMaxSplit strict n k).indicator (fun w ↦
      Φ (position 0 k w, position 0 n w - position 0 k w)) (S.piecewise (k.reversePrefix p.fst)
      fun i ↦ -p.snd i)) (hm.comp hφ.measurable).aemeasurable, lintegral_congr fun u ↦
    lintegral_isMaxSplit_inner (μ := μ) strict hk hΦ u, lintegral_indicator
    (measurableSet_survives strict 0 k), killedWalk_def,
    lintegral_map hΦ.lintegral_prod_right' (measurable_position_right 0 k)]

/-! ### Maximum-split factorization -/

/-- **Maximum-split factorization** of `μ.convolutionPower n` into `D` and the dual walk `J`. -/
theorem convolutionPower_eq_sum_killedWalk_conv [IsProbabilityMeasure μ] (strict : Bool) (n : ℕ) :
    μ.convolutionPower n = ∑ k ∈ Finset.range (n + 1),
      μ.killedWalk strict 0 k ∗ (μ.neg.killedWalk (!strict) 0 (n - k)).neg := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [← infinitePi_map_position_zero n, lintegral_map hf (measurable_position_right 0 n),
    lintegral_finsetSum_measure, ← restrict_univ (μ := infinitePi fun _ : ℕ ↦ μ),
    ← iUnion_isMaxSplit strict n, lintegral_biUnion_finset (pairwiseDisjoint_isMaxSplit strict n)
      fun k _ ↦ measurableSet_isMaxSplit strict n k]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [lintegral_conv hf, ← lintegral_isMaxSplit (μ := μ) strict (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hk)) (Φ := fun p : ℝ × ℝ ↦ f (p.fst + p.snd)) (hf.comp measurable_add)]
    exact setLIntegral_congr_fun (measurableSet_isMaxSplit strict n k) fun _ _ ↦ by simp

/-- Total-mass form of the maximum-split factorization. -/
theorem sum_survivalProb_mul_neg [IsProbabilityMeasure μ] (strict : Bool) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      μ.survivalProb strict 0 k * μ.neg.survivalProb (!strict) 0 (n - k) = 1 := by
  have _ : ∀ k, IsFiniteMeasure (μ.neg.killedWalk (!strict) 0 (n - k)).neg := fun _ ↦ by
    rw [neg_def]; infer_instance
  have hu := congrArg (fun ν : Measure ℝ ↦ (ν univ).toReal)
    (convolutionPower_eq_sum_killedWalk_conv (μ := μ) strict n)
  rw [measure_univ, ENNReal.toReal_one, FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_sum
    fun _ _ ↦ measure_ne_top _ _] at hu
  rw [hu]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [conv_apply_univ, neg_apply, Set.neg_univ,
    ENNReal.toReal_mul, survivalProb_eq_measureReal_killedWalk,
    survivalProb_eq_measureReal_killedWalk, measureReal_def, measureReal_def]

/-! ### Cauchy-product algebra and the killed-walk convolution identity -/

private abbrev cprod {α : Type*} [AddCommMonoid α] (op : α → α → α) (A B : ℕ → α) (n : ℕ) : α :=
  ∑ k ∈ Finset.range (n + 1), op (A k) (B (n - k))

private theorem sum_range_succ_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k (n - k) = ∑ k ∈ Finset.range (n + 1), f (n - k) k := by
  rw [← Finset.sum_range_reflect (fun k ↦ f k (n - k)) (n + 1)]
  exact Finset.sum_congr rfl fun _ hk ↦ by
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private theorem sum_range_sum_range_assoc {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M)
    (n : ℕ) : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), f i (k - i) (n - k) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), f i j (n - i - j) := by
  trans ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc i n, f i (k - i) (n - k)
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.snd, p.fst⟩) (fun q ↦ ⟨q.snd, q.fst⟩) (fun _ _ ↦ ?_)
      (fun _ _ ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at *; omega
  exact Finset.sum_congr rfl fun i hi ↦ by
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.sum_nbij' (· - i) (i + ·)
      (fun _ h ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at h; omega))
      (fun _ h ↦ Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at h; omega))
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h; omega) (fun _ _ ↦ by omega)
      (fun k h ↦ by rw [show n - i - (k - i) = n - k by simp only [Finset.mem_Icc] at h; omega])

private theorem cprod_comm {α : Type*} [AddCommMonoid α] {op : α → α → α} {A B : ℕ → α}
    (h : ∀ i j, op (A i) (B j) = op (B j) (A i)) (n : ℕ) : cprod op A B n = cprod op B A n := by
  rw [cprod, sum_range_succ_reflect (fun i j ↦ op (A i) (B j))]
  exact Finset.sum_congr rfl fun k _ ↦ h (n - k) k

private theorem cprod_eq_sum_Icc {α : Type*} [AddCommMonoid α] {op : α → α → α} {A B : ℕ → α}
    (h0 : op (A n) (B 0) = 0) : cprod op A B n = ∑ k ∈ Finset.Icc 1 n, op (A (n - k)) (B k) := by
  rw [cprod, sum_range_succ_reflect (fun i j ↦ op (A i) (B j)), Finset.sum_range_succ',
    Nat.sub_zero, h0, add_zero]
  exact Finset.sum_nbij' (· + 1) (· - 1) (fun k h ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
    Finset.mem_range.mp h⟩) (fun _ h ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp h; omega))
    (fun _ _ ↦ by omega) (fun _ h ↦ by have := Finset.mem_Icc.mp h; omega) (fun _ _ ↦ rfl)

private theorem finset_sum_conv {ι : Type*} (s : Finset ι) (A : ι → Measure ℝ) (ν : Measure ℝ)
    [∀ i, IsFiniteMeasure (A i)] [SFinite ν] : (∑ i ∈ s, A i) ∗ ν = ∑ i ∈ s, A i ∗ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_conv, ih, Finset.sum_insert hi]

private theorem cauchyConv_assoc (A B C : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (A n)]
    [∀ n, IsFiniteMeasure (B n)] [∀ n, IsFiniteMeasure (C n)] (n : ℕ) :
    cprod (· ∗ ·) (cprod (· ∗ ·) A B) C n = cprod (· ∗ ·) A (cprod (· ∗ ·) B C) n := by
  have hR {s : Finset ℕ} (ν : Measure ℝ) [SFinite ν] (f : ℕ → Measure ℝ)
      [∀ i, IsFiniteMeasure (f i)] : ν ∗ (∑ i ∈ s, f i) = ∑ i ∈ s, ν ∗ f i := by
    rw [conv_comm, finset_sum_conv]; exact Finset.sum_congr rfl fun _ _ ↦ conv_comm _ _
  simp only [cprod, finset_sum_conv, hR, conv_assoc]
  exact sum_range_sum_range_assoc (fun i j k ↦ A i ∗ (B j ∗ C k)) n

private theorem nsmul_cauchyConv (A B : ℕ → Measure ℝ) [∀ n, SFinite (B n)]
    (n : ℕ) : n • cprod (· ∗ ·) A B n =
      cprod (· ∗ ·) (fun k ↦ k • A k) B n + cprod (· ∗ ·) A (fun k ↦ k • B k) n := by
  simp only [cprod, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have h : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Nat.add_sub_of_le h, add_nsmul, Nat.add_sub_of_le h]
    simp only [← Nat.cast_smul_eq_nsmul ℝ≥0∞, conv_smul_left, conv_smul_right]

private theorem cprod_restrictPow_compl_zero {A : ℕ → Measure ℝ}
    {S U : Set ℝ} (hU : MeasurableSet U) (hA : ∀ k, A k Sᶜ = 0)
    (hadd : ∀ x ∈ S, ∀ y ∈ U, x + y ∈ U) (n : ℕ) :
    cprod (· ∗ ·) A (restrictPow μ U) n Uᶜ = 0 := by
  rw [cprod, FunLike.coe_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
    by_cases h : n - k = 0
    · simp [restrictPow, h]
    · simp only [restrictPow, h, ↓reduceIte]
      exact conv_apply_compl_eq_zero hU hadd (hA k) (by simp [restrict_apply hU.compl])

private theorem nsmul_convolutionPower_eq_cauchyConv [IsProbabilityMeasure μ] (strict : Bool)
    (n : ℕ) : n • μ.convolutionPower n = cprod (· ∗ ·) μ.convolutionPower
      (restrictPow μ (allowed strict)) n + cprod (· ∗ ·) μ.convolutionPower
      (restrictPow μ (allowed strict)ᶜ) n := by
  rw [show cprod (· ∗ ·) μ.convolutionPower (restrictPow μ (allowed strict)) n + cprod (· ∗ ·)
      μ.convolutionPower (restrictPow μ (allowed strict)ᶜ) n = cprod (· ∗ ·) μ.convolutionPower
      (fun k ↦ restrictPow μ (allowed strict) k + restrictPow μ (allowed strict)ᶜ k) n by
        simp only [cprod, conv_add, Finset.sum_add_distrib],
    cprod_eq_sum_Icc (by simp [restrictPow]), show (∑ k ∈ Finset.Icc 1 n, μ.convolutionPower (n - k)
      ∗ (restrictPow μ (allowed strict) k + restrictPow μ (allowed strict)ᶜ k)) =
      ∑ _ ∈ Finset.Icc 1 n, μ.convolutionPower n from Finset.sum_congr rfl fun k hk ↦ by
        obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hk
        simp only [restrictPow, Nat.ne_of_gt h1, ↓reduceIte, restrict_add_restrict_compl
          (measurableSet_allowed strict), ← convolutionPower_add, Nat.sub_add_cancel hn],
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]

private theorem nsmul_killedWalk_and_dual_step [IsProbabilityMeasure μ] (strict : Bool) {n : ℕ}
    (ih : ∀ k < n, k • μ.killedWalk strict 0 k = cprod (· ∗ ·) (μ.killedWalk strict 0)
        (restrictPow μ (allowed strict)) k ∧ k • dualWalk μ strict k =
        cprod (· ∗ ·) (dualWalk μ strict) (restrictPow μ (allowed strict)ᶜ) k) :
    n • μ.killedWalk strict 0 n + n • dualWalk μ strict n =
      cprod (· ∗ ·) (μ.killedWalk strict 0) (restrictPow μ (allowed strict)) n +
        cprod (· ∗ ·) (dualWalk μ strict) (restrictPow μ (allowed strict)ᶜ) n := by
  set D := μ.killedWalk strict 0; set J := dualWalk μ strict
  set Pp := restrictPow μ (allowed strict); set Pm := restrictPow μ (allowed strict)ᶜ
  have _ : ∀ k, IsFiniteMeasure (J k) := fun _ ↦ by
    dsimp only [J, dualWalk]; rw [neg_def]; infer_instance
  have hG : μ.convolutionPower = cprod (· ∗ ·) D J :=
    funext (convolutionPower_eq_sum_killedWalk_conv strict)
  have hsum : cprod (· ∗ ·) (fun k ↦ k • D k) J n + cprod (· ∗ ·) D (fun k ↦ k • J k) n =
      cprod (· ∗ ·) (cprod (· ∗ ·) D Pp) J n + cprod (· ∗ ·) D (cprod (· ∗ ·) J Pm) n := by
    rw [← nsmul_cauchyConv D J n, ← congrFun hG n, nsmul_convolutionPower_eq_cauchyConv strict n,
      hG, cauchyConv_assoc D J Pp, show cprod (· ∗ ·) J Pp = cprod (· ∗ ·) Pp J from
        funext fun m ↦ cprod_comm (fun _ _ ↦ conv_comm _ _) m,
      ← cauchyConv_assoc D Pp J, cauchyConv_assoc D J Pm]
  have hR (A : ℕ → Measure ℝ) [∀ k, SFinite (A k)] : cprod (· ∗ ·) A J n =
      A n + ∑ k ∈ Finset.range n, A k ∗ J (n - k) := by rw [cprod, Finset.sum_range_succ,
    Nat.sub_self, show J 0 = dirac 0 by simp [J, neg_def], conv_dirac_zero, add_comm]
  have hL (B : ℕ → Measure ℝ) [∀ k, SFinite (B k)] : cprod (· ∗ ·) D B n =
      B n + ∑ k ∈ Finset.range n, D (n - k) ∗ B k := by rw [cprod, sum_range_succ_reflect
    (fun i j ↦ D i ∗ B j), Finset.sum_range_succ, Nat.sub_self, show D 0 = dirac 0 from
      killedWalk_zero strict 0, dirac_zero_conv, add_comm]
  rw [hR (fun k ↦ k • D k), hL (fun k ↦ k • J k), hR (cprod (· ∗ ·) D Pp), hL (cprod (· ∗ ·) J Pm),
    show ∑ k ∈ Finset.range n, (k • D k) ∗ J (n - k) = ∑ k ∈ Finset.range n,
      cprod (· ∗ ·) D Pp k ∗ J (n - k) from Finset.sum_congr rfl fun k hk ↦ by
        rw [(ih k (Finset.mem_range.mp hk)).left],
    show ∑ k ∈ Finset.range n, D (n - k) ∗ (k • J k) = ∑ k ∈ Finset.range n,
      D (n - k) ∗ cprod (· ∗ ·) J Pm k from Finset.sum_congr rfl fun k hk ↦ by
        rw [(ih k (Finset.mem_range.mp hk)).right]] at hsum
  set R := (∑ k ∈ Finset.range n, cprod (· ∗ ·) D Pp k ∗ J (n - k)) +
    ∑ k ∈ Finset.range n, D (n - k) ∗ cprod (· ∗ ·) J Pm k
  ext s _
  have h' := congrArg (fun ρ : Measure ℝ ↦ ρ s)
    (show (n • D n + n • J n) + R = (cprod (· ∗ ·) D Pp n + cprod (· ∗ ·) J Pm n) + R by
      simpa only [R, add_assoc, add_left_comm] using hsum)
  exact (ENNReal.add_left_inj (measure_ne_top R s)).mp (by simpa only [add_apply] using h')

private theorem nsmul_killedWalk_and_dual_eq [IsProbabilityMeasure μ] (strict : Bool) :
    ∀ n : ℕ, n • μ.killedWalk strict 0 n =
        cprod (· ∗ ·) (μ.killedWalk strict 0) (restrictPow μ (allowed strict)) n ∧
      n • dualWalk μ strict n =
        cprod (· ∗ ·) (dualWalk μ strict) (restrictPow μ (allowed strict)ᶜ) n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cprod, restrictPow]
    have hc := nsmul_killedWalk_and_dual_step strict ih
    have hDPp := cprod_restrictPow_compl_zero (μ := μ) (measurableSet_allowed strict)
      (killedWalk_apply_compl_Ici_zero (μ := μ) strict) (fun _ hx _ hy ↦ by
        cases strict <;> simp only [allowed_false, allowed_true, mem_Ici, mem_Ioi] at hx hy ⊢ <;>
          linarith) n
    have hJPm : cprod (· ∗ ·) (dualWalk μ strict) (restrictPow μ (allowed strict)ᶜ) n
        (allowed strict) = 0 := by
      simpa only [compl_compl] using cprod_restrictPow_compl_zero (μ := μ) (S := Iic 0)
        (measurableSet_allowed strict).compl (fun m ↦ by
          rw [dualWalk, neg_apply]
          convert killedWalk_apply_compl_Ici_zero (μ := μ.neg) (!strict) m using 2; ext x; simp)
        (fun _ hx _ hy ↦ by
          cases strict <;> simp only [allowed_false, allowed_true, mem_compl_iff, mem_Iic,
            mem_Ici, mem_Ioi, not_le, not_lt] at hx hy ⊢ <;> linarith) n
    have hJ : dualWalk μ strict n (allowed strict) = 0 := by
      rw [dualWalk, neg_apply]; convert killedWalk_apply_compl_allowed (μ := μ.neg) (!strict) hn
        using 2; ext x; simpa using (mem_compl_allowed_iff (!strict) x).symm
    have hae (ν : Measure ℝ) {s : Set ℝ} (h : ν sᶜ = 0) : ν.restrict s = ν :=
      restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.mp h).mono fun _ ↦ not_not.mp)
    have hae' (ν : Measure ℝ) (h : ν (allowed strict) = 0) : ν.restrict (allowed strict)ᶜ = ν :=
      hae ν (by rwa [compl_compl])
    have hr (ν : Measure ℝ) (s : Set ℝ) : (n • ν).restrict s = n • ν.restrict s := by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, restrict_smul, Nat.cast_smul_eq_nsmul]
    refine ⟨?_, ?_⟩
    · simpa only [restrict_add, hr, hae _ (killedWalk_apply_compl_allowed strict hn),
        restrict_eq_zero.mpr hJ, smul_zero, add_zero, hae _ hDPp,
        restrict_eq_zero.mpr hJPm] using congrArg (·.restrict (allowed strict)) hc
    · simpa only [restrict_add, hr, restrict_eq_zero.mpr (killedWalk_apply_compl_allowed strict hn),
        hae' _ hJ, smul_zero, zero_add, restrict_eq_zero.mpr hDPp, hae' _ hJPm] using
        congrArg (·.restrict (allowed strict)ᶜ) hc

/-- **Killed-walk convolution identity.** -/
theorem nsmul_killedWalk_eq_sum_conv (strict : Bool) (n : ℕ) :
    n • μ.killedWalk strict 0 n = ∑ k ∈ Finset.Icc 1 n,
      μ.killedWalk strict 0 (n - k) ∗ (μ.convolutionPower k).restrict (allowed strict) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [killedWalk_zero_of_not_prob hμ]
  rw [(nsmul_killedWalk_and_dual_eq strict n).left, cprod_eq_sum_Icc (by simp [restrictPow])]
  exact Finset.sum_congr rfl fun _ h ↦ by
    simp [restrictPow, Nat.ne_of_gt (Finset.mem_Icc.mp h).left]

/-- Killed-walk convolution identity expressed with the pushforward law of `position 0 k`. -/
theorem nsmul_killedWalk_eq_sum_conv_map (strict : Bool) (n : ℕ) :
    n • μ.killedWalk strict 0 n = ∑ k ∈ Finset.Icc 1 n, μ.killedWalk strict 0 (n - k) ∗
      (((infinitePi fun _ : ℕ ↦ μ).map (position 0 k)).restrict (allowed strict)) := by
  by_cases hμ : IsProbabilityMeasure μ
  · simpa only [infinitePi_map_position_zero] using nsmul_killedWalk_eq_sum_conv strict n
  · simp [killedWalk_zero_of_not_prob hμ]

/-- Survival-probability recursion in `ℝ≥0∞`. -/
theorem mul_killedWalk_univ_eq_sum (strict : Bool) (n : ℕ) :
    (n : ℝ≥0∞) * μ.killedWalk strict 0 n univ = ∑ k ∈ Finset.Icc 1 n,
      μ.killedWalk strict 0 (n - k) univ * μ.convolutionPower k (allowed strict) := by
  simpa only [smul_apply, nsmul_eq_mul, FunLike.coe_sum, Finset.sum_apply, conv_apply_univ,
    restrict_apply_univ] using congrArg (· univ) (nsmul_killedWalk_eq_sum_conv (μ := μ) strict n)

/-- **Survival-probability recursion.** `n * q_n = ∑_{k=1}^n q_{n - k} * G_k(allowed strict)`. -/
theorem mul_survivalProb_eq_sum (strict : Bool) (n : ℕ) :
    (n : ℝ) * μ.survivalProb strict 0 n = ∑ k ∈ Finset.Icc 1 n,
      μ.survivalProb strict 0 (n - k) * (μ.convolutionPower k).real (allowed strict) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [survivalProb_def, infinitePi_const_zero_of_not_prob hμ]
  have h := congrArg ENNReal.toReal (mul_killedWalk_univ_eq_sum (μ := μ) strict n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)] at h
  simpa only [ENNReal.toReal_mul, ← measureReal_def, ← survivalProb_eq_measureReal_killedWalk]
    using h

/-! ### Moment recursion, closed form, and Spitzer's expected running maximum -/

private theorem seqConv_assoc (u v w : ℕ → ℝ≥0∞) (n : ℕ) :
    cprod (· * ·) (cprod (· * ·) u v) w n = cprod (· * ·) u (cprod (· * ·) v w) n := by
  simp only [cprod, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_range_sum_range_assoc (fun i j k ↦ u i * (v j * w k)) n

private theorem seqConv_unique_of_mul_eq {d b p a : ℕ → ℝ≥0∞} (hb0 : b 0 = 0) (hp0 : p 0 = 0)
    (ha0 : a 0 = 0) (hd : ∀ m : ℕ, (m : ℝ≥0∞) * d m = cprod (· * ·) d p m)
    (hb : ∀ m : ℕ, (m : ℝ≥0∞) * b m = cprod (· * ·) b p m + cprod (· * ·) d a m) :
    ∀ m : ℕ, b m = cprod (· * ·) d (fun k ↦ if k = 0 then 0 else a k / (k : ℝ≥0∞)) m := by
  set c : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else a k / (k : ℝ≥0∞)
  have hc : (fun k : ℕ ↦ (k : ℝ≥0∞) * c k) = a := funext fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [c, ha0]
    · simp only [c, hk.ne', ↓reduceIte]
      exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hb0, cprod, c]
    have hcan (x : ℝ≥0∞) : (m : ℝ≥0∞) * x / (m : ℝ≥0∞) = x := by rw [div_eq_mul_inv,
      mul_comm (m : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.ne')
        (ENNReal.natCast_ne_top m), mul_one]
    have hmul : (m : ℝ≥0∞) * cprod (· * ·) d c m =
        cprod (· * ·) (fun k : ℕ ↦ (k : ℝ≥0∞) * d k) c m +
        cprod (· * ·) d (fun k : ℕ ↦ (k : ℝ≥0∞) * c k) m := by
      simp only [cprod, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have h : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Nat.add_sub_of_le h, Nat.cast_add, add_mul, Nat.add_sub_of_le h]; ring
    rw [hc, show (fun k : ℕ ↦ (k : ℝ≥0∞) * d k) = cprod (· * ·) d p from funext hd, seqConv_assoc,
      show cprod (· * ·) p c = cprod (· * ·) c p from
        funext fun k ↦ cprod_comm (fun _ _ ↦ mul_comm _ _) k, ← seqConv_assoc] at hmul
    have hbp : cprod (· * ·) b p m = cprod (· * ·) (cprod (· * ·) d c) p m :=
      Finset.sum_congr rfl fun k hk ↦ by
        rcases Nat.eq_zero_or_pos (m - k) with h0 | _
        · simp [h0, hp0]
        · rw [ih k (by have := Finset.mem_range.mp hk; omega)]
    rw [← hcan (b m), hb m, hbp, ← hmul, hcan]

private theorem lintegral_ofReal_conv_of_nonneg {ν₁ ν₂ : Measure ℝ} [SFinite ν₂]
    (h₁ : ν₁ (Ici 0)ᶜ = 0) (h₂ : ν₂ (Ici 0)ᶜ = 0) : ∫⁻ z, ENNReal.ofReal z ∂(ν₁ ∗ ν₂) =
      (∫⁻ x, ENNReal.ofReal x ∂ν₁) * ν₂ univ + ν₁ univ * ∫⁻ y, ENNReal.ofReal y ∂ν₂ := by
  rw [lintegral_conv (by fun_prop), lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp h₁).mono
      fun x hx ↦ by rw [lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp h₂).mono fun y hy ↦
        ENNReal.ofReal_add (not_lt.mp (by simpa using hx)) (not_lt.mp (by simpa using hy))),
        lintegral_add_left measurable_const, lintegral_const]),
    lintegral_add_right _ measurable_const, lintegral_const, lintegral_mul_const _ (by fun_prop),
    mul_comm (∫⁻ y, ENNReal.ofReal y ∂ν₂)]

/-- First-moment recursion for the killed endpoint measure in `ℝ≥0∞`. -/
theorem mul_lintegral_ofReal_killedWalk_eq_sum (strict : Bool) (n : ℕ) :
    (n : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal x ∂μ.killedWalk strict 0 n = ∑ k ∈ Finset.Icc 1 n,
      ((∫⁻ x, ENNReal.ofReal x ∂μ.killedWalk strict 0 (n - k)) *
          μ.convolutionPower k (allowed strict) +
        μ.killedWalk strict 0 (n - k) univ * ∫⁻ x, ENNReal.ofReal x ∂μ.convolutionPower k) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [killedWalk_zero_of_not_prob hμ]
  have h := congrArg (fun ν : Measure ℝ ↦ ∫⁻ x, ENNReal.ofReal x ∂ν)
    (nsmul_killedWalk_eq_sum_conv (μ := μ) strict n)
  rw [lintegral_smul_measure, nsmul_eq_mul, lintegral_finsetSum_measure] at h; rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_ofReal_conv_of_nonneg (killedWalk_apply_compl_Ici_zero strict (n - k)) (by
      rw [restrict_apply measurableSet_Ici.compl, show (Ici (0 : ℝ))ᶜ ∩ allowed strict = ∅ from
        eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, hB⟩ ↦ by cases strict <;> simp only [
          allowed_false, allowed_true, mem_compl_iff, mem_Ici, mem_Ioi, not_le] at hx hB <;>
          linarith, measure_empty]), restrict_apply_univ,
    ← lintegral_indicator (measurableSet_allowed strict)]
  congr 2; exact lintegral_congr fun x ↦ by
    by_cases hx : x ∈ allowed strict
    · simp [hx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_eq_zero.mpr (by cases strict <;> simp only [
        allowed_false, allowed_true, mem_Ici, mem_Ioi, not_le, not_lt] at hx <;> linarith)]

/-- **Closed form for the nonnegative first moment of the killed walk.** -/
theorem lintegral_ofReal_killedWalk_eq_sum (strict : Bool) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal x ∂μ.killedWalk strict 0 n = ∑ k ∈ Finset.Icc 1 n,
      μ.killedWalk strict 0 (n - k) univ *
        ((∫⁻ x, ENNReal.ofReal x ∂μ.convolutionPower k) / (k : ℝ≥0∞)) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [killedWalk_zero_of_not_prob hμ]
  set d := fun m ↦ μ.killedWalk strict 0 m univ
  set b := fun m ↦ ∫⁻ x, ENNReal.ofReal x ∂μ.killedWalk strict 0 m
  set p := fun m ↦ if m = 0 then (0 : ℝ≥0∞) else μ.convolutionPower m (allowed strict)
  set a := fun m ↦ if m = 0 then (0 : ℝ≥0∞) else ∫⁻ x, ENNReal.ofReal x ∂μ.convolutionPower m
  have hne {k m : ℕ} (hk : k ∈ Finset.Icc 1 m) : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).left
  have hr := seqConv_unique_of_mul_eq (d := d) (b := b) (p := p) (a := a) (by simp [b])
    (by simp [p]) (by simp [a])
    (fun m ↦ by rw [mul_killedWalk_univ_eq_sum strict m, cprod_eq_sum_Icc (by simp [p])]
                exact Finset.sum_congr rfl fun _ h ↦ by simp [d, p, hne h])
    (fun m ↦ by rw [mul_lintegral_ofReal_killedWalk_eq_sum strict m, cprod_eq_sum_Icc (by simp [p]),
                  cprod_eq_sum_Icc (by simp [a]), ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ h ↦ by simp [b, d, p, a, hne h]) n
  change b n = _; rw [hr, cprod_eq_sum_Icc (by simp)]
  exact Finset.sum_congr rfl fun _ hk ↦ by simp [d, a, hne hk]

/-- **Spitzer's identity for the expected running maximum (`ℝ≥0∞` form).** -/
theorem lintegral_ofReal_maxPartialSum_eq_sum (n : ℕ) :
    ∫⁻ w, ENNReal.ofReal (maxPartialSum n w) ∂(infinitePi fun _ : ℕ ↦ μ) = ∑ k ∈ Finset.Icc 1 n,
      (∫⁻ w, ENNReal.ofReal (position 0 k w) ∂(infinitePi fun _ : ℕ ↦ μ)) / (k : ℝ≥0∞) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [infinitePi_const_zero_of_not_prob hμ]
  set P := infinitePi fun _ : ℕ ↦ μ; set d := fun m ↦ μ.killedWalk false 0 m univ
  set j := fun m ↦ dualWalk μ false m univ
  set c := fun m ↦ if m = 0 then (0 : ℝ≥0∞) else
    (∫⁻ x, ENNReal.ofReal x ∂μ.convolutionPower m) / (m : ℝ≥0∞)
  have hsplit : ∫⁻ w, ENNReal.ofReal (maxPartialSum n w) ∂P =
      cprod (· * ·) (fun m ↦ ∫⁻ x, ENNReal.ofReal x ∂μ.killedWalk false 0 m) j n := by
    rw [← restrict_univ (μ := P), ← iUnion_isMaxSplit false n, lintegral_biUnion_finset
      (pairwiseDisjoint_isMaxSplit false n) (fun k _ ↦ measurableSet_isMaxSplit false n k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [setLIntegral_congr_fun (measurableSet_isMaxSplit false n k) fun _ hw ↦
          congrArg ENNReal.ofReal (position_eq_maxPartialSum_of_mem_isMaxSplit hk' hw).symm,
      lintegral_isMaxSplit false hk' (Φ := fun p ↦ ENNReal.ofReal p.fst) (by fun_prop)]
    simp only [lintegral_const, j, dualWalk]
    exact lintegral_mul_const _ (by fun_prop)
  have hdj : cprod (· * ·) d j = fun _ ↦ 1 := funext fun m ↦ by
    have hu := congrArg (· univ) (convolutionPower_eq_sum_killedWalk_conv (μ := μ) false m)
    rw [measure_univ, FunLike.coe_sum, Finset.sum_apply] at hu; rw [cprod, hu]
    exact Finset.sum_congr rfl fun _ _ ↦ (conv_apply_univ _ _).symm
  have hb : (fun m ↦ ∫⁻ x, ENNReal.ofReal x ∂μ.killedWalk false 0 m) = cprod (· * ·) d c :=
    funext fun m ↦ by
      rw [lintegral_ofReal_killedWalk_eq_sum false m, cprod_eq_sum_Icc (by simp [c])]
      exact Finset.sum_congr rfl fun _ hk ↦ by simp [d, c, Nat.ne_of_gt (Finset.mem_Icc.mp hk).left]
  rw [hsplit, hb, seqConv_assoc, show cprod (· * ·) c j = cprod (· * ·) j c from
    funext fun k ↦ cprod_comm (fun _ _ ↦ mul_comm _ _) k, ← seqConv_assoc, hdj,
    cprod_eq_sum_Icc (by simp [c])]
  exact Finset.sum_congr rfl fun k hk ↦ by dsimp only [c]; rw [one_mul, ite_eq_right
    (Nat.ne_of_gt (Finset.mem_Icc.mp hk).left), ← infinitePi_map_position_zero k,
    lintegral_map (by fun_prop) (measurable_position_right 0 k)]

/-! ### Integrability and Bochner form of Spitzer's expected running-maximum identity -/

/-- If `x ↦ max x 0` is `μ`-integrable, then `maxPartialSum n` is integrable. -/
theorem integrable_maxPartialSum (hμ : Integrable (fun x : ℝ ↦ max x 0) μ) (n : ℕ) :
    Integrable (maxPartialSum n) (infinitePi fun _ : ℕ ↦ μ) := by
  by_cases hp : IsProbabilityMeasure μ
  swap; · rw [infinitePi_const_zero_of_not_prob hp]; exact integrable_zero_measure
  exact (integrable_finsetSum (Finset.range n) fun i _ ↦ (⟨measurable_pi_apply i,
    infinitePi_map_eval _ i⟩ : MeasurePreserving (fun w : ℕ → ℝ ↦ w i) _ μ)
      |>.integrable_comp_of_integrable hμ).mono' (measurable_maxPartialSum n).aestronglyMeasurable
    (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (maxPartialSum_nonneg n w)]
                           exact maxPartialSum_le_sum_max_zero n w)

private theorem lintegral_ofReal_max_mul_le [IsProbabilityMeasure μ] (m M : ℕ) :
    (∫⁻ x, ENNReal.ofReal (max x 0) ∂μ) * (infinitePi fun _ : ℕ ↦ μ) {v | -(M : ℝ) ≤ position 0 m v}
      ≤ (∫⁻ w, ENNReal.ofReal (max (position 0 (m + 1) w) 0) ∂(infinitePi fun _ : ℕ ↦ μ)) +
        ENNReal.ofReal M * (infinitePi fun _ : ℕ ↦ μ) {v | -(M : ℝ) ≤ position 0 m v} := by
  set P := infinitePi fun _ : ℕ ↦ μ; set A : Set (ℕ → ℝ) := {v | -(M : ℝ) ≤ position 0 m v}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_position_right 0 m)
  rw [show ∫⁻ w, ENNReal.ofReal (max (position 0 (m + 1) w) 0) ∂P =
      ∫⁻ x, ∫⁻ v, ENNReal.ofReal (max (x + position 0 m v) 0) ∂P ∂μ by
    simp_rw [show ∀ w, position 0 (m + 1) w = w 0 + position 0 m (fun i ↦ w (i + 1)) from
      fun w ↦ by simpa [position_eq_add_sum] using (position_succ' 0 m w).symm]
    exact ((⟨by fun_prop, TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ fun _ ↦ μ⟩ :
      MeasurePreserving (fun w : ℕ → ℝ ↦ (w 0, fun i ↦ w (i + 1))) P (μ.prod P)).lintegral_comp
      (f := fun p : ℝ × (ℕ → ℝ) ↦ ENNReal.ofReal (max (p.fst + position 0 m p.snd) 0))
      (by fun_prop)).trans (lintegral_prod _ (by fun_prop))]
  have hle : ∫⁻ x, ∫⁻ _ in A, ENNReal.ofReal (max x 0) ∂P ∂μ ≤
      ∫⁻ x, ∫⁻ v in A, (ENNReal.ofReal (max (x + position 0 m v) 0) + ENNReal.ofReal M) ∂P ∂μ :=
    lintegral_mono fun x ↦ setLIntegral_mono' hA fun v hv ↦ by
      rw [← ENNReal.ofReal_add (le_max_right _ _) (Nat.cast_nonneg M)]
      have : -(M : ℝ) ≤ position 0 m v := hv
      exact ENNReal.ofReal_le_ofReal (max_le (by linarith [le_max_left (x + position 0 m v) 0])
        (by linarith [le_max_right (x + position 0 m v) 0, Nat.cast_nonneg (α := ℝ) M]))
  simp_rw [setLIntegral_const, lintegral_add_right _ measurable_const, setLIntegral_const] at hle
  rw [lintegral_mul_const _ (by fun_prop : Measurable (ENNReal.ofReal <| max · 0)),
    lintegral_const, measure_univ, mul_one] at hle
  exact hle.trans (add_le_add (lintegral_mono fun _ ↦ setLIntegral_le_lintegral A _) le_rfl)

/-- For `1 ≤ k`, `max S_k 0` is integrable under `μ` iff `x ↦ max x 0` is. -/
theorem integrable_max_position_zero_iff [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun w ↦ max (position 0 k w) 0) (infinitePi fun _ : ℕ ↦ μ) ↔
      Integrable (fun x : ℝ ↦ max x 0) μ := by
  set P := infinitePi fun _ : ℕ ↦ μ
  refine ⟨fun hint ↦ ?_, fun hμ ↦ (integrable_maxPartialSum hμ k).mono'
    ((measurable_position_right 0 k).max measurable_const).aestronglyMeasurable (.of_forall fun w ↦
      by rw [Real.norm_of_nonneg (le_max_right _ _)]
         exact max_le (le_maxPartialSum le_rfl w) (maxPartialSum_nonneg k w))⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M, hMpos⟩ : ∃ M : ℕ, 0 < P {v : ℕ → ℝ | -(M : ℝ) ≤ position 0 m v} := by
    by_contra h; push Not at h
    have hu : (⋃ M : ℕ, {v : ℕ → ℝ | -(M : ℝ) ≤ position 0 m v}) = univ :=
      eq_univ_of_forall fun v ↦ mem_iUnion.mpr
        (let ⟨M, hM⟩ := exists_nat_ge (-position 0 m v); ⟨M, neg_le.mp hM⟩)
    exact absurd (hu ▸ measure_iUnion_null fun M ↦ nonpos_iff_eq_zero.mp (h M)) (by simp)
  have hfin := (hasFiniteIntegral_iff_ofReal (f := fun w ↦ max (position 0 (m + 1) w) 0)
    (.of_forall fun _ ↦ le_max_right _ _)).mp hint.hasFiniteIntegral
  refine ⟨(measurable_id.max measurable_const).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (f := fun x : ℝ ↦ max x 0) (.of_forall fun _ ↦ le_max_right _ _)).mpr ?_⟩
  by_contra htop; rw [not_lt, top_le_iff] at htop
  have hb := lintegral_ofReal_max_mul_le (μ := μ) m M; rw [htop, ENNReal.top_mul hMpos.ne'] at hb
  exact not_le_of_gt (ENNReal.add_lt_top.mpr
    ⟨hfin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩) hb

/-- For `1 ≤ n`, `maxPartialSum n` is integrable under `μ` iff `x ↦ max x 0` is. -/
theorem integrable_maxPartialSum_iff [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) :
    Integrable (maxPartialSum n) (infinitePi fun _ : ℕ ↦ μ) ↔
      Integrable (fun x : ℝ ↦ max x 0) μ :=
  ⟨fun hint ↦ (integrable_max_position_zero_iff le_rfl).mp <| hint.mono'
      ((measurable_position_right 0 1).max measurable_const).aestronglyMeasurable
      (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (le_max_right _ _)]
                             exact max_le (le_maxPartialSum hn w) (maxPartialSum_nonneg n w)),
    fun hμ ↦ integrable_maxPartialSum hμ n⟩

/-- **Spitzer's identity for the expected running maximum.** -/
theorem integral_maxPartialSum_eq_sum (n : ℕ) :
    (∫ w, maxPartialSum n w ∂(infinitePi fun _ : ℕ ↦ μ)) = ∑ k ∈ Finset.Icc 1 n,
      (∫ w, max (position 0 k w) 0 ∂(infinitePi fun _ : ℕ ↦ μ)) / (k : ℝ) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap; · simp [infinitePi_const_zero_of_not_prob hμ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hint : Integrable (fun x : ℝ ↦ max x 0) μ
  · have hSk (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :=
      (integrable_max_position_zero_iff (Finset.mem_Icc.mp hk).left).mpr hint
    have hr := congrArg ENNReal.toReal (lintegral_ofReal_maxPartialSum_eq_sum (μ := μ) n)
    rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall (maxPartialSum_nonneg n))
      (integrable_maxPartialSum hint n).aestronglyMeasurable] at hr
    rw [hr, ENNReal.toReal_sum fun k hk ↦ ENNReal.div_ne_top (by simpa [ENNReal.ofReal_max] using
      ((hasFiniteIntegral_iff_ofReal (f := fun w ↦ max (position 0 k w) 0) (.of_forall fun _ ↦
        le_max_right _ _)).mp (hSk k hk).hasFiniteIntegral).ne)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hk).left))]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, integral_eq_lintegral_of_nonneg_ae
        (f := fun w ↦ max (position 0 k w) 0) (.of_forall fun _ ↦ le_max_right _ _)
        (hSk k hk).aestronglyMeasurable]
      congr 2; exact lintegral_congr fun _ ↦ by simp [ENNReal.ofReal_max]
  · rw [integral_undef (mt (integrable_maxPartialSum_iff hn).mp hint)]
    exact (Finset.sum_eq_zero fun k hk ↦ by rw [integral_undef
      (mt (integrable_max_position_zero_iff (Finset.mem_Icc.mp hk).left).mp hint), zero_div]).symm

/-- **Transfer of Spitzer's expected running-maximum identity** to any i.i.d. real sequence `X`. -/
theorem integral_sup'_partialSum_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hl : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P) (n : ℕ) :
    (∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (partialSum X · ω) ∂P) =
      ∑ k ∈ Finset.Icc 1 n, (∫ ω, max (partialSum X k ω) 0 ∂P) / (k : ℝ) := by
  have hw := hi.hasLaw_infinitePi hl (AEMeasurable.of_eval fun i ↦ (hl i).aemeasurable)
  have hp (j : ℕ) (ω : Ω) : partialSum X j ω = position 0 j (X · ω) := by
    simp [position_eq_add_sum, partialSum_apply]
  rw [show (fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (partialSum X · ω)) =
      maxPartialSum n ∘ (fun ω i ↦ X i ω) from funext fun ω ↦ Finset.sup'_congr
        Finset.nonempty_range_add_one rfl fun j _ ↦ hp j ω,
    hw.integral_comp (measurable_maxPartialSum n).aestronglyMeasurable,
    integral_maxPartialSum_eq_sum n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [show (fun ω ↦ max (partialSum X k ω) 0) =
    (fun w ↦ max (position 0 k w) 0) ∘ (fun ω i ↦ X i ω) from funext fun ω ↦ by simp [hp k ω],
    hw.integral_comp ((measurable_position_right 0 k).max measurable_const).aestronglyMeasurable]

end MeasureTheory.Measure

end

/-! ### Concrete checks and sharpness examples -/

section Checks

open MeasureTheory ProbabilityTheory Set TauCeti.Probability TauCeti.Probability.RandomWalk
open scoped ENNReal

/-- Deterministic drift check: for `μ = dirac c` with `0 ≤ c`, `E[M_n] = n * c`. -/
example (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∫ w, maxPartialSum n w ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.dirac c) = n * c := by
  rw [Measure.integral_maxPartialSum_eq_sum, Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← integral_map (f := fun x : ℝ ↦ max x 0) (measurable_position_right 0 k).aemeasurable
      (by fun_prop), Measure.infinitePi_map_position_zero, Measure.convolutionPower_dirac,
    integral_dirac, nsmul_eq_mul, max_eq_left (mul_nonneg (Nat.cast_nonneg k) hc),
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hk).left))]

/-- Fair-sign survival probabilities (`q_1 = 1/2`, `q_2 = 1/2` closed vs `1/4` strict) and
expected running maxima (`E[M_1] = 1/2`, `E[M_2] = 3/4`). -/
example : (∀ s, rademacherMeasure.survivalProb s 0 1 = 1 / 2) ∧
    (∀ s, rademacherMeasure.survivalProb s 0 2 = if s then 1 / 4 else 1 / 2) ∧
    (∫ w, maxPartialSum 1 w ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)) = 1 / 2 ∧
    (∫ w, maxPartialSum 2 w ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)) = 3 / 4 := by
  set ν₂ : Measure ℝ := (1 / 4 : NNReal) • Measure.dirac (-2 : ℝ) +
    (1 / 2 : NNReal) • Measure.dirac 0 + (1 / 4 : NNReal) • Measure.dirac 2
  have h2pow : rademacherMeasure.convolutionPower 2 = ν₂ := by
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_one,
      rademacherMeasure_conv_rademacherMeasure]
  have hm1 (s : Bool) : rademacherMeasure.real (allowed s) = 1 / 2 := by
    rw [measureReal_def, rademacherMeasure_apply]
    cases s <;> norm_num [allowed_true, allowed_false]
  have hq1 (s : Bool) : rademacherMeasure.survivalProb s 0 1 = 1 / 2 := by
    simpa [Measure.convolutionPower_one, hm1] using
      Measure.mul_survivalProb_eq_sum (μ := rademacherMeasure) s 1
  have hq2 (s : Bool) : rademacherMeasure.survivalProb s 0 2 = if s then 1 / 4 else 1 / 2 := by
    have h := Measure.mul_survivalProb_eq_sum (μ := rademacherMeasure) s 2
    rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide)] at h
    simp only [show 2 - 1 = 1 by decide, Nat.sub_self, Measure.survivalProb_zero,
      Measure.convolutionPower_one, one_mul, hq1, hm1, h2pow, measureReal_def] at h
    cases s
    · rw [show ν₂ (allowed false) = (2⁻¹ + 4⁻¹ : ℝ≥0∞) by simp [ν₂, allowed_false,
        Measure.dirac_apply' _ measurableSet_Ici], ENNReal.toReal_add (by simp) (by simp)] at h
      norm_num at h ⊢; linarith
    · rw [show ν₂ (allowed true) = (4⁻¹ : ℝ≥0∞) by simp [ν₂, allowed_true,
        Measure.dirac_apply' _ measurableSet_Ioi]] at h; norm_num at h ⊢; linarith
  have hmap (k : ℕ) : (∫ w, max (position 0 k w) 0 ∂Measure.infinitePi fun _ : ℕ ↦
      rademacherMeasure) = ∫ x, max x 0 ∂rademacherMeasure.convolutionPower k := by
    rw [← integral_map (f := fun x : ℝ ↦ max x 0) (measurable_position_right 0 k).aemeasurable
      (by fun_prop), Measure.infinitePi_map_position_zero]
  have hE1 : (∫ w, max (position 0 1 w) 0 ∂Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure) =
      1 / 2 := by rw [hmap, Measure.convolutionPower_one, integral_rademacherMeasure]; norm_num
  have hE2 : (∫ w, max (position 0 2 w) 0 ∂Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure) =
      1 / 2 := by
    rw [hmap, h2pow, integral_eq_lintegral_of_nonneg_ae (f := fun y : ℝ ↦ max y 0)
      (.of_forall fun _ ↦ le_max_right _ _) (by fun_prop)]
    simp [ν₂, ENNReal.smul_def, lintegral_add_measure, lintegral_smul_measure,
      ENNReal.ofReal_eq_zero.mpr (by norm_num : (-2 : ℝ) ≤ 0)]; norm_num
  exact ⟨hq1, hq2, by simp [Measure.integral_maxPartialSum_eq_sum 1, hE1],
    by rw [Measure.integral_maxPartialSum_eq_sum 2, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by decide), hE1, hE2]; norm_num⟩

/-- Sharpness of `[IsProbabilityMeasure μ]` in `convolutionPower_eq_sum_killedWalk_conv`. -/
example : let μ : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac 1
    μ.convolutionPower 1 ≠ ∑ k ∈ Finset.range 2,
      μ.killedWalk false 0 k ∗ (μ.neg.killedWalk true 0 (1 - k)).neg := by
  intro μ h; have hn : ¬ IsProbabilityMeasure μ := fun hp ↦ by simpa [μ] using hp.measure_univ
  have hr (k : ℕ) : μ.killedWalk false 0 k = 0 := by rw [Measure.killedWalk_def,
    TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure (fun hp ↦ hn (hp 0))]; simp
  simpa [μ, hr] using congrArg (· univ) h

/-- Sharpness of `1 ≤ n` in `killedWalk_apply_compl_allowed`. -/
example : (Measure.dirac (0 : ℝ)).killedWalk true 0 0 (allowed true)ᶜ ≠ 0 := by
  simp [Measure.killedWalk_zero, allowed_true]

/-- Sharpness of `1 ≤ n` in `integrable_maxPartialSum_iff`. -/
example :
    let μ : Measure ℝ := Measure.sum fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (2 ^ m)
    IsProbabilityMeasure μ ∧ Integrable (maxPartialSum 0) (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
      ¬ Integrable (fun x : ℝ ↦ max x 0) μ := by
  intro μ
  refine ⟨⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]; simp only [smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
          ENNReal.toReal_sub_of_le (by simp) (by simp)]; norm_num]
      exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩,
    by rw [show maxPartialSum 0 = 0 from funext maxPartialSum_zero]; exact integrable_zero _ _ _,
    fun hint ↦ ((hasFiniteIntegral_iff_ofReal (f := fun x : ℝ ↦ max x 0)
      (.of_forall fun _ ↦ le_max_right _ _)).mp hint.hasFiniteIntegral).ne (by
      rw [lintegral_sum_measure]; simp_rw [fun m : ℕ ↦ show ∫⁻ x, ENNReal.ofReal (max x 0) ∂
        (((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (2 ^ m)) = (2 : ℝ≥0∞)⁻¹ by
        rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), max_eq_left (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, pow_succ, smul_eq_mul,
          mul_right_comm, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp))⟩

end Checks
