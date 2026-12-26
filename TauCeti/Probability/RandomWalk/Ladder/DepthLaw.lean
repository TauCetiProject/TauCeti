/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Ladder.Basic
public import TauCeti.Probability.Renewal.Basic
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Independence.Restart
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.ProductMeasure

/-!
# Laws of descending ladder depths

When the first ladder epoch is almost surely finite, the successive depths have the
convolution powers of the first depth law. These laws give the terms of the renewal
series for descending records.

A weak descent can have depth zero. The probability of such a tie is the same for a walk
and its reflection when both first weak epochs are almost surely finite. When a strict
descent occurs almost surely, conditioning on positive depth gives the strict ladder law.

## References

* F. Caravenna and L. Chaumont, *An invariance principle for random walk bridges conditioned
  to stay positive*, arXiv:1204.6148v2, §3.2.
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta-Heyde norming for branching
  random walks under optimal assumptions*, arXiv:1902.05330v3, Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti.Probability.RandomWalk

variable (μ : Measure ℝ)

/-- The law of the first descending ladder depth. A failed search contributes depth zero. -/
def ladderDepthLaw (weak : Bool) : Measure ℝ≥0 :=
  (infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1)

variable {μ} {weak : Bool}

theorem ladderDepthLaw_def (weak : Bool) :
    μ.ladderDepthLaw weak = (infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1) := (rfl)

theorem ladderDepthLaw_apply (weak : Bool) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    μ.ladderDepthLaw weak A = infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak 1 ⁻¹' A) := by
  rw [ladderDepthLaw_def, map_apply (measurable_ladderDepth weak 1) hA]

instance isProbabilityMeasure_ladderDepthLaw [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.ladderDepthLaw weak) := by
  rw [ladderDepthLaw_def]
  exact (isProbabilityMeasure_map_iff (measurable_ladderDepth weak 1).aemeasurable).2 inferInstance

end MeasureTheory.Measure

namespace TauCeti.Probability.RandomWalk

open _root_.MeasureTheory.Measure

variable {μ : Measure ℝ} {weak : Bool}

/-- When the epoch is almost surely finite, split the depth event over its finite times. -/
theorem measure_ladderDepth_preimage_eq_tsum {k : ℕ}
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak k w ≠ ⊤) (A : Set ℝ≥0) :
    infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak k ⁻¹' A) =
      ∑' n : ℕ, infinitePi (fun _ : ℕ ↦ μ)
        {w | ladderTime weak k w = n ∧ ladderDepth weak k w ∈ A} := by
  have hm : Measurable fun w ↦ (ladderTime weak k w).untop₀ := by fun_prop
  rw [← tsum_measure_inter_preimage_singleton hm]
  refine tsum_congr fun n ↦ measure_congr ?_
  filter_upwards [hfin] with w hw
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast hw
  simp [hm, and_comm]

variable [IsProbabilityMeasure μ]

/-- When the first ladder epoch is almost surely finite, the depth at the `k`-th epoch has
the `k`-fold convolution power of the first depth law. -/
theorem hasLaw_ladderDepth
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    HasLaw (ladderDepth weak k) ((μ.ladderDepthLaw weak).convolutionPower k)
      (infinitePi fun _ : ℕ ↦ μ) := by
  let X := fun i w ↦ (ladderIncrement weak i w).2
  have hi : iIndepFun X (infinitePi fun _ : ℕ ↦ μ) :=
    (iIndepFun_ladderIncrement hfin).comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hzero : X 0 = ladderDepth weak 1 := by ext w; simp [X]
  rw [ladderDepthLaw_def, ← hzero]
  apply (hasLaw_arrival hi (fun i ↦
    (identDistrib_ladderIncrement hfin i).comp measurable_snd) k).congr
  filter_upwards [ae_forall_ladderTime_ne_top hfin] with w hw
  induction k with
  | zero => simp
  | succ k ih =>
    rw [arrival_succ, ← ih]
    exact (ladderDepth_add_snd_ladderIncrement (hw (k + 1))).symm

/-- If a strict descent occurs almost surely, the increment law charges the negative half-line. -/
theorem measure_Iio_pos_of_ae_ladderTime_false_one_ne_top
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime false 1 w ≠ ⊤) :
    0 < μ (Iio 0) := by
  by_contra! h
  have ha : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∀ i, 0 ≤ w i := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hi := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).quasiMeasurePreserving
    exact hi.ae ((measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)).mono
      fun x hx ↦ not_lt.mp hx)
  obtain ⟨w, hf, ha'⟩ := (hfin.and ha).exists
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast hf
  have hs : w ∈ survives false 0 n := by
    refine mem_survives.2 fun j _ ↦ ?_
    simp only [allowed_false, mem_Ici, position_eq_add_sum, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ ha' i
  exact (natCast_lt_ladderTime_one_iff.2 hs).ne hn.symm

/-- A first weak return to zero at time `n` is preserved by reversing and negating the
first `n` increments. The intermediate heights occur in reverse order. -/
private theorem ladderTime_true_one_eq_and_position_eq_zero_iff (n : ℕ) (w : ℕ → ℝ) :
    (ladderTime true 1 w = n ∧ position 0 n w = 0) ↔
      (ladderTime true 1 (fun i ↦ -n.reversePrefix w i) = n ∧
        position 0 n (fun i ↦ -n.reversePrefix w i) = 0) := by
  have hp (j : ℕ) (hj : j ≤ n) :
      position 0 j (fun i ↦ -n.reversePrefix w i) =
        -(position 0 n w - position 0 (n - j) w) := by
    simpa only [neg_zero, position_reversePrefix 0 hj, zero_add] using
      position_neg 0 j (n.reversePrefix w)
  by_cases hz : position 0 n w = 0
  swap
  · simp [hp n le_rfl, hz]
  simp only [ladderTime_one_eq_natCast_iff, allowed_true, mem_Ioi, not_lt, hp n le_rfl,
    hz, tsub_self, position_zero, sub_zero, neg_zero, le_refl, true_and, and_true]
  refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [hp j hj.2.le, hz, zero_sub, neg_neg]
    exact h _ ⟨Nat.sub_pos_of_lt hj.2, Nat.sub_lt (hj.1.trans hj.2.le) hj.1⟩
  · have := h (n - j) ⟨Nat.sub_pos_of_lt hj.2, Nat.sub_lt (hj.1.trans hj.2.le) hj.1⟩
    rwa [hp _ (Nat.sub_le _ _), hz, zero_sub, neg_neg, Nat.sub_sub_self hj.2.le] at this

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ}

/-- Split the atom at zero over the times of the first weak descent. -/
private theorem ladderDepthLaw_true_singleton_zero_eq_tsum
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    μ.ladderDepthLaw true {0} = ∑' n : ℕ, infinitePi (fun _ : ℕ ↦ μ)
      {w | ladderTime true 1 w = n ∧ position 0 n w = 0} := by
  rw [ladderDepthLaw_apply true (measurableSet_singleton _),
    measure_ladderDepth_preimage_eq_tsum hfin]
  refine tsum_congr fun n ↦ ?_
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact and_congr_right fun hn ↦ by
    rw [← NNReal.coe_eq_zero, coe_ladderDepth_of_eq_natCast hn, neg_eq_zero]

/-- **Symmetry of the tie probability.** The first weak descent and ascent have the same
probability of returning to zero when both epochs are almost surely finite. -/
theorem ladderDepthLaw_true_singleton_zero_eq_neg
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    (hneg : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ.neg, ladderTime true 1 w ≠ ⊤) :
    μ.ladderDepthLaw true {0} = μ.neg.ladderDepthLaw true {0} := by
  rw [ladderDepthLaw_true_singleton_zero_eq_tsum hfin,
    ladderDepthLaw_true_singleton_zero_eq_tsum hneg]
  refine tsum_congr fun n ↦ ?_
  have hr : MeasurePreserving (fun (w : ℕ → ℝ) i ↦ -w i) (infinitePi fun _ : ℕ ↦ μ)
      (infinitePi fun _ : ℕ ↦ μ.neg) :=
    ⟨by fun_prop, TauCeti.MeasureTheory.Measure.infinitePi_map_pi'
      (fun _ : ℕ ↦ μ) fun _ ↦ measurable_neg⟩
  have hm : MeasurableSet {w | ladderTime true 1 w = n ∧ position 0 n w = 0} :=
    ((measurable_ladderTime true 1) (measurableSet_singleton (n : WithTop ℕ))).inter
      (measurable_position_right 0 n (measurableSet_singleton 0))
  have hp := hr.comp (TauCeti.measurePreserving_reversePrefix μ n)
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  congr 1
  exact Set.ext (ladderTime_true_one_eq_and_position_eq_zero_iff n)

variable [IsProbabilityMeasure μ]

/-- If the increment law charges the negative half-line, the first depth law assigns
mass less than one to zero for either ladder. -/
theorem ladderDepthLaw_singleton_zero_lt_one (h : 0 < μ (Iio 0)) (weak : Bool) :
    μ.ladderDepthLaw weak {0} < 1 := by
  rw [← tsub_pos_iff_lt, ← prob_compl_eq_one_sub (measurableSet_singleton _),
    ladderDepthLaw_apply weak (measurableSet_singleton _).compl]
  rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).measure_preimage
    measurableSet_Iio.nullMeasurableSet] at h
  refine h.trans_le (measure_mono fun w hw ↦ ?_)
  have hw' : w 0 < 0 := hw
  have ht : ladderTime weak 1 w = ↑(1 : ℕ) := by
    rw [ladderTime_one_eq_natCast_iff]
    cases weak <;> simp [position_eq_add_sum, hw', hw'.le]
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, ← NNReal.coe_eq_zero,
    coe_ladderDepth_of_eq_natCast ht, position_succ, position_zero, zero_add, neg_eq_zero]
  exact hw'.ne

/-- At a tie the remaining strict depth has its original law, independently of the tie. -/
private theorem measure_tie_inter_ladderDepth_false
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    infinitePi (fun _ : ℕ ↦ μ) (ladderDepth true 1 ⁻¹' {0} ∩ ladderDepth false 1 ⁻¹' A) =
      μ.ladderDepthLaw true {0} * μ.ladderDepthLaw false A := by
  let tail := stoppedValue (fun n w ↦ (shift ℝ)^[n] w) (ladderTime true 1)
  have hτ := isStoppingTime_ladderTime true 1
  have hind := (hτ.indep_stoppedValue_shift_iterate hfin).symm.indepSet_of_measurableSet
    (measurable_measurableSpace_ladderDepth true 1 (measurableSet_singleton 0))
    (t := tail ⁻¹' (ladderDepth false 1 ⁻¹' A))
    ⟨_, measurable_ladderDepth false 1 hA, rfl⟩
  have hlaw := hτ.hasLaw_stoppedValue_shift_iterate hfin
  have htail : infinitePi (fun _ : ℕ ↦ μ) (tail ⁻¹' (ladderDepth false 1 ⁻¹' A)) =
      μ.ladderDepthLaw false A := by
    rw [ladderDepthLaw_apply false hA]
    exact hlaw.measure_eq (p := fun w ↦ ladderDepth false 1 w ∈ A)
      (measurable_ladderDepth false 1 hA)
  rw [ladderDepthLaw_apply true (measurableSet_singleton _), ← htail,
    ← hind.measure_inter_eq_mul]
  apply measure_congr
  filter_upwards [hfin] with w hw
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast hw
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, tail, stoppedValue_of_eq_natCast hn]
  exact and_congr_right fun hz ↦ by rw [ladderDepth_false_one_of_eq_zero hn hz]

/-- When the first weak epoch is almost surely finite, the positive part of the first weak
depth law is the strict depth law weighted by the probability of a nonzero first weak depth. -/
theorem restrict_ladderDepthLaw_true_compl_zero
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    (μ.ladderDepthLaw true).restrict {0}ᶜ =
      μ.ladderDepthLaw true {0}ᶜ • μ.ladderDepthLaw false := by
  ext A hA
  rw [restrict_apply hA, smul_apply, smul_eq_mul]
  apply (ENNReal.add_right_inj
    (ENNReal.mul_ne_top (measure_ne_top (μ.ladderDepthLaw true) {0})
      (measure_ne_top (μ.ladderDepthLaw false) A))).mp
  rw [← add_mul, prob_add_prob_compl (measurableSet_singleton _), one_mul,
    ← measure_tie_inter_ladderDepth_false hfin hA, inter_comm,
    ladderDepthLaw_apply false hA, ladderDepthLaw_apply true
      (hA.inter (measurableSet_singleton 0).compl)]
  refine Eq.trans (congrArg (_ + ·) ?_) (measure_inter_add_sdiff _
    (measurable_ladderDepth true 1 (measurableSet_singleton 0)))
  congr 1
  ext w
  simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_sdiff]
  exact and_congr_left fun hz ↦ by rw [ladderDepth_false_one_of_ne_zero hz]

/-- When the first weak epoch is almost surely finite, the weak depth law is a mixture
of the point mass at zero and the strict depth law. -/
theorem ladderDepthLaw_true_eq_add
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    μ.ladderDepthLaw true = μ.ladderDepthLaw true {0} • dirac 0 +
      μ.ladderDepthLaw true {0}ᶜ • μ.ladderDepthLaw false := by
  rw [← restrict_singleton, ← restrict_ladderDepthLaw_true_compl_zero hfin,
    restrict_add_restrict_compl (measurableSet_singleton _)]

/-- When the first weak epoch is almost surely finite and the first weak depth is nonzero
with positive probability, conditioning it to be nonzero gives the strict depth law. -/
theorem cond_ladderDepthLaw_true_compl_zero
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    (h : μ.ladderDepthLaw true {0} < 1) :
    (μ.ladderDepthLaw true)[|{0}ᶜ] = μ.ladderDepthLaw false := by
  have hq : μ.ladderDepthLaw true {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact (tsub_pos_of_lt h).ne'
  rw [ProbabilityTheory.cond, restrict_ladderDepthLaw_true_compl_zero hfin, smul_smul,
    ENNReal.inv_mul_cancel hq (measure_ne_top _ _), one_smul]

end MeasureTheory.Measure
