/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Ladder.Basic
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Restart
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Laws of descending ladder depths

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

/-- Split the event of a finite ladder epoch with depth in `A` over its possible times. -/
theorem measure_ladderTime_ne_top_inter_preimage_ladderDepth_eq_tsum
    {P : Measure (ℕ → ℝ)} {weak : Bool} {k : ℕ} (A : Set ℝ≥0) :
    P ({w | ladderTime weak k w ≠ ⊤} ∩ ladderDepth weak k ⁻¹' A) =
      ∑' n : ℕ, P ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' A) := by
  have hm : Measurable fun w ↦ (ladderTime weak k w).untop₀ := by fun_prop
  rw [← tsum_measure_inter_preimage_singleton hm]
  refine tsum_congr fun n ↦ congrArg P ?_
  ext w
  by_cases hw : ladderTime weak k w = ⊤
  · simp [hw]
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast hw
  simp [hm, and_comm]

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
    ← measure_inter_eq_of_ae (t := {w | ladderTime true 1 w ≠ ⊤}) hfin,
    measure_ladderTime_ne_top_inter_preimage_ladderDepth_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  congr 1
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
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
      (infinitePi fun _ : ℕ ↦ μ.neg) := by
    simp_rw [neg_def]
    exact ⟨by fun_prop, TauCeti.MeasureTheory.Measure.infinitePi_map_pi'
      (fun _ : ℕ ↦ μ) fun _ ↦ measurable_neg⟩
  have hm : MeasurableSet {w | ladderTime true 1 w = n ∧ position 0 n w = 0} :=
    ((measurable_ladderTime true 1) (measurableSet_singleton (n : WithTop ℕ))).inter
      (measurable_position_right 0 n (measurableSet_singleton 0))
  have hp := hr.comp (TauCeti.measurePreserving_reversePrefix μ n)
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  congr 1
  exact Set.ext (ladderTime_true_one_eq_and_position_eq_zero_iff n)

/-- At a tie the remaining strict depth has its original law, independently of the tie. -/
private theorem measure_tie_inter_ladderDepth_false
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    infinitePi (fun _ : ℕ ↦ μ) (ladderDepth true 1 ⁻¹' {0} ∩ ladderDepth false 1 ⁻¹' A) =
      μ.ladderDepthLaw true {0} * μ.ladderDepthLaw false A := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [ladderDepthLaw_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  have hτ := isStoppingTime_ladderTime true 1
  have hlaw := (hτ.indep_stoppedValue_shift_iterate hfin).hasLaw_restrict
    (hτ.hasLaw_stoppedValue_shift_iterate hfin)
    (measurable_measurableSpace_ladderDepth true 1 (measurableSet_singleton 0))
  have htail := hlaw.measure_eq (p := fun w ↦ ladderDepth false 1 w ∈ A)
    (measurable_ladderDepth false 1 hA)
  rw [restrict_apply' (measurable_ladderDepth true 1 (measurableSet_singleton 0)),
    inter_comm, smul_apply, smul_eq_mul] at htail
  rw [ladderDepthLaw_apply true (measurableSet_singleton _), ladderDepthLaw_apply false hA]
  refine Eq.trans ?_ htail
  apply measure_congr
  filter_upwards [hfin] with w hw
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast hw
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
    stoppedValue_of_eq_natCast hn]
  exact and_congr_right fun hz ↦ by rw [ladderDepth_false_one_of_eq_zero hn hz]

/-- When the first weak epoch is almost surely finite, the positive part of the first weak
depth law is the strict depth law weighted by the probability of a nonzero first weak depth. -/
theorem restrict_ladderDepthLaw_true_compl_zero
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    (μ.ladderDepthLaw true).restrict {0}ᶜ =
      μ.ladderDepthLaw true {0}ᶜ • μ.ladderDepthLaw false := by
  ext A hA
  have htie := measure_tie_inter_ladderDepth_false hfin hA
  rw [ladderDepthLaw_apply true (measurableSet_singleton _), ladderDepthLaw_apply false hA]
    at htie
  have hind := (indepSet_iff_measure_inter_eq_mul
    (measurable_ladderDepth true 1 (measurableSet_singleton 0))
    (measurable_ladderDepth false 1 hA) (infinitePi fun _ : ℕ ↦ μ)).2 htie
  have hcompl := (IndepSet_iff _ _ _).1 hind _ _
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  rw [restrict_apply hA, inter_comm A, smul_apply, smul_eq_mul]
  rw [ladderDepthLaw_apply true ((measurableSet_singleton 0).compl.inter hA),
    ladderDepthLaw_apply true (measurableSet_singleton 0).compl, ladderDepthLaw_apply false hA,
    preimage_compl, ← hcompl]
  congr 1
  ext w
  simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
  exact and_congr_right fun hz ↦ by rw [ladderDepth_false_one_of_ne_zero hz]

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
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [ladderDepthLaw_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  have hq : μ.ladderDepthLaw true {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact (tsub_pos_of_lt h).ne'
  rw [ProbabilityTheory.cond, restrict_ladderDepthLaw_true_compl_zero hfin, smul_smul,
    ENNReal.inv_mul_cancel hq (measure_ne_top _ _), one_smul]

end MeasureTheory.Measure
