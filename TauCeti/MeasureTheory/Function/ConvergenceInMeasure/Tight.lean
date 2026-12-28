/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Boundedness in probability and tightness of the laws

Let `X i : Ω i → E` be almost everywhere measurable maps into a seminormed group, on measure
spaces `(Ω i, μ i)` that may vary with the index. If the laws `(μ i).map (X i)` form a tight set,
then the family is bounded in probability, uniformly over all indices
(`TauCeti.IsBoundedInProbabilityAlong` with the filter `⊤`). When `E` is proper and the measures
are finite the converse holds, so that the two notions agree; for sequences, boundedness in
probability along `atTop` is already enough (van der Vaart, §2.1, p. 8, for `ℝ^k`).

Properness cannot be dropped: in the space `ℓ^p` over an infinite index set the unit coordinate
vectors, as deterministic maps, are bounded in probability, and their laws are not tight.

## Main results

* `MeasureTheory.IsTightMeasureSet.isBoundedInProbabilityAlong`: a family with tight laws is
  bounded in probability along every filter.
* `TauCeti.IsBoundedInProbabilityAlong.isTightMeasureSet_range_map`: in a proper space, the laws
  of a family bounded in probability uniformly over all indices are tight.
* `TauCeti.isBoundedInProbabilityAlong_top_iff_isTightMeasureSet`,
  `TauCeti.isBoundedInProbabilityAlong_atTop_iff_isTightMeasureSet`: the two equivalences, for
  arbitrary families and for sequences.
* `TauCeti.isBoundedInProbabilityAlong_lp_single`,
  `TauCeti.not_isTightMeasureSet_range_map_lp_single`: the unit coordinate vectors of `ℓ^p`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §2.1, p. 8.
* B. Braams, `lean-CKSD`, <https://github.com/bjbraams/lean-CKSD>, file
  `CKSD/Inference/Basic.lean`, which has the equivalence for real sequences on one measure space.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {X : ∀ i, Ω i → E}

/-- **Tightness of the laws implies boundedness in probability.** If the laws of the maps `X i`
form a tight set of measures, and `X i` is almost everywhere measurable eventually along the
filter `l`, then `X` is bounded in probability along `l`. The space need not be proper and the
measures need not be finite. -/
theorem MeasureTheory.IsTightMeasureSet.isBoundedInProbabilityAlong
    (ht : IsTightMeasureSet (range fun i ↦ (μ i).map (X i))) {l : Filter ι}
    (hX : ∀ᶠ i in l, AEMeasurable (X i) (μ i)) : TauCeti.IsBoundedInProbabilityAlong μ X l := by
  refine TauCeti.isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht _
    (ENNReal.ofReal_pos.2 hε)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R, hR, hX.mono fun i hXi ↦ ENNReal.toReal_le_of_le_ofReal hε.le ?_⟩
  calc μ i {ω | R < ‖X i ω‖} ≤ μ i (X i ⁻¹' Kᶜ) :=
        measure_mono fun ω hω hmem ↦ (hKR _ hmem).not_gt hω
    _ ≤ (μ i).map (X i) Kᶜ := Measure.le_map_apply hXi _
    _ ≤ ENNReal.ofReal ε := hKε _ (mem_range_self i)

namespace TauCeti

/-- **Boundedness in probability implies tightness of the laws.** In a proper space, if a family
on finite measure spaces is bounded in probability uniformly over all indices, then its laws form
a tight set of measures. -/
theorem IsBoundedInProbabilityAlong.isTightMeasureSet_range_map [ProperSpace E]
    [OpensMeasurableSpace E] [∀ i, IsFiniteMeasure (μ i)]
    (h : IsBoundedInProbabilityAlong μ X ⊤) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  obtain ⟨C, -, hC⟩ := isBoundedInProbabilityAlong_iff.1 h _ (ENNReal.toReal_pos hε.ne' hεtop)
  -- Enlarge the ball to contain the atom of the Dirac mass that `Measure.map` assigns to a map
  -- that is not almost everywhere measurable.
  refine ⟨Metric.closedBall 0 (max C ‖(Classical.ofNonempty : E)‖), isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hK := (Metric.isClosed_closedBall (x := (0 : E))
    (ε := max C ‖(Classical.ofNonempty : E)‖)).measurableSet.compl
  by_cases hX : AEMeasurable (X i) (μ i)
  · rw [Measure.map_apply_of_aemeasurable hX hK]
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hεtop).1 (eventually_top.1 hC i))
    simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hω
    exact (le_max_left _ _).trans_lt hω
  · rcases eq_or_ne (μ i) 0 with h0 | h0
    · simp [h0]
    · simp [Measure.map_of_not_aemeasurable_of_ne_zero hX h0, Measure.dirac_apply' _ hK]

/-- **Boundedness in probability is tightness of the laws**, for a family of almost everywhere
measurable maps from finite measure spaces to a proper space. Both conditions are uniform over
all indices. -/
theorem isBoundedInProbabilityAlong_top_iff_isTightMeasureSet [ProperSpace E]
    [OpensMeasurableSpace E] [∀ i, IsFiniteMeasure (μ i)] (hX : ∀ i, AEMeasurable (X i) (μ i)) :
    IsBoundedInProbabilityAlong μ X ⊤ ↔ IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) :=
  ⟨fun h ↦ h.isTightMeasureSet_range_map, fun h ↦ h.isBoundedInProbabilityAlong (.of_forall hX)⟩

/-- **Boundedness in probability of a sequence is tightness of its laws**, for almost everywhere
measurable maps from finite measure spaces to a proper space. The bound in probability is only
asked for eventually, while tightness concerns all the laws. -/
theorem isBoundedInProbabilityAlong_atTop_iff_isTightMeasureSet {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E} [ProperSpace E]
    [OpensMeasurableSpace E] [∀ n, IsFiniteMeasure (μ n)] (hX : ∀ n, AEMeasurable (X n) (μ n)) :
    IsBoundedInProbabilityAlong μ X atTop ↔ IsTightMeasureSet (range fun n ↦ (μ n).map (X n)) :=
  (isBoundedInProbabilityAlong_top_iff_atTop fun n ↦ (hX n).aestronglyMeasurable).symm.trans
    (isBoundedInProbabilityAlong_top_iff_isTightMeasureSet hX)

section lp

variable [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The unit coordinate vectors of `ℓ^p`, as deterministic maps, are bounded in probability along
every filter. -/
theorem isBoundedInProbabilityAlong_lp_single (μ : ∀ i, Measure (Ω i)) (l : Filter ι) :
    IsBoundedInProbabilityAlong μ (fun i _ ↦ lp.single (E := fun _ : ι ↦ ℝ) p i 1) l :=
  isBoundedInProbabilityAlong_of_norm_le (C := 1) <| .of_forall fun i ↦ .of_forall fun _ ↦ by
    simp [lp.norm_single (zero_lt_one.trans_le Fact.out)]

/-- The laws of the unit coordinate vectors of `ℓ^p` over an infinite index set, as deterministic
maps on probability spaces, are not tight, although these maps are bounded in probability
(`TauCeti.isBoundedInProbabilityAlong_lp_single`). -/
theorem not_isTightMeasureSet_range_map_lp_single [Infinite ι]
    [MeasurableSpace (lp (fun _ : ι ↦ ℝ) p)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ¬IsTightMeasureSet
      (range fun i ↦ (μ i).map fun _ ↦ lp.single (E := fun _ : ι ↦ ℝ) p i 1) := by
  simp only [Measure.map_const, measure_univ, one_smul]
  refine not_isTightMeasureSet_range_dirac_of_pairwise_le_dist one_pos fun i j hij ↦ ?_
  -- Compare the coordinates of index `i`.
  have h := lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne'
    (lp.single p i 1 - lp.single p j 1 : lp (fun _ : ι ↦ ℝ) p) i
  simpa [dist_eq_norm, FunLike.coe_sub, Pi.single_apply, hij] using h

end lp

end TauCeti
