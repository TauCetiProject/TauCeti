/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Expansive.EntropyExpansive
public import TauCeti.Dynamics.Expansive.Flow.BowenBall
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.EntropyExpansive
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Basic

/-!
# Entropy of the time maps of an expansive flow

On a compact space the dynamical distance `Flow.dynamicalDistance g |t|` of a flow `g` is a
pseudometric with the same uniformity as the original one
(`Flow.dynamicalPseudoMetricSpace`). For this distance, the points whose orbit under the time-`t`
map, `t ≠ 0`, stays within `ε` of that of `x` at all integer times form the two-sided Bowen ball
of the flow (`Flow.localStableSet_inter_localUnstableSet_dynamicalPseudoMetricSpace`).

Two-sided Bowen balls of small radius of a Bowen–Walters expansive flow are short orbit segments and
carry no entropy. More generally, whenever every two-sided Bowen ball of radius `ε` lies in an orbit
segment over a compact set of times `K`, the time-`t` maps have finite topological entropy
(`Flow.coverEntropy_lt_top_of_twoSidedBowenBall_subset`), flow-small countable labels of finite
entropy compute `h_μ(g t)`
(`Flow.measureEntropy_eq_partitionEntropyRate_of_twoSidedBowenBall_subset`) and bound
`|t| * h_ν(g 1)` from above
(`Flow.ofReal_abs_mul_measureEntropy_le_countablePartitionEntropy_of_twoSidedBowenBall_subset`),
and the entropy map is upper semicontinuous on the invariant probabilities of each time map
(`Flow.upperSemicontinuousOn_measureEntropy_of_twoSidedBowenBall_subset`). All time-`t` maps of an
expansive flow are therefore entropy-expansive at a common scale for these distances
(`TauCeti.IsExpansiveFlow.exists_isEntropyExpansive`). Bowen's theorems on
entropy-expansive maps then give:

* `TauCeti.IsExpansiveFlow.coverEntropy_lt_top`: the time maps have finite topological entropy.
* `TauCeti.IsExpansiveFlow.exists_measureEntropy_eq_partitionEntropyRate`: countable partitions
  of finite entropy, in particular finite partitions, which are small for the dynamical distance
  compute the entropy of every invariant probability of a time map. For the time-one map the
  distance is `Flow.dynamicalDistance g 1`.
* `TauCeti.IsExpansiveFlow.upperSemicontinuousOn_measureEntropy`: the entropy map of a time map is
  upper semicontinuous on its invariant probabilities, and so, by
  `TauCeti.IsExpansiveFlow.upperSemicontinuousOn_measureEntropy_flowInvariantProbabilities`, on
  those of the flow.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331, Example 1.6.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Theorem 3.2 and Propositions 3.3 and 3.4.
-/

public section

open Dynamics Flow MeasureTheory Set TauCeti
open scoped ENNReal

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] (g : Flow ℝ X) {t ε : ℝ}

section Compact

variable [CompactSpace X]

/-- For the dynamical distance over the horizon `|t|`, `t ≠ 0`, the points whose orbit under the
time-`t` map stays within `ε` of that of `x` at all integer times form the two-sided Bowen ball of
the flow. -/
theorem localStableSet_inter_localUnstableSet_dynamicalPseudoMetricSpace (ht : t ≠ 0) (x : X)
    (ε : ℝ) :
    (letI := g.dynamicalPseudoMetricSpace t
     localStableSet (g.toHomeomorph t) x ε ∩ (g.toHomeomorph t).localUnstableSet x ε) =
      g.twoSidedBowenBall x ε := by
  ext y
  rw [@Homeomorph.mem_localStableSet_inter_localUnstableSet_iff X
    (g.dynamicalPseudoMetricSpace t), g.mem_twoSidedBowenBall_iff_forall_int (abs_pos.2 ht)]
  simp only [g.dist_dynamicalPseudoMetricSpace, toHomeomorph_zpow, toHomeomorph_apply, zsmul_eq_mul]
  rcases abs_choice t with h | h
  · simp only [h]
  · refine ⟨fun hy k ↦ ?_, fun hy k ↦ ?_⟩
    · simpa [h] using hy (-k)
    · simpa [h] using hy (-k)

/-- Let `g` be a flow on a compact space, `K` a compact set of times and `ε ≥ 0` a radius such that,
for every `x`, the two-sided Bowen ball of radius `ε` about `x` lies in the orbit segment of `x`
over `K`. Then every time-`t` map is entropy-expansive at scale `ε` for the dynamical distance over
the horizon `|t|`. -/
theorem isEntropyExpansive_dynamicalPseudoMetricSpace {K : Set ℝ} (hK : IsCompact K) (hε : 0 ≤ ε)
    (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (g · x) '' K) (t : ℝ) :
    @IsEntropyExpansive X (g.dynamicalPseudoMetricSpace t) (g t) ε := by
  rcases eq_or_ne t 0 with rfl | ht
  · let := g.dynamicalPseudoMetricSpace 0
    have hid : LipschitzWith 1 (g 0) := by
      rw [show (g 0 : X → X) = id from funext g.map_zero_apply]
      exact LipschitzWith.id
    exact hid.isEntropyExpansive hε
  rw [← g.coe_toHomeomorph t]
  refine (@Homeomorph.isEntropyExpansive_iff X (g.dynamicalPseudoMetricSpace t) ε _
    (g.toHomeomorph t)).2 fun x ↦ ?_
  rw [g.localStableSet_inter_localUnstableSet_dynamicalPseudoMetricSpace ht]
  exact g.coverEntropy_twoSidedBowenBall_eq_zero hK hε (hsub x) t

/-- Under a compact orbit-segment bound on two-sided Bowen balls of positive radius, every time
map has finite topological entropy. -/
theorem coverEntropy_lt_top_of_twoSidedBowenBall_subset {K : Set ℝ} (hK : IsCompact K)
    (hε : 0 < ε) (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (g · x) '' K) (t : ℝ) :
    coverEntropy (g t) univ < ⊤ := by
  have hexp := g.isEntropyExpansive_dynamicalPseudoMetricSpace hK hε.le hsub t
  let := g.dynamicalPseudoMetricSpace t
  exact hexp.coverEntropy_lt_top (g.continuous_toFun t) hε

/-- **Small labels compute the entropy of time maps under an orbit-segment bound.** Under a
compact orbit-segment bound on two-sided Bowen balls of radius `ε`, every countable measurable
label of finite entropy whose fibers have dynamical diameter at most `ε` over `[0, |t|]` computes
the measure entropy of the time-`t` map. -/
theorem measureEntropy_eq_partitionEntropyRate_of_twoSidedBowenBall_subset
    [MeasurableSpace X] [BorelSpace X] {K : Set ℝ} (hK : IsCompact K)
    (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (g · x) '' K) (t : ℝ) {μ : Measure X}
    [IsZeroOrProbabilityMeasure μ] (hμ : MeasurePreserving (g t) μ μ)
    {κ : Type*} [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {a : X → κ} (ha : Measurable a) (hfin : countablePartitionEntropy μ a ≠ ∞)
    (hsmall : ∀ x y, a x = a y → g.dynamicalDistance |t| x y ≤ ε) :
    measureEntropy μ (g t) = partitionEntropyRate μ (g t) a := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [measureEntropy_zero_measure,
      nonpos_iff_eq_zero.1 ((partitionEntropyRate_le _ _ _).trans_eq
        (countablePartitionEntropy_zero_measure a))]
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hε : 0 ≤ ε := (g.dynamicalDistance_nonneg |t| x₀ x₀).trans (hsmall x₀ x₀ rfl)
  have hexp := g.isEntropyExpansive_dynamicalPseudoMetricSpace hK hε hsub t
  have hdist := g.dist_dynamicalPseudoMetricSpace t
  let := g.dynamicalPseudoMetricSpace t
  exact hexp.measureEntropy_eq_partitionEntropyRate hμ (g.continuous_toFun t) ha hfin
    fun x y hxy ↦ (hdist x y).trans_le (hsmall x y hxy)

/-- **Entropy bound from a flow-small countable label.** Under a compact orbit-segment bound on
two-sided Bowen balls of radius `ε`, for any flow-invariant probability `ν`, any `t : ℝ`,
and any measurable countable label `a` whose fibers have dynamical diameter at most `ε` over
`[0, |t|]`, we have `|t| * h_ν(g 1) ≤ H_ν(a)`. -/
theorem ofReal_abs_mul_measureEntropy_le_countablePartitionEntropy_of_twoSidedBowenBall_subset
    [MeasurableSpace X] [BorelSpace X] {K : Set ℝ} (hK : IsCompact K)
    (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (g · x) '' K)
    {ν : ProbabilityMeasure X} (hν : ν ∈ flowInvariantProbabilities g) (t : ℝ)
    {κ : Type*} [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {a : X → κ} (ha : Measurable a)
    (hsmall : ∀ x y, a x = a y → g.dynamicalDistance |t| x y ≤ ε) :
    ENNReal.ofReal |t| * measureEntropy (ν : Measure X) (g 1) ≤
      countablePartitionEntropy (ν : Measure X) a := by
  rcases eq_or_ne (countablePartitionEntropy (ν : Measure X) a) ∞ with hH | hH
  · simp [hH]
  rw [← g.measureEntropy_flow hν t,
    g.measureEntropy_eq_partitionEntropyRate_of_twoSidedBowenBall_subset hK hsub t
      (mem_flowInvariantProbabilities.1 hν t) ha hH hsmall]
  exact partitionEntropyRate_le _ _ _

/-- Under a compact orbit-segment bound on two-sided Bowen balls of positive radius, the entropy
map `η ↦ h_η(g t)` is upper semicontinuous on the invariant probabilities of the time-`t` map,
with the weak topology. -/
theorem upperSemicontinuousOn_measureEntropy_of_twoSidedBowenBall_subset
    [MeasurableSpace X] [BorelSpace X] {K : Set ℝ} (hK : IsCompact K) (hε : 0 < ε)
    (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (g · x) '' K) (t : ℝ) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (g t) : EReal)) (invariantProbabilities (g t)) := by
  have hexp := g.isEntropyExpansive_dynamicalPseudoMetricSpace hK hε.le hsub t
  let := g.dynamicalPseudoMetricSpace t
  exact hexp.upperSemicontinuousOn_measureEntropy hε (g.continuous_toFun t)

end Compact

end Flow

namespace TauCeti.IsExpansiveFlow

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {g : Flow ℝ X}

/-- **Time maps of expansive flows are entropy-expansive** (Bowen). For a Bowen–Walters expansive
flow on a compact space there is `ε > 0` such that every time-`t` map is entropy-expansive at scale
`ε` for the dynamical distance over the horizon `|t|`. -/
theorem exists_isEntropyExpansive (h : IsExpansiveFlow g) :
    ∃ ε > 0, ∀ t, @IsEntropyExpansive X (g.dynamicalPseudoMetricSpace t) (g t) ε := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  exact ⟨ε, hε, g.isEntropyExpansive_dynamicalPseudoMetricSpace isCompact_Icc hε.le hsub⟩

/-- **Expansive flows have finite entropy** (Bowen–Walters): the time maps of an expansive flow on a
compact space have finite topological entropy. -/
theorem coverEntropy_lt_top (h : IsExpansiveFlow g) (t : ℝ) : coverEntropy (g t) univ < ⊤ := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  exact g.coverEntropy_lt_top_of_twoSidedBowenBall_subset isCompact_Icc hε hsub t

variable [MeasurableSpace X] [BorelSpace X]

/-- **Small partitions compute the entropy of the time maps of an expansive flow.** For an expansive
flow on a compact space there is `ε > 0` such that, for every `t` and every invariant probability of
the time-`t` map, every countable measurable label of finite entropy whose atoms have diameter at
most `ε` for the dynamical distance over the horizon `|t|` computes the entropy. A finite label has
finite entropy, by `TauCeti.countablePartitionEntropy_ne_top`. -/
theorem exists_measureEntropy_eq_partitionEntropyRate (h : IsExpansiveFlow g) :
    ∃ ε > 0, ∀ (t : ℝ) (μ : Measure X) [IsZeroOrProbabilityMeasure μ], MeasurePreserving (g t) μ μ →
      ∀ {κ : Type*} [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (a : X → κ),
        Measurable a → countablePartitionEntropy μ a ≠ ∞ →
        (∀ x y, a x = a y → g.dynamicalDistance |t| x y ≤ ε) →
          measureEntropy μ (g t) = partitionEntropyRate μ (g t) a := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  exact ⟨ε, hε, fun t _ _ hμ _ _ _ _ _ ha hfin hsmall ↦
    g.measureEntropy_eq_partitionEntropyRate_of_twoSidedBowenBall_subset
      isCompact_Icc hsub t hμ ha hfin hsmall⟩

/-- **The entropy map of a time map of an expansive flow is upper semicontinuous.** For an expansive
flow on a compact space, `ν ↦ h_ν(g t)` is upper semicontinuous on the invariant
probabilities of the time-`t` map, with the weak topology. -/
theorem upperSemicontinuousOn_measureEntropy (h : IsExpansiveFlow g) (t : ℝ) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (g t) : EReal)) (invariantProbabilities (g t)) := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  exact g.upperSemicontinuousOn_measureEntropy_of_twoSidedBowenBall_subset
    isCompact_Icc hε hsub t

/-- For an expansive flow on a compact space, the entropy of the time-`t` map is upper
semicontinuous on the invariant probabilities of the flow, with the weak topology. -/
theorem upperSemicontinuousOn_measureEntropy_flowInvariantProbabilities (h : IsExpansiveFlow g)
    (t : ℝ) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (g t) : EReal)) (flowInvariantProbabilities g) :=
  (h.upperSemicontinuousOn_measureEntropy t).mono
    (flowInvariantProbabilities_subset_invariantProbabilities g t)

end TauCeti.IsExpansiveFlow
