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
import TauCeti.Dynamics.Ergodic.MeasureEntropy.UpperSemicontinuous

/-!
# Entropy of the time maps of an expansive flow

On a compact space the dynamical distance `Flow.dynamicalDistance g |t|` of a flow `g` is a
pseudometric with the same uniformity as the original one
(`Flow.dynamicalPseudoMetricSpace`). For this distance, the points whose orbit under the time-`t`
map, `t ≠ 0`, stays within `ε` of that of `x` at all integer times form the two-sided Bowen ball
of the flow (`Flow.localStableSet_inter_localUnstableSet_dynamicalPseudoMetricSpace`).

Two-sided Bowen balls of small radius of a Bowen–Walters expansive flow are short orbit segments and
carry no entropy. So all time-`t` maps, `t ≠ 0`, are entropy-expansive at a common scale for these
distances (`TauCeti.IsExpansiveFlow.exists_isEntropyExpansive`). Bowen's theorems on
entropy-expansive maps then give:

* `TauCeti.IsExpansiveFlow.coverEntropy_lt_top`: the time maps have finite topological entropy.
* `TauCeti.IsExpansiveFlow.exists_measureEntropy_eq_partitionEntropyRate`: finite partitions which
  are small for the dynamical distance compute the entropy of every invariant probability of a time
  map. For the time-one map the distance is `Flow.dynamicalDistance g 1`.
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

open Dynamics Filter Flow MeasureTheory Set TauCeti
open scoped Topology Uniformity

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] (g : Flow ℝ X) {t ε : ℝ} {x : X}

/-- The integer powers of the time-`t` homeomorphism are the maps at the integer multiples of
`t`. -/
theorem toHomeomorph_zpow_apply (t : ℝ) (k : ℤ) (x : X) :
    (g.toHomeomorph t ^ k) x = g (k * t) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Homeomorph.mul_apply, ih, toHomeomorph_apply, ← g.map_add]
                 congr 1
                 push_cast
                 ring
  | pred k ih => rw [zpow_sub_one, Homeomorph.mul_apply, ih, Homeomorph.inv_apply,
                   toHomeomorph_symm_apply, ← g.map_add]
                 congr 1
                 push_cast
                 ring

section Compact

variable [CompactSpace X]

/-- On a compact space, close points are close for the dynamical distance over a given horizon. -/
theorem exists_forall_dynamicalDistance_lt (t : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist x y < δ → g.dynamicalDistance t x y < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (g.continuous_dynamicalDistance t)) ε hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have := h (a := (x, y)) (b := (y, y)) (by simpa [Prod.dist_eq, hδ] using hxy)
  rwa [g.dynamicalDistance_self, Real.dist_0_eq_abs,
    abs_of_nonneg (g.dynamicalDistance_nonneg t x y)] at this

/-- On a compact space, the dynamical distance over a horizon `t ≥ 0` generates the uniformity. -/
theorem uniformity_eq_iInf_dynamicalDistance (ht : 0 ≤ t) :
    𝓤 X = ⨅ ε > 0, 𝓟 {p : X × X | g.dynamicalDistance t p.1 p.2 < ε} := by
  refine le_antisymm (le_iInf₂ fun ε hε ↦ le_principal_iff.2 ?_) ?_
  · obtain ⟨δ, hδ, h⟩ := g.exists_forall_dynamicalDistance_lt t hε
    exact Metric.mem_uniformity_dist.2 ⟨δ, hδ, fun x y hxy ↦ h x y hxy⟩
  · rw [PseudoMetricSpace.uniformity_dist]
    exact iInf₂_mono fun ε _ ↦ principal_mono.2 fun p hp ↦
      (g.dist_le_dynamicalDistance ht p.1 p.2).trans_lt hp

/-- The distance `Flow.dynamicalDistance g |t|` of a flow on a compact space, as a pseudometric. Its
uniformity, and so its topology, is definitionally the original one. -/
noncomputable abbrev dynamicalPseudoMetricSpace (t : ℝ) : PseudoMetricSpace X where
  dist := g.dynamicalDistance |t|
  dist_self := g.dynamicalDistance_self |t|
  dist_comm := g.dynamicalDistance_comm |t|
  dist_triangle := g.dynamicalDistance_triangle |t|
  toUniformSpace := inferInstance
  uniformity_dist := g.uniformity_eq_iInf_dynamicalDistance (abs_nonneg t)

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
  -- the distance of `g.dynamicalPseudoMetricSpace t` is `g.dynamicalDistance |t|` by definition
  change (∀ k : ℤ, g.dynamicalDistance |t| _ _ ≤ ε) ↔ _
  simp only [toHomeomorph_zpow_apply]
  rcases abs_choice t with h | h
  · simp only [h]
  · refine ⟨fun hy k ↦ ?_, fun hy k ↦ ?_⟩
    · simpa [h] using hy (-k)
    · simpa [h] using hy (-k)

/-- Let `ε ≥ 0` be a radius for which the two-sided Bowen balls of a flow on a compact space lie in
orbit segments. Then every time-`t` map, `t ≠ 0`, is entropy-expansive at scale `ε` for the
dynamical distance over the horizon `|t|`. -/
theorem isEntropyExpansive_dynamicalPseudoMetricSpace {K : Set ℝ} (hK : IsCompact K) (hε : 0 ≤ ε)
    (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (g · x) '' K) (ht : t ≠ 0) :
    @IsEntropyExpansive X (g.dynamicalPseudoMetricSpace t) (g t) ε := by
  refine (@Homeomorph.isEntropyExpansive_iff X (g.dynamicalPseudoMetricSpace t) ε _
    (g.toHomeomorph t)).2 fun x ↦ ?_
  rw [g.localStableSet_inter_localUnstableSet_dynamicalPseudoMetricSpace ht]
  exact g.coverEntropy_twoSidedBowenBall_eq_zero hK hε (hsub x) t

end Compact

end Flow

namespace TauCeti.IsExpansiveFlow

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {g : Flow ℝ X}

/-- **Time maps of expansive flows are entropy-expansive** (Bowen). For a Bowen–Walters expansive
flow on a compact space there is `ε > 0` such that every time-`t` map, `t ≠ 0`, is entropy-expansive
at scale `ε` for the dynamical distance over the horizon `|t|`. -/
theorem exists_isEntropyExpansive (h : IsExpansiveFlow g) :
    ∃ ε > 0, ∀ t ≠ 0, @IsEntropyExpansive X (g.dynamicalPseudoMetricSpace t) (g t) ε := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  exact ⟨ε, hε, fun t ht ↦
    g.isEntropyExpansive_dynamicalPseudoMetricSpace isCompact_Icc hε.le hsub ht⟩

/-- **Expansive flows have finite entropy** (Bowen–Walters): the time maps of an expansive flow on a
compact space have finite topological entropy. -/
theorem coverEntropy_lt_top (h : IsExpansiveFlow g) (t : ℝ) : coverEntropy (g t) univ < ⊤ := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hid : LipschitzWith 1 (g 0) := by
      rw [show (g 0 : X → X) = id from funext g.map_zero_apply]
      exact LipschitzWith.id
    exact (hid.isEntropyExpansive one_pos.le).coverEntropy_lt_top hid.continuous one_pos
  · obtain ⟨ε, hε, hexp⟩ := h.exists_isEntropyExpansive
    let := g.dynamicalPseudoMetricSpace t
    exact (hexp t ht).coverEntropy_lt_top (g.continuous_toFun t) hε

/-- **Small partitions compute the entropy of the time maps of an expansive flow.** For an expansive
flow on a compact space there is `ε > 0` such that, for every `t ≠ 0`, every finite measurable label
whose atoms have diameter at most `ε` for the dynamical distance over the horizon `|t|` computes the
entropy of every invariant probability of the time-`t` map. -/
theorem exists_measureEntropy_eq_partitionEntropyRate [MeasurableSpace X] [BorelSpace X]
    (h : IsExpansiveFlow g) :
    ∃ ε > 0, ∀ t ≠ 0, ∀ (μ : Measure X) [IsZeroOrProbabilityMeasure μ],
      MeasurePreserving (g t) μ μ →
      ∀ {κ : Type*} [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (a : X → κ),
        Measurable a → (∀ x y, a x = a y → g.dynamicalDistance |t| x y ≤ ε) →
          measureEntropy μ (g t) = partitionEntropyRate μ (g t) a := by
  obtain ⟨ε, hε, hexp⟩ := h.exists_isEntropyExpansive
  refine ⟨ε, hε, fun t ht μ _ hμ κ _ _ _ a ha hsmall ↦ ?_⟩
  let := g.dynamicalPseudoMetricSpace t
  exact (hexp t ht).measureEntropy_eq_partitionEntropyRate_of_finite hμ (g.continuous_toFun t) ha
    hsmall

end PseudoMetricSpace

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Flow ℝ X}

/-- **The entropy map of a time map of an expansive flow is upper semicontinuous.** For an expansive
flow on a compact metric space, `ν ↦ h_ν(g t)` is upper semicontinuous on the invariant
probabilities of the time-`t` map, with the weak topology. -/
theorem upperSemicontinuousOn_measureEntropy (h : IsExpansiveFlow g) (t : ℝ) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (g t) : EReal)) (invariantProbabilities (g t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hid : LipschitzWith 1 (g 0) := by
      rw [show (g 0 : X → X) = id from funext g.map_zero_apply]
      exact LipschitzWith.id
    exact (hid.isEntropyExpansive one_pos.le).upperSemicontinuousOn_measureEntropy one_pos
      hid.continuous
  · obtain ⟨ε, hε, hrate⟩ := h.exists_measureEntropy_eq_partitionEntropyRate
    obtain ⟨δ, hδ, hdist⟩ := g.exists_forall_dynamicalDistance_lt |t| hε
    exact upperSemicontinuousOn_measureEntropy_of_forall_small (g.continuous_toFun t) (half_pos hδ)
      fun m a ha hsmall η hη ↦ hrate t ht η (mem_invariantProbabilities.1 hη) a ha fun x y hxy ↦
        (hdist x y ((hsmall x y hxy).trans_lt (half_lt_self hδ))).le

/-- For an expansive flow on a compact metric space, the entropy of the time-`t` map is upper
semicontinuous on the invariant probabilities of the flow, with the weak topology. -/
theorem upperSemicontinuousOn_measureEntropy_flowInvariantProbabilities (h : IsExpansiveFlow g)
    (t : ℝ) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (g t) : EReal)) (flowInvariantProbabilities g) :=
  (h.upperSemicontinuousOn_measureEntropy t).mono
    (flowInvariantProbabilities_subset_invariantProbabilities g t)

end TauCeti.IsExpansiveFlow
