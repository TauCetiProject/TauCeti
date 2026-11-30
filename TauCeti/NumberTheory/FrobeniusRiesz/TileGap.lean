/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Fin.Embedding
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.CyclicWindows

/-!
# Gaps between marked tiles on a sampled orbit

Partition the cyclically ordered positions into complete tiles of equal width, skipping the
incomplete suffix when cycling through the tiles. If each tile is marked with probability at
least `q`, a run of `M + 1` unmarked tiles has conditional probability at most `(1 - q)^M`
given that a specified position is selected. A union bound costs one factor of the number of
complete tiles. The bound can be used with any marking rule depending only on its tile.

This is the marked-tile term of Levent Alpöge's `Formalism.G0.TileConditionFailureProbBound`
([statement][tile-condition]), proved in
[`Formalism.G0.choice_of_tops_refined_holds`][tile-condition-proof].
Including the starting tile leaves at least `M` complete tiles that do not read the
conditioned coordinate.

[tile-condition]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SubspaceCounting/GoodOrbitIntervalTileCondition.lean#L38
[tile-condition-proof]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L590
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- Tile `t` starts at position `t * w`. The first `n / w` tiles of width `w` fit in `n`
positions; the incomplete suffix is not in the image of this embedding. -/
def completeTileEmbedding (n w : ℕ) : Fin (n / w) × Fin w ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n w))

/-- The position of an entry in a complete tile is its start plus its offset. -/
@[simp]
theorem val_completeTileEmbedding {n w : ℕ} (t : Fin (n / w)) (j : Fin w) :
    (completeTileEmbedding n w (t, j)).val = t.val * w + j.val := by
  calc
    _ = j.val + w * t.val := rfl
    _ = _ := by ac_rfl

/-- The event that some cyclic run of `M + 1` complete tiles has no mark.
Addition on `Fin (n / w)` wraps at the last complete tile, not at the incomplete suffix. -/
def cyclicUnmarkedRun {n w M : ℕ} (hM : M + 1 ≤ n / w) (A : Set (Fin w → Bool)) :
    Set (Fin n → Bool) :=
  {x | ∃ t : Fin (n / w), ∀ i : Fin (M + 1),
    (fun j ↦ x (completeTileEmbedding n w (t + Fin.castLE hM i, j))) ∉ A}

/-- A sample belongs to the gap event exactly when all tiles in some run are unmarked. -/
@[simp]
theorem mem_cyclicUnmarkedRun {n w M : ℕ} (hM : M + 1 ≤ n / w)
    {A : Set (Fin w → Bool)} {x : Fin n → Bool} :
    x ∈ cyclicUnmarkedRun hM A ↔ ∃ t : Fin (n / w), ∀ i : Fin (M + 1),
      (fun j ↦ x (completeTileEmbedding n w (t + Fin.castLE hM i, j))) ∉ A := (Iff.rfl)

/-- The joint probability that `a` is selected and some cyclic run of `M + 1` complete tiles
has no mark is at most the selection probability times `(n / w) * (1 - q)^M`. -/
theorem measureReal_selected_inter_cyclicUnmarkedRun_le {n w M : ℕ}
    (hM : M + 1 ≤ n / w) (p : Fin n → unitInterval) (a : Fin n)
    (A : Set (Fin w → Bool)) (q : unitInterval)
    (hmark : ∀ t : Fin (n / w), (q : ℝ) ≤
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
        ((fun x j ↦ x (completeTileEmbedding n w (t, j))) ⁻¹' A)) :
    (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
      ({x | x a = true} ∩ cyclicUnmarkedRun hM A) ≤
        (p a : ℝ) * ((n / w : ℕ) * (1 - (q : ℝ)) ^ M) := by
  let μ (i : Fin n) := bernoulliMeasure true false (p i)
  let X (i : Fin n) (x : Fin n → Bool) := x i
  let B (t : Fin (n / w)) := range fun j : Fin w ↦ completeTileEmbedding n w (t, j)
  let E (t : Fin (n / w)) := (fun x j ↦ X (completeTileEmbedding n w (t, j)) x) ⁻¹' A
  have hX : iIndepFun X (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hB : Pairwise (Function.onFun Disjoint B) := by
    intro s t hst
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
    exact hst (congrArg Prod.fst ((completeTileEmbedding n w).injective hk.symm))
  have hE (t : Fin (n / w)) : MeasurableSet[Probability.blockSigma X (B t)] (E t) := by
    have ht : Measurable[Probability.blockSigma X (B t)]
        (fun x j ↦ X (completeTileEmbedding n w (t, j)) x) :=
      @Measurable.of_eval _ _ _ (Probability.blockSigma X (B t)) _ _ fun j ↦
        Probability.measurable_blockSigma_of_mem (Z := X) (S := B t) (mem_range_self j)
    exact ht MeasurableSet.of_discrete
  have ha : MeasurableSet[Probability.blockSigma X {a}] {x | x a = true} :=
    Probability.measurable_blockSigma_of_mem (Z := X) (mem_singleton a)
      (measurableSet_singleton true)
  rw [← Probability.measureReal_pi_bernoulliMeasure_eval_eq_true p a]
  exact hX.measureReal_inter_exists_cyclic_window_failure_le hM hB
    (fun _ i _ ↦ measurable_pi_apply i) hE (measurable_pi_apply a) ha hmark

/-- Conditional on selecting `a`, the probability of a cyclic run of `M + 1` unmarked
complete tiles is bounded by the number of complete tiles times `(1 - q)^M`.
For a null selection event the conditional measure is zero. -/
theorem cond_real_cyclicUnmarkedRun_le {n w M : ℕ} (hM : M + 1 ≤ n / w)
    (p : Fin n → unitInterval) (a : Fin n) (A : Set (Fin w → Bool)) (q : unitInterval)
    (hmark : ∀ t : Fin (n / w), (q : ℝ) ≤
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
        ((fun x j ↦ x (completeTileEmbedding n w (t, j))) ⁻¹' A)) :
    (ProbabilityTheory.cond (Measure.pi fun i ↦ bernoulliMeasure true false (p i))
      {x | x a = true}).real (cyclicUnmarkedRun hM A) ≤
        (n / w : ℕ) * (1 - (q : ℝ)) ^ M := by
  rw [cond_real_apply (measurableSet_eq_fun (measurable_pi_apply a) measurable_const),
    Probability.measureReal_pi_bernoulliMeasure_eval_eq_true]
  rcases (unitInterval.nonneg (p a)).eq_or_lt with h | hp
  · rw [← h, div_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr q.property.2) _)
  · exact (div_le_iff₀ hp).mpr
      ((measureReal_selected_inter_cyclicUnmarkedRun_le hM p a A q hmark).trans_eq (mul_comm ..))

end TauCeti
