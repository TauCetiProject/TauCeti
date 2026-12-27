/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.FirstPassage
import TauCeti.Probability.Independence.Sign

/-!
# Lévy's inequality for the largest partial sum of symmetric summands

Let `X 0, X 1, …` be independent real random variables, each with the law of its negative, and
let `S k = TauCeti.Probability.partialSum X k = ∑ i < k, X i` be their partial sums. Then for
every `n : ℕ` and every real `a`

  `P(∃ k ∈ [1, n], a < S k) ≤ 2 * P(a < S n)`,

that is, the largest of the partial sums `S 1, …, S n` exceeds `a` with at most twice the
probability that the last one does. The constant `2` is attained: for two independent fair signs
and `a = 1 / 2` both sides equal `1 / 2`. The whole family is assumed independent, but only the
summands `X i` with `i < n` need be symmetric; the others need not even be measurable.

The proof splits the left event at the first time `k ∈ [1, n]` with `a < S k`. The event that this
time is `k` depends only on `X 0, …, X (k - 1)`, and the increment `S n - S k` depends only on
`X k, …, X (n - 1)`. The increment is a sum of independent symmetric summands, so it is
symmetric and nonnegative with probability at least `1 / 2`, and on that event `a < S k ≤ S n`.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_lt_partialSum_le`: Lévy's inequality for the
  largest partial sum of independent symmetric real random variables.

## References

* P. Lévy, *Théorie de l'addition des variables aléatoires*, Gauthier-Villars, Paris, 1937.
* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  Theorem 5.2.7, p. 278, for independent identically distributed symmetric summands and `a > 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (partialSum partialSum_sub_partialSum measurable_partialSum
  ae_forall_le_partialSum_eq blockSigma measurable_blockSigma_of_mem)

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- Lévy's inequality for a family of measurable summands. The public form
`measureReal_exists_lt_partialSum_le` needs no measurability beyond what symmetry entails. -/
private theorem measureReal_exists_lt_partialSum_le_of_measurable (hind : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) {n : ℕ}
    (hsymm : ∀ i < n, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (a : ℝ) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, a < partialSum X k ω} ≤
      2 * μ.real {ω | a < partialSum X n ω} := by
  have := hind.isProbabilityMeasure
  have hset : {ω | ∃ k ∈ Finset.Icc 1 n, a < partialSum X k ω} =
      ⋃ k ∈ Finset.Icc 1 n, {ω | a < partialSum X k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  -- The first-passage inequality with `A k = {a < S k}`, `B k = {0 ≤ S n - S k}`, `c = 1 / 2`.
  have key := hind.mul_measureReal_biUnion_le hX (s := Finset.Icc 1 n)
    (A := fun k ↦ {ω | a < partialSum X k ω})
    (B := fun k ↦ {ω | 0 ≤ partialSum X n ω - partialSum X k ω})
    (T := {ω | a < partialSum X n ω}) (c := 2⁻¹)
    (fun k _ ↦ measurableSet_lt measurable_const
      (measurable_partialSum fun i hi ↦ measurable_blockSigma_of_mem (Set.mem_Iio.2 hi)))
    (fun k hk ↦ by
      simp only [partialSum_sub_partialSum X (Finset.mem_Icc.1 hk).2]
      exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i hi ↦
        measurable_blockSigma_of_mem (Set.mem_Ici.2 (Finset.mem_Ico.1 hi).1)))
    (fun k hk ↦ by
      simp only [partialSum_sub_partialSum X (Finset.mem_Icc.1 hk).2]
      exact (hind.identDistrib_neg_finsetSum (Finset.Ico k n) fun i hi ↦
        hsymm i (Finset.mem_Ico.1 hi).2).inv_two_le_measureReal_nonneg)
    (fun k _ ω hωk _ hωn ↦ by
      simp only [Set.mem_ofPred_eq] at hωk hωn ⊢
      linarith)
  rw [← hset] at key
  linarith

/-- **Lévy's inequality** for the largest partial sum of symmetric summands. Let `X` be an
independent family of real random variables, `n : ℕ`, and let `X i` have the law of `-X i` for
every `i < n`. Then for every real `a`, with `S k = ∑ i < k, X i`,
`P(∃ k ∈ [1, n], a < S k) ≤ 2 * P(a < S n)`. -/
theorem measureReal_exists_lt_partialSum_le (hind : iIndepFun X μ) {n : ℕ}
    (hsymm : ∀ i < n, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (a : ℝ) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, a < partialSum X k ω} ≤
      2 * μ.real {ω | a < partialSum X n ω} := by
  -- Replace the summands by a measurable independent family, vanishing from `n` on.
  obtain ⟨Y, hYm, hXY, -, hindY⟩ := hind.exists_measurable_ae_eq (s := {i | i < n})
    (fun i hi ↦ (hsymm i hi).aemeasurable_snd) 0
  have hsymmY (i : ℕ) (hi : i < n) : IdentDistrib (fun ω ↦ -Y i ω) (Y i) μ μ :=
    ((IdentDistrib.of_ae_eq (hsymm i hi).aemeasurable_fst
      ((hXY i hi).fun_comp Neg.neg)).symm.trans (hsymm i hi)).trans
      (IdentDistrib.of_ae_eq (hsymm i hi).aemeasurable_snd (hXY i hi))
  have hS := ae_forall_le_partialSum_eq (n := n) hXY
  -- Both events of the statement agree almost everywhere with the events for `Y`.
  have hE : μ.real {ω | ∃ k ∈ Finset.Icc 1 n, a < partialSum X k ω} =
      μ.real {ω | ∃ k ∈ Finset.Icc 1 n, a < partialSum Y k ω} :=
    measureReal_congr <| Filter.Eventually.set_eq <| hS.mono fun ω hω ↦
      exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k (Finset.mem_Icc.1 hk).2]
  have hN : μ.real {ω | a < partialSum X n ω} = μ.real {ω | a < partialSum Y n ω} :=
    measureReal_congr <| Filter.Eventually.set_eq <| hS.mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, hω n le_rfl]
  rw [hE, hN]
  exact measureReal_exists_lt_partialSum_le_of_measurable hindY hYm hsymmY a

end ProbabilityTheory.iIndepFun
