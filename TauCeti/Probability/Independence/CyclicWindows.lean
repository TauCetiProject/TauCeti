/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Independence.Block.Windows
import TauCeti.Probability.ConditionalProbability

/-!
# Failure probabilities for cyclic windows of independent blocks

A window consists of a starting block and its next `m` neighbours in `Fin n`, with addition
wrapping at `n`. For disjoint blocks of independent coordinates with success probabilities
at least `q`, the chance that some entire window fails is at most `n * (1 - q)^m` even
conditional on an event that reads one coordinate.
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped Finset

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {μ : Measure Ω} {X : ∀ i, Ω → β i} {n m : ℕ}

/-- The probability that `A` occurs and some cyclic window of `m + 1` blocks has no success is
at most `P(A) * n * (1 - q)^m`. The event `A` reads one coordinate, which may lie outside
all the blocks. -/
theorem iIndepFun.measureReal_inter_exists_cyclic_window_failure_le
    (hX : iIndepFun X μ) (hm : m + 1 ≤ n) {B : Fin n → Set ι} {E : Fin n → Set Ω}
    (hB : Pairwise (Function.onFun Disjoint B)) (hmX : ∀ j, ∀ k ∈ B j, Measurable (X k))
    (hE : ∀ j, MeasurableSet[blockSigma X (B j)] (E j))
    {i : ι} (hmi : Measurable (X i)) {A : Set Ω} (hA : MeasurableSet[blockSigma X {i}] A)
    {q : unitInterval} (hq : ∀ j, (q : ℝ) ≤ μ.real (E j)) :
    μ.real (A ∩ {ω | ∃ j : Fin n, ∀ k : Fin (m + 1), ω ∉ E (j + Fin.castLE hm k)}) ≤
      μ.real A * (n * (1 - q : ℝ) ^ m) := by
  classical
  have := hX.isProbabilityMeasure
  let W (j : Fin n) := Finset.univ.image fun k : Fin (m + 1) ↦ j + Fin.castLE hm k
  have hcard (j : Fin n) : #(W j) = m + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    exact fun _ _ h ↦ Fin.castLE_injective hm (add_left_cancel h)
  have hwindow (j : Fin n) : μ.real (A ∩ ⋂ l ∈ W j, (E l)ᶜ) ≤
      μ.real A * (1 - q : ℝ) ^ m :=
    hX.measureReal_inter_biInter_compl_le_of_blockSigma
      (fun _ _ _ _ hne ↦ hB hne) (fun l _ ↦ hmX l) (fun l _ ↦ hE l) hmi hA (fun l _ ↦ hq l)
      (by rw [hcard j]; exact Nat.lt_succ_self m)
  have hevents : (A ∩ {ω | ∃ j : Fin n, ∀ k : Fin (m + 1), ω ∉ E (j + Fin.castLE hm k)}) =
      ⋃ j : Fin n, A ∩ ⋂ l ∈ W j, (E l)ᶜ := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_compl_iff, W,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hAω, j, h⟩
      exact ⟨j, hAω, fun _ ⟨k, hk⟩ ↦ hk ▸ h k⟩
    · rintro ⟨j, hAω, h⟩
      exact ⟨hAω, j, fun k ↦ h _ ⟨k, rfl⟩⟩
  rw [hevents]
  calc
    _ ≤ ∑ j : Fin n, μ.real (A ∩ ⋂ l ∈ W j, (E l)ᶜ) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin n, μ.real A * (1 - q : ℝ) ^ m := Finset.sum_le_sum fun j _ ↦ hwindow j
    _ = _ := by simp [mul_left_comm]

/-- Conditional on an event reading one coordinate, the chance that some cyclic window of
`m + 1` blocks has no success is at most `n * (1 - q)^m`. The estimate includes the zero
conditional measure when the conditioning event has probability zero. -/
theorem iIndepFun.cond_real_exists_cyclic_window_failure_le
    (hX : iIndepFun X μ) (hm : m + 1 ≤ n) {B : Fin n → Set ι} {E : Fin n → Set Ω}
    (hB : Pairwise (Function.onFun Disjoint B)) (hmX : ∀ j, ∀ k ∈ B j, Measurable (X k))
    (hE : ∀ j, MeasurableSet[blockSigma X (B j)] (E j))
    {i : ι} (hmi : Measurable (X i)) {A : Set Ω} (hA : MeasurableSet[blockSigma X {i}] A)
    {q : unitInterval} (hq : ∀ j, (q : ℝ) ≤ μ.real (E j)) :
    (ProbabilityTheory.cond μ A).real
      {ω | ∃ j : Fin n, ∀ k : Fin (m + 1), ω ∉ E (j + Fin.castLE hm k)} ≤
      n * (1 - q : ℝ) ^ m := by
  rw [cond_real_apply
    (blockSigma_le _ (fun _ hk ↦ (Set.mem_singleton_iff.mp hk).symm ▸ hmi) _ hA).nullMeasurableSet]
  rcases measureReal_nonneg (μ := μ) (s := A) |>.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr q.property.2) _)
  apply (div_le_iff₀ h).mpr
  rw [mul_comm]
  exact hX.measureReal_inter_exists_cyclic_window_failure_le hm hB hmX hE hmi hA hq

end ProbabilityTheory
