/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.DisjointBlocks
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Failure probabilities in windows of independent blocks

If each block has a success event, measurable in that block, a window of `m + 1` disjoint
blocks offers at least `m` independent chances even after excluding the block that reads a
specified conditioning coordinate. Here a window is just a finite set of block indices.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace TauCeti.Probability

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {μ : Measure Ω} {X : ∀ i, Ω → β i}

/-- The probability that `A` occurs and no block in the window `s` succeeds is at most
`P(A) * (1 - q)^m`. Each block has success probability at least `q`, and `A` depends on only
one coordinate, which can affect at most one block in the window. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_inter_biInter_compl_le_of_blockSigma
    (hX : iIndepFun X μ) {B : κ → Set ι} {E : κ → Set Ω} {s : Finset κ}
    (hB : (↑s : Set κ).PairwiseDisjoint B)
    (hmX : ∀ j ∈ s, ∀ k ∈ B j, Measurable (X k))
    (hE : ∀ j ∈ s, MeasurableSet[blockSigma X (B j)] (E j))
    {i : ι} (hmi : Measurable (X i)) {A : Set Ω} (hA : MeasurableSet[blockSigma X {i}] A)
    {q : unitInterval} (hq : ∀ j ∈ s, (q : ℝ) ≤ μ.real (E j))
    {m : ℕ} (hm : m < #s) :
    μ.real (A ∩ ⋂ j ∈ s, (E j)ᶜ) ≤ μ.real A * (1 - q : ℝ) ^ m := by
  classical
  have := hX.isProbabilityMeasure
  let t := s.filter fun j ↦ i ∉ B j
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hcard : m ≤ #t := by
    have hbad : #(s.filter fun j ↦ i ∈ B j) ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {j k} hj hk ↦ ?_
      obtain ⟨hjs, hji⟩ := Finset.mem_filter.mp hj
      obtain ⟨hks, hki⟩ := Finset.mem_filter.mp hk
      exact not_not.mp fun hne ↦ Set.disjoint_left.mp (hB hjs hks hne) hji hki
    have htotal : #(s.filter fun j ↦ i ∈ B j) + #t = #s :=
      Finset.card_filter_add_card_filter_not _
    omega
  -- Index the conditioning block by `none` and the retained blocks by `some`.
  let C : Option t → Set ι := fun j ↦ j.elim {i} fun j ↦ B j
  let F : Option t → Set Ω := fun j ↦ j.elim A fun j ↦ (E j)ᶜ
  have havoid (j : t) : i ∉ B j := (Finset.mem_filter.mp j.property).2
  have hI : iIndep (fun j ↦ blockSigma X (C j)) μ := by
    apply hX.iIndep_blockSigma
    · intro j k hk
      cases j with
      | none => exact (Set.mem_singleton_iff.mp hk).symm ▸ hmi
      | some j => exact hmX j (hsub j.property) k hk
    · intro j k hjk
      cases j <;> cases k
      · exact (hjk rfl).elim
      · exact Set.disjoint_singleton_left.mpr (havoid _)
      · exact Set.disjoint_singleton_right.mpr (havoid _)
      · rename_i j k
        exact hB (hsub j.property) (hsub k.property) (fun h ↦ hjk (congrArg some (Subtype.ext h)))
  have hprod := hI.meas_iInter (s := F)
    (Option.forall.mpr ⟨hA, fun j ↦ (hE j (hsub j.property)).compl⟩)
  calc
    _ ≤ μ.real (A ∩ ⋂ j ∈ t, (E j)ᶜ) :=
      measureReal_mono (Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left hsub))
    _ = μ.real A * ∏ j ∈ t, μ.real (E j)ᶜ := by
      simp only [Set.iInter_option, F, Option.elim_none, Option.elim_some, Set.iInter_subtype,
        Fintype.prod_option] at hprod
      simp only [measureReal_def, hprod, ENNReal.toReal_mul, ENNReal.toReal_prod]
      exact congrArg _ (Finset.prod_coe_sort t fun j ↦ (μ (E j)ᶜ).toReal)
    _ ≤ μ.real A * (1 - q : ℝ) ^ #t := by
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j hj ↦ ?_
      rw [probReal_compl_eq_one_sub (blockSigma_le _ (hmX j (hsub hj)) _ (hE j (hsub hj)))]
      exact sub_le_sub_left (hq j (hsub hj)) _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr q.property.2) (sub_le_self _ q.property.1) hcard)
      measureReal_nonneg

end TauCeti.Probability
