/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Core
public import TauCeti.GameTheory.Cooperative.MarginalVector
public import TauCeti.Order.Lattice.Submodular
import TauCeti.Data.Fintype.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Marginal vectors in the core of a convex game

A supermodular coalition worth function gives every coalition at least its worth minus the
empty worth under every marginal vector. When the empty worth vanishes, each marginal vector
therefore belongs to the core. Conversely, if every marginal vector lies in the core, the
worth function is supermodular. This is the Shapley–Ichiishi characterization of convex games.
The results allow empty player sets and negative worths.

For the converse, order the players by the four regions determined by two coalitions. The
intersection, the first coalition and the union are prefixes of this order. Their marginal
payoffs telescope to their worths, and the core inequality for the second coalition gives
supermodularity.

The coalition inequality follows the increasing-marginal argument of L. S. Shapley,
*Notes on n-person games VII: cores of convex games*, RAND RM-4571-PR (1965), Lemma 3.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Finset ι → ℝ}

/-- For a convex worth function, any coalition receives at least its worth minus the empty
worth from every marginal vector. No normalization is required. -/
theorem le_sum_marginalVector_of_isSubmodular_neg (hv : IsSubmodular (-v))
    (σ : ι ≃ Fin (Fintype.card ι)) (T : Finset ι) :
    v T - v ∅ ≤ ∑ i ∈ T, marginalVector v σ i := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain hT | hT := T.eq_empty_or_nonempty
    · simp [hT]
    obtain ⟨a, ha, hmax⟩ := T.exists_max_image σ hT
    have hsub : T.erase a ⊆ predecessors σ a := by
      intro b hb
      apply (mem_predecessors σ a b).mpr
      exact lt_of_le_of_ne (hmax b (mem_of_mem_erase hb))
        (fun h ↦ (ne_of_mem_erase hb) (σ.injective h))
    have hbound := hv.apply (insert a (T.erase a)) (predecessors σ a)
    have hunion : insert a (T.erase a) ∪ predecessors σ a =
        insert a (predecessors σ a) := by grind
    have hinter : insert a (T.erase a) ∩ predecessors σ a = T.erase a := by
      have hnot : a ∉ predecessors σ a := by simp
      grind
    simp only [Pi.neg_apply, hunion, hinter] at hbound
    have hprev := ih (T.erase a) (erase_ssubset ha)
    rw [← insert_erase ha, sum_insert (notMem_erase a T)]
    rw [marginalVector_apply, insert_erase ha]
    rw [insert_erase ha] at hbound
    linarith

/-- Every marginal vector of a convex game belongs to its core. -/
theorem marginalVector_mem_core_of_isSubmodular_neg (hv : IsSubmodular (-v))
    (hzero : v ∅ = 0) (σ : ι ≃ Fin (Fintype.card ι)) : marginalVector v σ ∈ core v := by
  refine mem_core.mpr ⟨?_, fun T ↦ ?_⟩
  · simp [sum_marginalVector, hzero]
  · simpa [hzero] using le_sum_marginalVector_of_isSubmodular_neg hv σ T

-- Sorting by the four regions makes the three coalitions in the supermodular inequality
-- into prefixes of one order, so their marginal sums are simultaneously tight.
private theorem exists_marginalVector_tight (hzero : v ∅ = 0) (S T : Finset ι) :
    ∃ σ : ι ≃ Fin (Fintype.card ι),
      (∑ i ∈ S ∩ T, marginalVector v σ i) = v (S ∩ T) ∧
      (∑ i ∈ S, marginalVector v σ i) = v S ∧
      (∑ i ∈ S ∪ T, marginalVector v σ i) = v (S ∪ T) := by
  classical
  let key (i : ι) : ℕ := if i ∈ S ∩ T then 0 else if i ∈ S then 1 else if i ∈ T then 2 else 3
  let f (i : ι) : ℕ ×ₗ Fin (Fintype.card ι) := toLex (key i, Fintype.equivFin ι i)
  have hf : Function.Injective f := by
    intro a b h
    exact (Fintype.equivFin ι).injective (congrArg (fun z ↦ (ofLex z).2) h)
  let : LinearOrder ι := LinearOrder.lift' f hf
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  have hkey {a b : ι} (hab : a ≤ b) : key a ≤ key b :=
    Prod.Lex.monotone_fst (f a) (f b) hab
  have hp (U : Finset ι) (hU : ∀ a b : ι, a ≤ b → b ∈ U → a ∈ U) :
      orderPrefix e.toEquiv U.card = U := by
    have he := U.image_orderIso_eq_filter_lt e hU
    ext i
    have hi := congrArg (fun V ↦ e i ∈ V) he
    simpa using hi.symm
  have hI : orderPrefix e.toEquiv (S ∩ T).card = S ∩ T := hp _ (by
    intro a b hab hb
    have h := hkey hab
    simp only [key, hb, ite_true] at h
    split_ifs at h <;> grind)
  have hS : orderPrefix e.toEquiv S.card = S := hp _ (by
    intro a b hab hb
    have h := hkey hab
    simp only [key] at h
    split_ifs at h <;> grind)
  have hU : orderPrefix e.toEquiv (S ∪ T).card = S ∪ T := hp _ (by
    intro a b hab hb
    have h := hkey hab
    simp only [key] at h
    split_ifs at h <;> grind)
  refine ⟨e.toEquiv, ?_, ?_, ?_⟩
  · simpa only [hI, hzero, sub_zero] using
      sum_orderPrefix_marginalVector v e.toEquiv (S ∩ T).card
  · simpa only [hS, hzero, sub_zero] using
      sum_orderPrefix_marginalVector v e.toEquiv S.card
  · simpa only [hU, hzero, sub_zero] using
      sum_orderPrefix_marginalVector v e.toEquiv (S ∪ T).card

/-- A normalized worth function is convex exactly when every marginal vector is in its core
(Shapley's theorem and Ichiishi's converse). -/
theorem isSubmodular_neg_iff_forall_marginalVector_mem_core (hzero : v ∅ = 0) :
    IsSubmodular (-v) ↔ ∀ σ, marginalVector v σ ∈ core v := by
  refine ⟨fun hv σ ↦ marginalVector_mem_core_of_isSubmodular_neg hv hzero σ, ?_⟩
  intro h
  rw [isSubmodular_def]
  intro S T
  obtain ⟨σ, hI, hS, hU⟩ := exists_marginalVector_tight hzero S T
  have hT := le_sum_of_mem_core (h σ) T
  have hs := sum_union_inter (f := marginalVector v σ) (s₁ := S) (s₂ := T)
  simp only [hI, hS, hU] at hs
  simp only [Pi.neg_apply]
  linarith

/-! The squared-cardinality game, majority, and the necessity of normalization. -/

example (σ : Fin 3 ≃ Fin (Fintype.card (Fin 3))) :
    marginalVector (fun S : Finset (Fin 3) ↦ (S.card : ℝ) ^ 2) σ ∈
      core (fun S : Finset (Fin 3) ↦ (S.card : ℝ) ^ 2) := by
  apply marginalVector_mem_core_of_isSubmodular_neg (hzero := by simp)
  rw [isSubmodular_def]
  intro S T
  have hcard : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast card_union_add_card_inter S T
  have hS : ((S ∩ T).card : ℝ) ≤ S.card := by
    exact_mod_cast card_le_card inter_subset_left
  have hT : ((S ∩ T).card : ℝ) ≤ T.card := by
    exact_mod_cast card_le_card inter_subset_right
  simp only [Pi.neg_apply]
  nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hT)]

example : ¬ ∀ σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
    marginalVector (fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then (1 : ℝ) else 0) σ ∈
      core (fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then (1 : ℝ) else 0) := by
  rw [← isSubmodular_neg_iff_forall_marginalVector_mem_core (by simp)]
  intro h
  have hp := h.apply {0, 1} {1, 2}
  norm_num [Finset.union_insert, Finset.insert_comm] at hp

example : IsSubmodular (-(fun _ : Finset (Fin 1) ↦ (1 : ℝ))) ∧
    ¬ ∀ σ : Fin 1 ≃ Fin (Fintype.card (Fin 1)),
      marginalVector (fun _ : Finset (Fin 1) ↦ (1 : ℝ)) σ ∈
        core (fun _ : Finset (Fin 1) ↦ (1 : ℝ)) := by
  refine ⟨isSubmodular_const (-1), fun h ↦ ?_⟩
  have hp := le_sum_of_mem_core (h (Fintype.equivFin (Fin 1))) ∅
  norm_num at hp

end TauCeti
