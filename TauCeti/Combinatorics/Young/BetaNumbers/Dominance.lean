/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Partitions.Dominance
import TauCeti.Algebra.Order.BigOperators.Dominance.Rearrangement
import TauCeti.Data.Fin.StrictAnti

/-!
# Sorting shifted rearrangements of a partition

Let `λ` be a partition of `n` with at most `N` parts, and let `d : Fin N → ℕ` list its parts in
some order. If the shifted exponents `dᵢ + (N - 1 - i)` are distinct, sorting them into decreasing
order gives the beta-numbers `μᵢ + (N - 1 - i)` of a partition `μ` of `n` (this is how an
alternant `a_{d + δ}` becomes `± s_μ a_δ`). Then `λ` dominates `μ`, and `μ = λ` only when `d`
already lists the parts of `λ` in decreasing order. This is the triangularity behind the action
of Macdonald's difference operators on the monomial symmetric polynomials.

Dominance of partitions is read off their row lengths as vectors on `Fin N`
(`Nat.Partition.dominates_iff_dominates_rowLen`). There it follows from the inequality for sums of
largest coordinates `TauCeti.dominates_of_add_comp_eq_add`, and the equality case from
`TauCeti.comp_eq_of_add_comp_eq_add`.

## Main results

* `Nat.Partition.exists_betaNumber_eq_of_injective`: when the shifted exponents `dᵢ + (N - 1 - i)`
  of a vector `d` of total `n` are distinct, they rearrange the beta-numbers of a partition of
  `n`.
* `Nat.Partition.dominates_of_betaNumber_eq`: if the beta-numbers of `μ` rearrange
  `dᵢ + (N - 1 - i)` for a rearrangement `d` of the parts of `λ`, then `λ` dominates `μ`.
* `Nat.Partition.eq_rowLen_of_betaNumber_eq`: if moreover `μ = λ`, then `d` is the decreasing
  list of the parts of `λ`.
* `Nat.Partition.exists_betaNumber_eq_of_majorizes`: sorting distinct exponents majorized by the
  beta-numbers of `λ` gives the beta-numbers of a partition dominated by `λ`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, pp. 315–317: the triangularity of the difference operators on the monomial
  symmetric functions, which follows (3.4)–(3.5).
-/

public section

open Finset YoungDiagram

namespace Nat.Partition

variable {n N : ℕ}

/-- **Sorting shifted exponents into beta-numbers.** Let `d : Fin N → ℕ` have total `n`. If the
shifted exponents `dᵢ + (N - 1 - i)` are distinct, a permutation `w` sorts them into the
beta-numbers `μᵢ + (N - 1 - i)` of a partition `μ` of `n` with at most `N` parts. -/
theorem exists_betaNumber_eq_of_injective {d : Fin N → ℕ} (hsum : ∑ j, d j = n)
    (hinj : Function.Injective fun j : Fin N ↦ d j + (N - 1 - j)) :
    ∃ (μ : n.Partition) (w : Equiv.Perm (Fin N)), μ.parts.card ≤ N ∧
      ∀ i : Fin N, (ofPartition μ).betaNumber N i = d (w i) + (N - 1 - w i) := by
  obtain ⟨ν, hνN, hνβ⟩ := exists_eq_betaNumber_of_strictAnti hinj.strictAnti_sortDesc
  -- The beta-numbers of `ν` and the shifted exponents have the same total.
  have hcard : ν.card = n := by
    have h := sum_betaNumber ν hνN
    rwa [(Fintype.sum_congr _ _ hνβ).trans (Equiv.sum_comp _ fun j : Fin N ↦ d j + (N - 1 - j)),
      sum_add_distrib, add_left_inj, hsum, eq_comm] at h
  refine ⟨ν.toPartition hcard, Tuple.sortDesc fun j : Fin N ↦ d j + (N - 1 - j), ?_,
    fun i ↦ ?_⟩
  · rwa [← colLen_zero_ofPartition, ofPartition_toPartition]
  · rw [ofPartition_toPartition, hνβ, Function.comp_apply]

/-- **Sorting a shifted rearrangement of a partition only lowers it in the dominance order.** Let
`d : Fin N → ℕ` list the parts of `λ` in some order, `d ∘ e` being the decreasing one. If the
beta-numbers `μᵢ + (N - 1 - i)` of `μ` are the shifted exponents `d (w i) + (N - 1 - w i)`, then
`λ` dominates `μ`. -/
theorem dominates_of_betaNumber_eq {lam μ : n.Partition} (hlam : lam.parts.card ≤ N)
    (hμ : μ.parts.card ≤ N) {d : Fin N → ℕ} {e w : Equiv.Perm (Fin N)}
    (hd : d ∘ e = fun i : Fin N ↦ (ofPartition lam).rowLen i)
    (hβ : ∀ i : Fin N, (ofPartition μ).betaNumber N i = d (w i) + (N - 1 - w i)) :
    lam.Dominates μ := by
  rw [dominates_iff_dominates_rowLen hlam hμ, ← hd]
  refine TauCeti.dominates_of_add_comp_eq_add (y := fun i : Fin N ↦ N - 1 - (i : ℕ)) (w := w)
    (hd ▸ fun i j hij ↦ rowLen_anti _ _ _ hij) (fun i j hij ↦ Nat.sub_le_sub_left hij _)
    (funext fun i ↦ ?_)
  simpa [betaNumber_def] using (hβ i).symm

/-- **Equality in the sorting.** If, in `Nat.Partition.dominates_of_betaNumber_eq`, the sorted
partition is `λ` itself, then `d` lists the parts of `λ` in decreasing order. -/
theorem eq_rowLen_of_betaNumber_eq {lam : n.Partition} {d : Fin N → ℕ}
    {e w : Equiv.Perm (Fin N)} (hd : d ∘ e = fun i : Fin N ↦ (ofPartition lam).rowLen i)
    (hβ : ∀ i : Fin N, (ofPartition lam).betaNumber N i = d (w i) + (N - 1 - w i)) :
    d = fun i : Fin N ↦ (ofPartition lam).rowLen i := by
  rw [← hd]
  refine (TauCeti.comp_eq_of_add_comp_eq_add (y := fun i : Fin N ↦ N - 1 - (i : ℕ)) (w := w)
    (hd ▸ fun i j hij ↦ rowLen_anti _ _ _ hij) (fun i j hij ↦ Nat.sub_lt_sub_left
      ((Fin.lt_def.1 hij).trans_le (Nat.le_sub_one_of_lt j.isLt)) hij) (funext fun i ↦ ?_)).symm
  simpa [betaNumber_def, ← hβ] using congrArg (· + (N - 1 - (i : ℕ))) (congrFun hd i).symm

/-- **Sorting exponents majorized by beta-numbers.** Let `λ` be a partition of `n` with at most `N`
parts, and let `β : Fin N → ℕ` have distinct entries and be majorized by the beta-numbers
`λᵢ + (N - 1 - i)` of `λ`. Sorting `β` into decreasing order gives the beta-numbers of a partition
`ν` of `n` with at most `N` parts, and `λ` dominates `ν`. -/
theorem exists_betaNumber_eq_of_majorizes {lam : n.Partition} (hlam : lam.parts.card ≤ N)
    {β : Fin N → ℕ} (hinj : Function.Injective β)
    (hβ : TauCeti.Majorizes β fun j : Fin N ↦ (ofPartition lam).betaNumber N j) :
    ∃ ν : n.Partition, ν.parts.card ≤ N ∧ lam.Dominates ν ∧
      ∀ i : Fin N, (ofPartition ν).betaNumber N i = β (Tuple.sortDesc β i) := by
  have hlam0 : (ofPartition lam).colLen 0 ≤ N := (colLen_zero_ofPartition lam).trans_le hlam
  obtain ⟨ν, hνN, hνβ⟩ := exists_eq_betaNumber_of_strictAnti hinj.strictAnti_sortDesc
  -- The sorted vector `β ∘ sortDesc β` lies below the beta-numbers of `λ` in the dominance order.
  have hdom : TauCeti.Dominates (β ∘ Tuple.sortDesc β)
      fun j : Fin N ↦ (ofPartition lam).betaNumber N j := by
    rw [← TauCeti.majorizes_comp_perm_left_iff (Tuple.sortDesc β),
      TauCeti.majorizes_iff_prefixSum_of_antitone (Tuple.antitone_sortDesc β)
        (strictAnti_betaNumber _ N).antitone] at hβ
    exact TauCeti.dominates_iff_forall_prefixSum_le.2 ⟨hβ.2.symm, hβ.1⟩
  -- Comparing totals, `ν` has `n` cells.
  have hcard : ν.card = n := by
    have hs : ∑ j : Fin N, ν.betaNumber N j = ∑ j : Fin N, (ofPartition lam).betaNumber N j := by
      rw [← hβ.sum, ← Equiv.sum_comp (Tuple.sortDesc β) β]
      exact Fintype.sum_congr _ _ hνβ
    have h := sum_betaNumber (ofPartition lam) hlam0
    rw [card_ofPartition, ← hs, sum_betaNumber ν hνN] at h
    exact add_right_cancel h
  have hν : ofPartition (ν.toPartition hcard) = ν := ofPartition_toPartition hcard
  have hνN' : (ν.toPartition hcard).parts.card ≤ N := by rwa [← colLen_zero_ofPartition, hν]
  refine ⟨ν.toPartition hcard, hνN', ?_, fun i ↦ by rw [hν, hνβ, Function.comp_apply]⟩
  -- Cancelling the staircase from the beta-numbers compares the row lengths.
  rw [dominates_iff_dominates_rowLen hlam hνN', hν]
  refine TauCeti.Dominates.of_add_right (f := fun j : Fin N ↦ N - 1 - (j : ℕ)) ?_
  convert hdom using 1
  · exact funext fun j ↦ (betaNumber_def _ _ _).symm.trans (hνβ j)
  · exact funext fun j ↦ (betaNumber_def _ _ _).symm

end Nat.Partition
