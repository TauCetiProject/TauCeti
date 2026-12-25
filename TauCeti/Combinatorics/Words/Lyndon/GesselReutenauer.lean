/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.Combinatorics.Words.Lyndon.CFLFactorization
public import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.Combinatorics.Words.CyclicFactor
import TauCeti.Combinatorics.Words.Lyndon.SortReading
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Order.Monotone.FiberCard

/-!
# The Gessel–Reutenauer bijection

`TauCeti.exists_equiv_lyndonMultiset` proves the existence of an equivalence between
words of length `n` and multisets of Lyndon words of total length `n`. It preserves letter
counts and matches the cycle lengths of the standardization, including fixed points,
with the lengths of the factors.

The proof constructs a witness by following `Tuple.sort`, the inverse of `Tuple.standardize`,
starting just after the least index of each cycle. Stability makes each full cycle reading
a Lyndon word (`Tuple.isLyndon_sortReading_of_isCycleMin`). The readings of any fixed length
are in lexicographic order by starting rank (`Tuple.monotone_sortReading`). At a positive
common multiple of the cycle lengths, their last letters recover the original word in order.

Concatenating the Lyndon words in nonincreasing order is injective by Chen–Fox–Lyndon
uniqueness (`TauCeti.LyndonMultiset.concatenate_injective`). The composite therefore permutes
each finite class of rearrangements, giving surjectivity even for an infinite alphabet.

For words of length `n` over a linearly ordered alphabet,
`TauCeti.card_partition_standardize_eq_card_isCFLFactorization_map_length` compares the
`Nat.card` values of two sets of words. Over a finite alphabet, each multiset occurs
equally often as the cycle lengths of the standardization and as the Chen–Fox–Lyndon
factor lengths. The two multisets can differ on a single word.
For example, `01` standardizes to the identity and has the single factor `01` in its
Chen–Fox–Lyndon factorization. The word `10` standardizes to the transposition and factors
as `1` followed by `0`.

## References

* I. M. Gessel and C. Reutenauer, *Counting permutations with given cycle structure and
  descent set*, J. Combin. Theory Ser. A 64 (1993), 189–215, the original source.
* J. Fulman, *The combinatorics of biased riffle shuffles*, §3, arXiv:math/9712240v1, which
  describes the bijection in the form used here.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, Theorem 6.1.27,
  arXiv:1409.8356v7, for the Chen–Fox–Lyndon factorization theorem.
-/

noncomputable section

open Equiv Function Finset TauCeti

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

private abbrev Factor (α : Type*) [LinearOrder α] :=
  Σ d, {w : Fin d → α // (List.ofFn w).IsLyndon}

private def factor (i : Fin n → α) (x : Fin n) : Factor α :=
  let y := (sort i).cycleMin x
  ⟨minimalPeriod (sort i) y, fun j ↦ i (sort i ((sort i ^ (j : ℕ)) y)),
    by
      rw [← sortReading_def]
      exact isLyndon_sortReading_of_isCycleMin i ((sort i).isCycleMin_cycleMin x)⟩

@[simp] private theorem factor_fst (i : Fin n → α) (x : Fin n) :
    (factor i x).fst = minimalPeriod (sort i) ((sort i).cycleMin x) := rfl

@[simp] private theorem factor_snd_apply (i : Fin n → α) (x : Fin n)
    (j : Fin (factor i x).fst) :
    (factor i x).snd.val j = i (sort i ((sort i ^ (j : ℕ)) ((sort i).cycleMin x))) := rfl

private def necklaces (i : Fin n → α) : Multiset (Factor α) :=
  (univ.image (sort i).cycleMin).val.map (factor i)

private theorem map_fst_necklaces (i : Fin n → α) :
    (necklaces i).map Sigma.fst = (standardize i).partition.parts := by
  calc
    _ = (sort i).computedCycleType := by
      rw [necklaces, Multiset.map_map, Perm.image_cycleMin, Perm.computedCycleType]
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      rw [comp_apply, factor_fst, Perm.cycleLenOf_eq_minimalPeriod]
      exact ((sort i).sameCycle_cycleMin x).minimalPeriod_eq.symm
    _ = (standardize i).partition.parts := by
      rw [Perm.computedCycleType_eq_fullCycleType, Perm.fullCycleType_def,
        standardize_def, Perm.parts_partition_inv]

-- Group weights on ranks by their cycle minimum. We use indicators of letters and of readings.
private theorem sum_necklaces {M : Type*} [AddCommMonoid M] (i : Fin n → α) (f : Fin n → M)
    (g : (w : Factor α) → Fin w.fst → M)
    (hg : ∀ x j, g (factor i x) j = f ((sort i ^ (j : ℕ)) ((sort i).cycleMin x))) :
    ∑ x, f x = ((necklaces i).map fun w ↦ ∑ j, g w j).sum := by
  rw [← (sort i).sum_image_cycleMin f, necklaces, Multiset.map_map, ← sum_eq_multiset_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [Perm.image_cycleMin] at hx
  have hmin := Perm.cycleMin_eq_self_iff.mpr (mem_filter.mp hx).2
  simp only [comp_apply, hg]
  rw [factor_fst]
  exact congrArg (fun y ↦ ∑ j : Fin (minimalPeriod (sort i) y), f ((sort i ^ (j : ℕ)) y)) hmin.symm

private theorem card_filter_eq_sum_necklaces (i : Fin n → α) (a : α) :
    #{j | i j = a} = ((necklaces i).map fun w ↦ #{j | w.snd.val j = a}).sum := by
  rw [← card_filter_comp_perm i (sort i) a]
  simp only [card_filter]
  exact sum_necklaces i _ _ fun _ _ ↦ by rw [factor_snd_apply]

private theorem ofFn_cyclicFactor_factor (i : Fin n → α) (k : ℕ) (x : Fin n)
    (j : Fin (factor i x).fst) :
    List.ofFn (cyclicFactor (factor i x).snd.val k j) =
      sortReading i k ((sort i ^ (j : ℕ)) ((sort i).cycleMin x)) := by
  rw [sortReading_def]
  apply congrArg List.ofFn
  funext l
  rw [cyclicFactor_apply, factor_snd_apply]
  simp only [factor_fst, Perm.coe_pow, iterate_mod_minimalPeriod_eq,
    Nat.add_comm j.val l.val, iterate_add_apply]

private theorem necklaces_injective : Injective (necklaces (α := α) (n := n)) := by
  intro i i' h
  have he (k : ℕ) : sortReading i k = sortReading i' k := by
    refine (monotone_sortReading i k).eq_of_card_filter_eq (monotone_sortReading i' k) fun v ↦ ?_
    let g := fun (w : Factor α) (j : Fin w.fst) ↦
      if List.ofFn (cyclicFactor w.snd.val k j) = v then 1 else 0
    have count (u : Fin n → α) :
        #{x | sortReading u k x = v} = ((necklaces u).map fun w ↦ ∑ j, g w j).sum := by
      rw [card_filter]
      exact sum_necklaces u _ g fun x j ↦ by simp only [g, ofFn_cyclicFactor_factor]
    rw [count, count, h]
  -- After a common multiple of the cycle lengths the last letter is the original letter.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_pos (α := Perm (Fin n))).ne'
  funext x
  have hreturn (u : Fin n → α) : (sort u ^ (k + 1)) x = x := by
    rw [← hk, pow_card_eq_one, Perm.one_apply]
  rw [← getLast_sortReading_of_pow_apply_eq_self i (hreturn i),
    ← getLast_sortReading_of_pow_apply_eq_self i' (hreturn i')]
  exact List.getLast_congr _ _ (congrFun (he (k + 1)) x)

private def encode (i : Fin n → α) : LyndonMultiset α n :=
  ⟨necklaces i, by
    rw [map_fst_necklaces, Nat.Partition.parts_sum, Fintype.card_fin]⟩

private theorem val_encode (i : Fin n → α) : (encode i).val = necklaces i := rfl

open LyndonMultiset

private theorem card_filter_concatenate_encode (i : Fin n → α) (a : α) :
    #{j | (encode i).concatenate j = a} = #{j | i j = a} := by
  rw [card_filter_concatenate, val_encode, card_filter_eq_sum_necklaces]

private theorem encode_bijective : Bijective (encode (α := α) (n := n)) := by
  have hi : Injective (encode (α := α) (n := n)) := by
    intro i j h
    apply necklaces_injective
    rw [← val_encode, ← val_encode, h]
  have hc := concatenate_injective (α := α) (n := n)
  refine ⟨hi, fun s ↦ ?_⟩
  -- Restrict the composite to the finite rearrangement class of the target concatenation.
  let S := {i : Fin n → α // ∀ a, #{j | i j = a} = #{j | s.concatenate j = a}}
  have : Finite S := by
    -- The quotient equivalence uses classical decidable equality on letters.
    unfold S
    convert Finite.of_equiv _ (quotientFiberSubgroupEquiv s.concatenate) using 1
    congr!
  let F : S → S := fun i ↦ ⟨(encode i.val).concatenate,
    fun a ↦ (card_filter_concatenate_encode i.val a).trans (i.property a)⟩
  have hF : Injective F := fun _ _ h ↦ Subtype.ext (hi (hc (congrArg Subtype.val h)))
  obtain ⟨i, h⟩ := Finite.surjective_of_injective hF ⟨s.concatenate, fun _ ↦ rfl⟩
  exact ⟨i.val, hc (congrArg Subtype.val h)⟩

end Tuple

/-- **The Gessel–Reutenauer bijection.** There exists an equivalence between words of
length `n` and multisets of Lyndon words of total length `n` preserving letter counts and
matching factor lengths with the cycle lengths of the standardization, including fixed points. -/
public theorem TauCeti.exists_equiv_lyndonMultiset (α : Type*) [LinearOrder α] (n : ℕ) :
    ∃ e : (Fin n → α) ≃ LyndonMultiset α n,
      ∀ i, (e i).val.map Sigma.fst = (Tuple.standardize i).partition.parts ∧
        ∀ a : α, #{j | i j = a} = ((e i).val.map fun x ↦ #{j | x.snd.val j = a}).sum := by
  refine ⟨Equiv.ofBijective Tuple.encode Tuple.encode_bijective, fun i ↦ ?_⟩
  rw [Equiv.coe_ofBijective, Tuple.val_encode]
  exact ⟨Tuple.map_fst_necklaces i, Tuple.card_filter_eq_sum_necklaces i⟩

/-- Among words of length `n` over a linearly ordered alphabet `α`, those whose standardization
has cycle lengths `μ` and those whose Chen–Fox–Lyndon factorization has factor lengths `μ`
have the same `Nat.card`. Each fixed point contributes a part of size one, and repeated
lengths retain their multiplicities. An infinite set of words has `Nat.card` zero. -/
public theorem TauCeti.card_partition_standardize_eq_card_isCFLFactorization_map_length
    (α : Type*) [LinearOrder α] (n : ℕ) (μ : Multiset ℕ) :
    Nat.card {i : Fin n → α // (Tuple.standardize i).partition.parts = μ} =
      Nat.card {i : Fin n → α //
        ∃ l, List.IsCFLFactorization (List.ofFn i) l ∧ (l.map List.length : Multiset ℕ) = μ} := by
  obtain ⟨e, he⟩ := exists_equiv_lyndonMultiset α n
  refine Nat.card_congr <|
    (e.trans (Equiv.ofBijective _ LyndonMultiset.concatenate_bijective)).subtypeEquiv fun i ↦ ?_
  simp only [Equiv.trans_apply, Equiv.coe_ofBijective, LyndonMultiset.ofFn_concatenate]
  have hsort := Multiset.isCFLFactorization_sort (e i).isLyndon_of_mem_map
  rw [← (he i).1, ← (e i).coe_map_length_sort]
  refine ⟨fun hμ ↦ ⟨_, hsort, hμ⟩, ?_⟩
  rintro ⟨l, hl, hμ⟩
  rwa [hl.unique hsort] at hμ
