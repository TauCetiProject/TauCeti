/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.CFLFactorization
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.Data.Fin.Tuple.Standardize
public import TauCeti.GroupTheory.Perm.ComputedCycleType
import TauCeti.Combinatorics.Words.CyclicFactor
import TauCeti.Data.Multiset.Sort
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.Order.Monotone.FiberCard

/-!
# The Gessel–Reutenauer bijection

`TauCeti.exists_equiv_lyndonMultiset` matches words with multisets of Lyndon words.
It preserves letter counts and takes the cycle lengths of the standardization, including
fixed points, to the lengths of the Lyndon words.

We follow `Tuple.sort`, the inverse of `Tuple.standardize`, starting just after the least
index of each cycle. Stability makes the result a Lyndon word
(`Tuple.isLyndon_ofFn_sort_pow_of_isCycleMin`). The cyclic readings of any fixed length
are in lexicographic order by starting rank (`Tuple.monotone_sortReading`). At a positive
common multiple of the cycle lengths, their last letters recover the original word in order.

Concatenating the Lyndon words in nonincreasing order is injective by Chen–Fox–Lyndon
uniqueness (`TauCeti.LyndonMultiset.concatenate_injective`). The composite therefore permutes
each finite class of rearrangements, giving surjectivity even for an infinite alphabet.

## References

* J. Fulman, *The combinatorics of biased riffle shuffles*, §3, arXiv:math/9712240v1.
-/

noncomputable section

open Equiv Function Finset TauCeti

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Reading a cycle of the stable sort just after its least index gives a Lyndon word. -/
public theorem isLyndon_ofFn_sort_pow_of_isCycleMin (i : Fin n → α) {x : Fin n}
    (hx : (sort i).IsCycleMin x) :
    (List.ofFn fun j : Fin (minimalPeriod (sort i) x) ↦
      i (sort i ((sort i ^ (j : ℕ)) x))).IsLyndon := by
  let d := minimalPeriod (sort i) x
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts ((sort i).injective.mem_periodicPts x)
  refine List.isLyndon_iff.mpr ⟨mt List.ofFn_eq_nil_iff.mp hd.ne', ?_⟩
  intro k hk hkd
  rw [List.length_ofFn] at hkd
  have hlt : x < (sort i ^ k) x :=
    (hx _ (Perm.SameCycle.refl _ _).pow_right).lt_of_ne
      (Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod hk.ne' hkd).symm
  rw [← sortReading_def, drop_sortReading]
  refine (sortReading_lt_or_prefix i (d - k) d hlt).resolve_right fun ⟨_, h⟩ ↦ ?_
  -- A tie would take the first rank strictly below the minimum when the second returns.
  rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkd.le,
    Perm.coe_pow _ (minimalPeriod (sort i) x), iterate_minimalPeriod] at h
  exact (hx _ (Perm.SameCycle.refl _ _).pow_right).not_gt h

private abbrev Factor (α : Type*) [LinearOrder α] :=
  Σ d, {w : Fin d → α // (List.ofFn w).IsLyndon}

private def factor (i : Fin n → α) (x : Fin n) : Factor α :=
  let y := (sort i).cycleMin x
  ⟨minimalPeriod (sort i) y, fun j ↦ i (sort i ((sort i ^ (j : ℕ)) y)),
    isLyndon_ofFn_sort_pow_of_isCycleMin i ((sort i).isCycleMin_cycleMin x)⟩

private def necklaces (i : Fin n → α) : Multiset (Factor α) :=
  (univ.image (sort i).cycleMin).val.map (factor i)

private theorem map_fst_necklaces (i : Fin n → α) :
    (necklaces i).map Sigma.fst = (standardize i).partition.parts := by
  rw [necklaces, Multiset.map_map, Perm.image_cycleMin, standardize_def,
    Perm.parts_partition_inv, ← Perm.fullCycleType_def, ← Perm.computedCycleType_eq_fullCycleType,
    Perm.computedCycleType]
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  rw [Perm.cycleLenOf_eq_minimalPeriod]
  exact ((sort i).sameCycle_cycleMin x).minimalPeriod_eq.symm

-- Group weights on ranks by their cycle minimum. We use indicators of letters and of readings.
private theorem sum_necklaces {M : Type*} [AddCommMonoid M] (i : Fin n → α) (f : Fin n → M)
    (g : (w : Factor α) → Fin w.fst → M)
    (hg : ∀ x j, g (factor i x) j = f ((sort i ^ (j : ℕ)) ((sort i).cycleMin x))) :
    ∑ x, f x = ((necklaces i).map fun w ↦ ∑ j, g w j).sum := by
  rw [necklaces, Multiset.map_map, ← sum_eq_multiset_sum]
  refine (sum_image' f fun x _ ↦ ?_).symm
  simp only [comp_apply, hg, Perm.cycleMin_cycleMin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f ((sort i ^ k) ((sort i).cycleMin x)))]
  dsimp only [factor]
  rw [Perm.cycleMin_cycleMin, Perm.sum_range_minimalPeriod]
  congr 1
  ext y
  simp only [mem_filter, ← Perm.cycleMin_eq_cycleMin_iff, Perm.cycleMin_cycleMin, eq_comm]

private theorem card_filter_eq_sum_necklaces (i : Fin n → α) (a : α) :
    #{j | i j = a} = ((necklaces i).map fun w ↦ #{j | w.snd.val j = a}).sum := by
  rw [← card_filter_comp_perm i (sort i) a]
  simp only [card_filter]
  exact sum_necklaces i _ _ fun _ _ ↦ rfl

private theorem ofFn_cyclicFactor_factor (i : Fin n → α) (k : ℕ) (x : Fin n)
    (j : Fin (factor i x).fst) :
    List.ofFn (cyclicFactor (factor i x).snd.val k j) =
      sortReading i k ((sort i ^ (j : ℕ)) ((sort i).cycleMin x)) := by
  rw [sortReading_def]
  apply congrArg List.ofFn
  funext l
  rw [cyclicFactor_apply]
  simp only [factor, Perm.coe_pow, iterate_mod_minimalPeriod_eq,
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
  have ht := congrFun (he (k + 1)) x
  rw [sortReading_def, sortReading_def, List.ofFn_inj] at ht
  have hl := congrFun ht (Fin.last k)
  simpa only [Fin.val_last, ← Perm.mul_apply, ← pow_succ', ← hk, pow_card_eq_one,
    Perm.one_apply] using hl

private def encode (i : Fin n → α) : LyndonMultiset α n :=
  ⟨necklaces i, by
    rw [map_fst_necklaces, Nat.Partition.parts_sum, Fintype.card_fin]⟩

open LyndonMultiset

private theorem perm_concatenate_encode (i : Fin n → α) :
    (List.ofFn (concatenate (encode i))).Perm (List.ofFn i) := by
  rw [ofFn_concatenate, List.perm_iff_count]
  intro a
  simp only [List.count_flatten, Multiset.sortLyndon_def, Multiset.sum_map_sort, Multiset.map_map,
    comp_def, List.count_ofFn, encode, card_filter_eq_sum_necklaces i a]

private theorem encode_bijective : Bijective (encode (α := α) (n := n)) := by
  have hi : Injective (encode (α := α) (n := n)) :=
    fun _ _ h ↦ necklaces_injective (congrArg Subtype.val h)
  have hc := concatenate_injective (α := α) (n := n)
  refine ⟨hi, fun s ↦ ?_⟩
  -- The composite injects the finite set of rearrangements of the concatenation into itself.
  let v := List.ofFn (concatenate s)
  let S : Set (Fin n → α) := List.ofFn ⁻¹' {l | l ∈ v.permutations}
  have hS : S.Finite := v.permutations.finite_toSet.preimage List.ofFn_injective.injOn
  have hm : Set.MapsTo (concatenate ∘ encode) S S := by
    intro i hi
    exact List.mem_permutations.mpr ((perm_concatenate_encode i).trans
      (List.mem_permutations.mp hi))
  have hb := (hS.injOn_iff_bijOn_of_mapsTo hm).mp (hc.comp hi).injOn
  obtain ⟨i, _, h⟩ := hb.surjOn (a := concatenate s) (List.mem_permutations.mpr (.refl v))
  exact ⟨i, hc h⟩

end Tuple

/-- **The Gessel–Reutenauer bijection.** Words of length `n` correspond to multisets of
Lyndon words of total length `n`. Their lengths are the cycle lengths of the standardization,
including fixed points, and the correspondence preserves the multiplicity of every letter. -/
public theorem TauCeti.exists_equiv_lyndonMultiset (α : Type*) [LinearOrder α] (n : ℕ) :
    ∃ e : (Fin n → α) ≃ LyndonMultiset α n,
      ∀ i, (e i).val.map Sigma.fst = (Tuple.standardize i).partition.parts ∧
        ∀ a : α, #{j | i j = a} = ((e i).val.map fun x ↦ #{j | x.snd.val j = a}).sum :=
  ⟨Equiv.ofBijective Tuple.encode Tuple.encode_bijective, fun i ↦
    ⟨Tuple.map_fst_necklaces i, Tuple.card_filter_eq_sum_necklaces i⟩⟩
