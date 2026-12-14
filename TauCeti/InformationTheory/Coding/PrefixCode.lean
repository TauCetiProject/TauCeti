/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.Positivity
import TauCeti.Data.List.PrefixCount
import TauCeti.Logic.Function.Update

/-!
# Prefix codes and the converse of Kraft's inequality

A prefix code is a family of words `c : ι → List α` that is injective and whose set of codewords
is prefix-free in the sense of `InformationTheory.IsPrefixFree`. Let `α` be a nonempty finite
alphabet with `D` letters and let `ι` be a finite type. Kraft's inequality
(`InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`) is a statement about
a finite prefix-free set of words. Since a prefix code `c` is injective, the sum over the finite
set of codewords is the sum over the indices, so `∑ i, (1 / D) ^ (c i).length ≤ 1`
(`TauCeti.IsPrefixCode.sum_one_div_card_pow_length_le_one`). This file also proves the converse:
lengths `ℓ : ι → ℕ` with `∑ i, (1 / D) ^ ℓ i ≤ 1` are the lengths of a prefix code over `α`.

## Main definitions

* `TauCeti.IsPrefixCode c`: the family of words `c` is injective and its set of codewords is
  prefix-free.

## Main statements

* `TauCeti.isPrefixCode_iff`: `c` is a prefix code exactly when `c i <+: c j` implies `i = j`.
* `TauCeti.IsPrefixCode.comp`: a prefix code composed with an injective map of indices is a
  prefix code.
* `TauCeti.IsPrefixCode.sum_one_div_card_pow_length_le_one`: Kraft's inequality for a prefix code
  on a finite index type over a finite alphabet.
* `TauCeti.exists_length_eq_forall_not_prefix_of_sum_lt_one`: over a nonempty finite alphabet, if
  the words of length at most `m` in a finite set have Kraft sum less than `1`, then some word of
  length `m` has no prefix in the set.
* `TauCeti.exists_isPrefixCode_length_eq`: the converse of Kraft's inequality over a nonempty
  finite alphabet.
* `TauCeti.exists_isPrefixCode_length_eq_of_isUniquelyDecodable`: replace a uniquely decodable
  code by a prefix code preserving every length.

## Implementation notes

The proof of the converse gives the codewords in order of increasing length, as the cited proofs
do. In place of the base-`D` digits of the partial Kraft sums, it counts words: the words of
length `m` with a prefix among the earlier codewords are fewer than all `D ^ m` words of length
`m` (`TauCeti.exists_length_eq_forall_not_prefix_of_sum_lt_card_pow`), so one of the other words
is the next codeword.

## References

* Robert G. Gallager, *Principles of Digital Communication I*, course notes for MIT 6.450,
  Fall 2006, Chapter 2, Coding for discrete sources, MIT OpenCourseWare; Theorem 2.3.1, p. 22,
  states the converse of Kraft's inequality for `D = 2`.
* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024; Theorem 10.9, part 2, pp. 207-208, states it for `D = 2` and
  countable alphabets.
-/

public section

open Finset InformationTheory

namespace TauCeti

variable {ι α : Type*}

/-- A prefix code: a family of words `c : ι → List α` that is injective and whose set of
codewords is prefix-free. -/
def IsPrefixCode (c : ι → List α) : Prop :=
  Function.Injective c ∧ IsPrefixFree (Set.range c)

/-- The defining property of a prefix code. -/
theorem isPrefixCode_def {c : ι → List α} :
    IsPrefixCode c ↔ Function.Injective c ∧ IsPrefixFree (Set.range c) :=
  Iff.rfl

/-- A family of words is a prefix code exactly when `c i` is a prefix of `c j` only for
`i = j`. -/
@[grind =]
theorem isPrefixCode_iff {c : ι → List α} : IsPrefixCode c ↔ ∀ i j, c i <+: c j → i = j := by
  simp only [isPrefixCode_def, IsPrefixFree, Set.forall_mem_range]
  refine ⟨fun hc i j hij ↦ hc.1 (hc.2 i j hij), fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · exact h i j (hij ▸ List.prefix_refl (c i))
  · rw [h i j hij]

/-- The words of a prefix code are pairwise distinct. -/
theorem IsPrefixCode.injective {c : ι → List α} (hc : IsPrefixCode c) : Function.Injective c :=
  (isPrefixCode_def.1 hc).1

/-- The set of words of a prefix code is prefix-free. -/
theorem IsPrefixCode.isPrefixFree {c : ι → List α} (hc : IsPrefixCode c) :
    IsPrefixFree (Set.range c) :=
  (isPrefixCode_def.1 hc).2

/-- A family of words on an index type with at most one element is a prefix code. -/
@[simp]
theorem isPrefixCode_of_subsingleton [Subsingleton ι] (c : ι → List α) : IsPrefixCode c :=
  isPrefixCode_iff.2 fun _ _ _ ↦ Subsingleton.elim _ _

/-- The restriction of a prefix code along an injective map of indices is a prefix code. -/
theorem IsPrefixCode.comp {κ : Type*} {c : ι → List α} (hc : IsPrefixCode c) {f : κ → ι}
    (hf : Function.Injective f) : IsPrefixCode (c ∘ f) :=
  isPrefixCode_iff.2 fun _ _ hij ↦ hf (isPrefixCode_iff.1 hc _ _ hij)

/-- **Kraft's inequality** for a prefix code `c : ι → List α` on a finite index type. Let `D` be
the number of letters of the finite alphabet `α`. Then `∑ i, (1 / D) ^ (c i).length ≤ 1`. -/
theorem IsPrefixCode.sum_one_div_card_pow_length_le_one [Fintype α] [Fintype ι]
    {c : ι → List α} (hc : IsPrefixCode c) :
    ∑ i, (1 / (Fintype.card α : ℝ)) ^ (c i).length ≤ 1 := by
  classical
  cases isEmpty_or_nonempty α with
  | inl _ =>
    -- Over an empty alphabet each word is `[]`, so the injective `c` has at most one index.
    have hnil (w : List α) : w = [] := match w with
      | [] => rfl
      | a :: _ => isEmptyElim a
    have : Subsingleton ι := ⟨fun i j ↦ hc.injective (by rw [hnil (c i), hnil (c j)])⟩
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    rw [Fintype.sum_subsingleton _ i]
    exact pow_le_one₀ (by positivity) (by simp)
  | inr _ =>
    rw [← sum_image (f := fun w : List α ↦ (1 / (Fintype.card α : ℝ)) ^ w.length)
      hc.injective.injOn]
    refine IsPrefixFree.finsetSum_one_div_card_pow_length_le_one ?_
    rw [coe_image, coe_univ, Set.image_univ]
    exact hc.isPrefixFree

section Converse

variable [Fintype α] [Nonempty α]

/-- Let `D` be the number of letters of the nonempty finite alphabet `α`. If the words of length
at most `m` of a finite set `S` satisfy `∑ u ∈ S with u.length ≤ m, (1 / D) ^ u.length < 1`, then
some word of length `m` has no prefix in `S`. -/
theorem exists_length_eq_forall_not_prefix_of_sum_lt_one {S : Finset (List α)} (m : ℕ)
    (h : ∑ u ∈ S with u.length ≤ m, (1 / (Fintype.card α : ℝ)) ^ u.length < 1) :
    ∃ w : List α, w.length = m ∧ ∀ u ∈ S, ¬u <+: w := by
  have hD : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- For a word `u` of length at most `m`, `D ^ (m - |u|) = D ^ m * (1 / D) ^ |u|`.
  have key : ((∑ u ∈ S with u.length ≤ m, Fintype.card α ^ (m - u.length) : ℕ) : ℝ) =
      (Fintype.card α : ℝ) ^ m *
        ∑ u ∈ S with u.length ≤ m, (1 / (Fintype.card α : ℝ)) ^ u.length := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun u hu ↦ by
      rw [pow_sub₀ _ hD (mem_filter.1 hu).2, one_div_pow, one_div]
  have hlt : ((∑ u ∈ S with u.length ≤ m, Fintype.card α ^ (m - u.length) : ℕ) : ℝ) <
      (Fintype.card α ^ m : ℕ) := by
    rw [key, Nat.cast_pow]
    exact mul_lt_of_lt_one_right (by positivity) h
  exact exists_length_eq_forall_not_prefix_of_sum_lt_card_pow (by exact_mod_cast hlt)

/-- Let `D` be the number of letters of the nonempty finite alphabet `α`. Lengths on a finite set
`s` of indices with Kraft sum at most `1` are the lengths of words `c i`, `i ∈ s`, such that no
`c i` is a prefix of an other `c j`. -/
private theorem exists_length_eq_pairwise_not_prefix (ℓ : ι → ℕ) (s : Finset ι) :
    ∑ i ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ i ≤ 1 →
      ∃ c : ι → List α, (∀ i ∈ s, (c i).length = ℓ i) ∧
        (s : Set ι).Pairwise fun i j ↦ ¬c i <+: c j := by
  classical
  induction s using Finset.induction_on_max_value ℓ with
  | empty => exact fun _ ↦ ⟨fun _ ↦ [], by simp, by simp⟩
  | insert a s has hmax ih =>
    intro hs
    rw [sum_insert has] at hs
    have hpos : 0 < (1 / (Fintype.card α : ℝ)) ^ ℓ a := by positivity
    obtain ⟨c, hlen, hpre⟩ := ih (by linarith)
    have hinj : Set.InjOn c s := fun i hi j hj hij ↦
      by_contra fun hne ↦ hpre hi hj hne (hij ▸ List.prefix_refl (c i))
    have hsum :
        ∑ u ∈ s.image c with u.length ≤ ℓ a, (1 / (Fintype.card α : ℝ)) ^ u.length < 1 := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ ?_).trans_lt ?_
      · positivity
      rw [sum_image hinj, sum_congr rfl fun i hi ↦ by rw [hlen i hi]]
      linarith
    -- A new word `w` of the greatest length `ℓ a` with no prefix among the old words.
    obtain ⟨w, hw, hwc⟩ := exists_length_eq_forall_not_prefix_of_sum_lt_one (ℓ a) hsum
    have has' : a ∉ (s : Set ι) := mem_coe.not.2 has
    have hc : Set.EqOn (Function.update c a w) c s := (Set.eqOn_update_of_notMem has' w).symm
    refine ⟨Function.update c a w, (forall_mem_insert _ _ _).2
      ⟨by rwa [Function.update_self], fun i hi ↦ by rw [hc (mem_coe.2 hi), hlen i hi]⟩, ?_⟩
    rw [coe_insert, Set.pairwise_insert_of_notMem has']
    refine ⟨fun i hi j hj hij ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only
      rw [hc hi, hc hj]
      exact hpre hi hj hij
    have hj' := mem_coe.1 hj
    rw [hc hj, Function.update_self]
    -- If `w` is a prefix of the shorter or equal word `c j`, then `c j` is a prefix of `w`.
    refine ⟨fun hwj ↦ hwc _ (mem_image_of_mem c hj') (List.prefix_of_prefix_length_le
      (List.prefix_refl (c j)) hwj ?_), hwc _ (mem_image_of_mem c hj')⟩
    rw [hw, hlen j hj']
    exact hmax j hj'

/-- **The converse of Kraft's inequality.** Let `D` be the number of letters of the nonempty
finite alphabet `α`. Lengths `ℓ : ι → ℕ` on a finite type with `∑ i, (1 / D) ^ ℓ i ≤ 1` are the
lengths of a prefix code `c : ι → List α`. -/
theorem exists_isPrefixCode_length_eq [Fintype ι] (ℓ : ι → ℕ)
    (h : ∑ i, (1 / (Fintype.card α : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : ι → List α, IsPrefixCode c ∧ ∀ i, (c i).length = ℓ i := by
  obtain ⟨c, hlen, hpre⟩ := exists_length_eq_pairwise_not_prefix ℓ univ h
  refine ⟨c, isPrefixCode_iff.2 fun i j hij ↦ ?_, fun i ↦ hlen i (mem_univ i)⟩
  by_contra hne
  exact hpre (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) hne hij

end Converse

/-- Every uniquely decodable code on a finite source admits a prefix code over the same
alphabet with exactly the same length for each source symbol. -/
theorem exists_isPrefixCode_length_eq_of_isUniquelyDecodable [Finite ι]
    {c : ι → List α} (hc : Function.Injective c) (hd : IsUniquelyDecodable (Set.range c)) :
    ∃ d : ι → List α, IsPrefixCode d ∧ ∀ i, (d i).length = (c i).length := by
  classical
  let := Fintype.ofFinite ι
  have hpos (i : ι) : (c i).length ≠ 0 :=
    fun h ↦ hd.epsilon_notMem ⟨i, List.length_eq_zero_iff.mp h⟩
  rcases isEmpty_or_nonempty α with h | h
  · have : IsEmpty ι := ⟨fun i ↦ isEmptyElim ((c i).head (fun e ↦ hd.epsilon_notMem ⟨i, e⟩))⟩
    exact ⟨c, isPrefixCode_of_subsingleton c, fun _ ↦ rfl⟩
  rcases finite_or_infinite α with hα | hα
  · let := Fintype.ofFinite α
    apply exists_isPrefixCode_length_eq
    rw [← sum_image (f := fun w : List α ↦ (1 / (Fintype.card α : ℝ)) ^ w.length) hc.injOn]
    apply IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one
    rwa [coe_image, coe_univ, Set.image_univ]
  · -- With infinitely many letters, give every source symbol a distinct first letter.
    let e := (Fintype.equivFin ι).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding α))
    refine ⟨fun i ↦ e i :: List.replicate ((c i).length - 1) (e i), isPrefixCode_iff.mpr
      (fun i j hij ↦ e.injective (List.cons_prefix_cons.mp hij).1), fun i ↦ ?_⟩
    simp only [List.length_cons, List.length_replicate]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hpos i))

end TauCeti
