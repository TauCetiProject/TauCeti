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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.List.PrefixCount

/-!
# Prefix codes and the converse of Kraft's inequality

A prefix code is a family of words `c : ι → List α` that is injective and whose set of codewords
is prefix-free in the sense of `InformationTheory.IsPrefixFree`. Kraft's inequality
(`InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`) says that the
lengths of the words of a prefix code over an alphabet with `D` letters satisfy
`∑ i, (1 / D) ^ (c i).length ≤ 1`. This file proves the converse: lengths `ℓ : ι → ℕ` on a finite
type with `∑ i, (1 / D) ^ ℓ i ≤ 1` are the lengths of a prefix code.

## Main definitions

* `TauCeti.IsPrefixCode c`: the family of words `c` is injective and its set of codewords is
  prefix-free.

## Main statements

* `TauCeti.isPrefixCode_iff`: `c` is a prefix code exactly when `c i <+: c j` implies `i = j`.
* `TauCeti.IsPrefixCode.comp`: a prefix code composed with an injective map of indices is a
  prefix code.
* `TauCeti.exists_length_eq_forall_not_prefix_of_sum_lt_one`: if a finite set of words has Kraft
  sum less than `1`, then for each `m` some word of length `m` has no prefix in the set.
* `TauCeti.exists_isPrefixCode_length_eq`: the converse of Kraft's inequality.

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
theorem isPrefixCode_iff {c : ι → List α} : IsPrefixCode c ↔ ∀ i j, c i <+: c j → i = j := by
  rw [isPrefixCode_def]
  refine ⟨fun hc i j hij ↦ hc.1 (hc.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij), fun h ↦ ⟨?_, ?_⟩⟩
  · exact fun i j hij ↦ h i j (by simp [hij])
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [h i j hij]

/-- The words of a prefix code are pairwise distinct. -/
theorem IsPrefixCode.injective {c : ι → List α} (hc : IsPrefixCode c) : Function.Injective c :=
  (isPrefixCode_def.1 hc).1

/-- The set of words of a prefix code is prefix-free. -/
theorem IsPrefixCode.isPrefixFree {c : ι → List α} (hc : IsPrefixCode c) :
    IsPrefixFree (Set.range c) :=
  (isPrefixCode_def.1 hc).2

/-- A family of words on an index type with at most one element is a prefix code. -/
theorem isPrefixCode_of_subsingleton [Subsingleton ι] (c : ι → List α) : IsPrefixCode c :=
  isPrefixCode_iff.2 fun _ _ _ ↦ Subsingleton.elim _ _

/-- The restriction of a prefix code along an injective map of indices is a prefix code. -/
theorem IsPrefixCode.comp {κ : Type*} {c : ι → List α} (hc : IsPrefixCode c) {f : κ → ι}
    (hf : Function.Injective f) : IsPrefixCode (c ∘ f) :=
  isPrefixCode_iff.2 fun _ _ hij ↦ hf (isPrefixCode_iff.1 hc _ _ hij)

variable [Fintype α] [Nonempty α]

/-- Let `D` be the number of letters of `α`. If a finite set `S` of words satisfies
`∑ u ∈ S, (1 / D) ^ u.length < 1`, then for each `m` some word of length `m` has no prefix
in `S`. -/
theorem exists_length_eq_forall_not_prefix_of_sum_lt_one {S : Finset (List α)}
    (h : ∑ u ∈ S, (1 / (Fintype.card α : ℝ)) ^ u.length < 1) (m : ℕ) :
    ∃ w : List α, w.length = m ∧ ∀ u ∈ S, ¬u <+: w := by
  classical
  have hD : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Only the words of length at most `m` can be prefixes of a word of length `m`, and for
  -- them `D ^ (m - |u|) = D ^ m * (1 / D) ^ |u|`.
  have key : ((∑ u ∈ S.filter (·.length ≤ m), Fintype.card α ^ (m - u.length) : ℕ) : ℝ) =
      (Fintype.card α : ℝ) ^ m *
        ∑ u ∈ S.filter (·.length ≤ m), (1 / (Fintype.card α : ℝ)) ^ u.length := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun u hu ↦ by
      rw [pow_sub₀ _ hD (mem_filter.1 hu).2, one_div_pow, one_div]
  have hfilter : ∑ u ∈ S.filter (·.length ≤ m), (1 / (Fintype.card α : ℝ)) ^ u.length < 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans_lt h
  have hlt : ((∑ u ∈ S.filter (·.length ≤ m), Fintype.card α ^ (m - u.length) : ℕ) : ℝ) <
      (Fintype.card α ^ m : ℕ) := by
    rw [key, Nat.cast_pow]
    exact mul_lt_of_lt_one_right (by positivity) hfilter
  obtain ⟨w, hw, hwS⟩ :=
    List.exists_length_eq_forall_not_prefix_of_sum_lt_card_pow (by exact_mod_cast hlt)
  exact ⟨w, hw, fun u hu hpre ↦ hwS u (mem_filter.2 ⟨hu, hpre.length_le.trans_eq hw⟩) hpre⟩

/-- Lengths on a finite set `s` of indices with Kraft sum at most `1` are the lengths of words
`c i`, `i ∈ s`, such that `c i` is a prefix of `c j` only for `i = j`. -/
private theorem exists_length_eq_forall_prefix_imp_eq (ℓ : ι → ℕ) (s : Finset ι) :
    ∑ i ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ i ≤ 1 →
      ∃ c : ι → List α, (∀ i ∈ s, (c i).length = ℓ i) ∧
        ∀ i ∈ s, ∀ j ∈ s, c i <+: c j → i = j := by
  classical
  induction s using Finset.induction_on_max_value ℓ with
  | empty => exact fun _ ↦ ⟨fun _ ↦ [], by simp, by simp⟩
  | insert a s has hmax ih =>
    intro hs
    rw [sum_insert has] at hs
    have hpos : 0 < (1 / (Fintype.card α : ℝ)) ^ ℓ a := by positivity
    obtain ⟨c, hlen, hpre⟩ := ih (by linarith)
    have hinj : Set.InjOn c s := fun i hi j hj hij ↦ hpre i hi j hj (by simp [hij])
    have hsum : ∑ i ∈ s, (1 / (Fintype.card α : ℝ)) ^ (c i).length =
        ∑ i ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ i :=
      sum_congr rfl fun i hi ↦ by rw [hlen i hi]
    -- A new word `w` of the greatest length `ℓ a` with no prefix among the old words.
    obtain ⟨w, hw, hwc⟩ := exists_length_eq_forall_not_prefix_of_sum_lt_one (S := s.image c)
      (by rw [sum_image hinj, hsum]; linarith) (ℓ a)
    have hc : ∀ k ∈ s, Function.update c a w k = c k :=
      fun k hk ↦ Function.update_of_ne (ne_of_mem_of_not_mem hk has) _ _
    refine ⟨Function.update c a w, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · rcases mem_insert.1 hi with rfl | hi'
      · rwa [Function.update_self]
      · rw [hc i hi', hlen i hi']
    rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hj with rfl | hj'
    · rfl
    · -- `w` is a prefix of the shorter or equal word `c j`, so `c j` is a prefix of `w`.
      rw [Function.update_self, hc j hj'] at hij
      refine absurd (List.prefix_of_prefix_length_le (List.prefix_refl (c j)) hij ?_)
        (hwc _ (mem_image_of_mem c hj'))
      rw [hw, hlen j hj']
      exact hmax j hj'
    · rw [hc i hi', Function.update_self] at hij
      exact absurd hij (hwc _ (mem_image_of_mem c hi'))
    · rw [hc i hi', hc j hj'] at hij
      exact hpre i hi' j hj' hij

/-- **The converse of Kraft's inequality.** Let `D` be the number of letters of the nonempty
finite alphabet `α`. Lengths `ℓ : ι → ℕ` on a finite type with `∑ i, (1 / D) ^ ℓ i ≤ 1` are the
lengths of a prefix code `c : ι → List α`. -/
theorem exists_isPrefixCode_length_eq [Fintype ι] (ℓ : ι → ℕ)
    (h : ∑ i, (1 / (Fintype.card α : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : ι → List α, IsPrefixCode c ∧ ∀ i, (c i).length = ℓ i := by
  obtain ⟨c, hlen, hpre⟩ := exists_length_eq_forall_prefix_imp_eq ℓ univ h
  exact ⟨c, isPrefixCode_iff.2 fun i j ↦ hpre i (mem_univ i) j (mem_univ j),
    fun i ↦ hlen i (mem_univ i)⟩

end TauCeti
