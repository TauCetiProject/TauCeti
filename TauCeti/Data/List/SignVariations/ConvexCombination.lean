/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.UnorderedInterval
public import TauCeti.Data.List.SignVariations.Basic
import Mathlib.Analysis.Convex.Basic
import TauCeti.Data.List.SignVariations.Filling

/-!
# Sign variations of convex combinations of consecutive entries

Inserting between two neighbouring entries `a`, `c` of a list an entry `b` that lies between them
does not change the number of sign variations. Hence a list `d₀, …, dₙ` in which every `dⱼ` lies
between `cⱼ₋₁` and `cⱼ`, with the convention `c₋₁ = cₙ = 0`, has at most as many sign variations as
`c₀, …, cₙ₋₁`: it is a sublist of the list obtained from `c` by inserting all the `dⱼ`.

This applies to convex combinations `dⱼ = ωⱼ cⱼ + (1 - ωⱼ) cⱼ₋₁` with `0 ≤ ωⱼ ≤ 1`. Inserting one
knot into the knot sequence of a spline changes its B-spline coefficients in this way.

## Main results

* `List.signVariations_cons_cons_cons_of_mem_uIcc`: an entry between its two neighbours can be
  deleted without changing the number of sign variations.
* `List.signVariations_le_of_forall₂_mem_uIcc`: the number of sign variations does not increase on
  passing to a list interlacing the given one.
* `List.signVariations_convexCombination_le`: the case of convex combinations of consecutive
  entries.

## References

* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Springer (1993), Chapter 5, proof of
  Theorem 10.1, p. 164.
-/

public section

open Set

namespace List

section Order

variable {R : Type*} [Zero R] [LinearOrder R]

/-- An entry between its two neighbours can be deleted without changing the sign of the first
nonzero entry. -/
theorem firstSign_cons_cons_cons_of_mem_uIcc {a b c : R} (h : b ∈ uIcc a c) (l : List R) :
    firstSign (a :: b :: c :: l) = firstSign (a :: c :: l) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rcases mem_uIcc.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hb' := h₁.lt_of_ne' hb
        simp [hb, (hb'.trans_le h₂).ne', sign_pos hb', sign_pos (hb'.trans_le h₂)]
      · have hb' := h₂.lt_of_ne hb
        simp [hb, (h₁.trans_lt hb').ne, sign_neg hb', sign_neg (h₁.trans_lt hb')]
  · simp [ha]

/-- An entry between its two neighbours can be deleted without changing the number of sign
variations. -/
theorem signVariations_cons_cons_cons_of_mem_uIcc {a b c : R} (h : b ∈ uIcc a c) (l : List R) :
    signVariations (a :: b :: c :: l) = signVariations (a :: c :: l) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [signVariations_cons (a := a)]
  have hsq (s : SignType) : s * s ≠ -1 := by cases s <;> decide
  -- The sign of `b` is that of `a` or that of `c`, and in the second case `c ≠ 0`.
  have hsign : SignType.sign b = SignType.sign a ∨ c ≠ 0 ∧ SignType.sign b = SignType.sign c := by
    rcases hb.lt_or_gt with hb | hb <;> rcases mem_uIcc.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl (by rw [sign_neg hb, sign_neg (h₁.trans_lt hb)])
    · exact .inr ⟨(h₁.trans_lt hb).ne, by rw [sign_neg hb, sign_neg (h₁.trans_lt hb)]⟩
    · exact .inr ⟨(hb.trans_le h₂).ne', by rw [sign_pos hb, sign_pos (hb.trans_le h₂)]⟩
    · exact .inl (by rw [sign_pos hb, sign_pos (hb.trans_le h₂)])
  rw [signVariations_cons, signVariations_cons (a := a), signVariations_cons (a := b),
    firstSign_cons_of_ne_zero _ hb]
  rcases hsign with hs | ⟨hc, hs⟩
  · simp [hs, hsq]
  · simp [hs, hsq, hc]

/-- Entries `m` that interlace `a :: l`, the last one between the last entry and `0`, can be
inserted after `a` without changing the leading sign and the number of sign variations. -/
private theorem exists_sublist_signVariations_eq {l m : List R} {a : R}
    (h : Forall₂ (fun d p ↦ d ∈ uIcc p.1 p.2) m ((a :: l).zip (l ++ [0]))) :
    ∃ M : List R, m <+ M ∧ firstSign (a :: M) = firstSign (a :: l) ∧
      signVariations (a :: M) = signVariations (a :: l) := by
  induction l generalizing a m with
  | nil =>
    refine ⟨m ++ [0], sublist_append_left _ _, ?_⟩
    obtain ⟨d, _, hd, hm, rfl⟩ := forall₂_cons_right_iff.1 h
    obtain rfl := forall₂_nil_right_iff.1 hm
    exact ⟨(firstSign_cons_cons_cons_of_mem_uIcc hd []).trans
        (by by_cases ha : a = 0 <;> simp [ha]),
      (signVariations_cons_cons_cons_of_mem_uIcc hd []).trans (by simp [signVariations_cons])⟩
  | cons c l ih =>
    obtain ⟨d, m, hd, hm, rfl⟩ := forall₂_cons_right_iff.1 h
    obtain ⟨M, hmM, hfirst, hvar⟩ := ih hm
    refine ⟨d :: c :: M, (hmM.cons c).cons_cons d, ?_, ?_⟩
    · rw [firstSign_cons_cons_cons_of_mem_uIcc hd]
      by_cases ha : a = 0 <;> simp [ha, hfirst]
    · rw [signVariations_cons_cons_cons_of_mem_uIcc hd, signVariations_cons, hfirst, hvar,
        ← signVariations_cons]

/-- **Interlacing does not increase the number of sign variations.** If the list `d₀, …, dₙ` is such
that each `dⱼ` lies between `cⱼ₋₁` and `cⱼ`, where `c₋₁ = cₙ = 0`, then it has at most as many sign
variations as `c₀, …, cₙ₋₁`. -/
theorem signVariations_le_of_forall₂_mem_uIcc {l m : List R}
    (h : Forall₂ (fun d p ↦ d ∈ uIcc p.1 p.2) m ((0 :: l).zip (l ++ [0]))) :
    signVariations m ≤ signVariations l := by
  obtain ⟨M, hmM, -, hvar⟩ := exists_sublist_signVariations_eq h
  simpa using hmM.signVariations_le.trans_eq (by simpa using hvar)

end Order

/-- **Convex combinations of consecutive entries do not increase the number of sign variations.**
For `ωⱼ ∈ [0, 1]` the list of the `ωⱼ cⱼ + (1 - ωⱼ) cⱼ₋₁`, `0 ≤ j ≤ n`, with the convention
`c₋₁ = cₙ = 0`, has at most as many sign variations as `c₀, …, cₙ₋₁`. -/
theorem signVariations_convexCombination_le {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (n : ℕ) (c ω : ℕ → R) (hω : ∀ j ≤ n, ω j ∈ Icc (0 : R) 1) :
    (ofFn fun j : Fin (n + 1) ↦
        ω j * (if (j : ℕ) < n then c j else 0) +
          (1 - ω j) * (if (j : ℕ) = 0 then 0 else c (j - 1))).signVariations ≤
      (ofFn fun j : Fin n ↦ c j).signVariations := by
  refine signVariations_le_of_forall₂_mem_uIcc (forall₂_iff_get.2 ⟨by simp, fun j hj _ ↦ ?_⟩)
  have h0 : 0 ≤ ω j := (hω j (by simpa [Nat.lt_succ_iff] using hj)).1
  have h1 : 0 ≤ 1 - ω j := sub_nonneg.2 (hω j (by simpa [Nat.lt_succ_iff] using hj)).2
  have hleft : (0 :: ofFn fun j : Fin n ↦ c j)[j]'(by simpa using hj) =
      if j = 0 then 0 else c (j - 1) := by
    cases j <;> simp
  have hright : ((ofFn fun j : Fin n ↦ c j) ++ [0])[j]'(by simpa using hj) =
      if j < n then c j else 0 := by
    simp [getElem_append]
  rw [get_eq_getElem, get_eq_getElem, getElem_zip, hleft, hright, List.getElem_ofFn]
  exact convex_uIcc (𝕜 := R) _ _ right_mem_uIcc left_mem_uIcc h0 h1 (add_sub_cancel _ _)

end List
