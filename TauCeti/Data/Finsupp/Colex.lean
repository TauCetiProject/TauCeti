/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.WellFoundedSet
import TauCeti.Data.Finsupp.Weight

/-!
# Colexicographic order on finitely supported functions

This file studies the colexicographic order `Colex (α →₀ N)` through the largest index of the
support, when `0 : N` is a bottom element.

## Main declarations

* `Finsupp.max'_lt_or_of_toColex_lt`: a colexicographic comparison of nonzero finitely supported
  functions compares their largest support indices, then the values there, then the remainders
  after erasing them.
* `Finsupp.toColex_lt_toColex_iff_max'`: the equivalence form of `Finsupp.max'_lt_or_of_toColex_lt`
  when the codomain is a partial order with bottom `0`.
* `Finsupp.wellFoundedOn_toColex_gt_of_card_support_le`: when `α` has no infinite ascending chains
  and `s : Set N` has no infinite ascending chains, any set of functions in `α →₀ N` with bounded
  support cardinality and nonzero values in `s` has no infinite strictly increasing colexicographic
  chain.
* `Finsupp.wellFoundedOn_setOf_degree_le_toColex_gt`: specialization to exponents `α →₀ ℕ` of
  bounded degree. The bound on the degree is necessary, since `single a 1, single a 2, …` is
  colexicographically increasing.
-/

public section

namespace Finsupp

variable {α : Type*} [LinearOrder α]

section

variable {N : Type*} [Zero N]

/-- If `toColex x < toColex y` for nonzero `x` and `y`, compare the largest indices `mx`, `my` of
their supports: either `mx < my`, or they agree and then either `x mx < y my`, or these values
also agree and the comparison persists after erasing that index. -/
theorem max'_lt_or_of_toColex_lt [Preorder N] [IsBotZeroClass N]
    {x y : α →₀ N} (hx : x.support.Nonempty) (hy : y.support.Nonempty)
    (h : toColex x < toColex y) :
    x.support.max' hx < y.support.max' hy ∨ x.support.max' hx = y.support.max' hy ∧
      (x (x.support.max' hx) < y (y.support.max' hy) ∨
        x (x.support.max' hx) = y (y.support.max' hy) ∧
          toColex (x.erase (x.support.max' hx)) < toColex (y.erase (y.support.max' hy))) := by
  simp only [Colex.lt_iff, ofColex_toColex] at h
  obtain ⟨i, hi, hlt⟩ := h
  have hiy : i ≤ y.support.max' hy := y.support.le_max' i (mem_support_iff.2 (ne_zero_of_lt hlt))
  rcases lt_trichotomy (x.support.max' hx) (y.support.max' hy) with hm | hm | hm
  · exact Or.inl hm
  · refine Or.inr ⟨hm, ?_⟩
    rw [hm]
    rcases hiy.lt_or_eq with hiy | rfl
    · refine Or.inr ⟨hi _ hiy, ?_⟩
      simp only [Colex.lt_iff, ofColex_toColex]
      refine ⟨i, fun j hj ↦ ?_, by simpa [erase_ne hiy.ne] using hlt⟩
      by_cases hjm : j = y.support.max' hy <;> simp [hjm, hi j hj]
    · exact Or.inl hlt
  · exfalso
    have hym : y (x.support.max' hx) = 0 :=
      notMem_support_iff.1 fun h ↦ (y.support.le_max' _ h).not_gt hm
    exact mem_support_iff.1 (x.support.max'_mem hx) ((hi _ (hiy.trans_lt hm)).trans hym)

/-- Two nonzero finitely supported functions with bottom `0` compare colexicographically according
to the largest indices of their supports, then the values there, then the remainders after erasing
those indices. -/
theorem toColex_lt_toColex_iff_max' [PartialOrder N] [IsBotZeroClass N]
    {x y : α →₀ N} (hx : x.support.Nonempty) (hy : y.support.Nonempty) :
    toColex x < toColex y ↔
      x.support.max' hx < y.support.max' hy ∨ x.support.max' hx = y.support.max' hy ∧
        (x (x.support.max' hx) < y (y.support.max' hy) ∨
          x (x.support.max' hx) = y (y.support.max' hy) ∧
            toColex (x.erase (x.support.max' hx)) < toColex (y.erase (y.support.max' hy))) := by
  refine ⟨max'_lt_or_of_toColex_lt hx hy, ?_⟩
  have hzero {f : α →₀ N} (hf : f.support.Nonempty) {j : α} (hj : f.support.max' hf < j) :
      f j = 0 :=
    notMem_support_iff.1 fun h ↦ (f.support.le_max' _ h).not_gt hj
  rintro (hm | ⟨hm, hval | ⟨hval, herase⟩⟩)
  · simp only [Colex.lt_iff, ofColex_toColex]
    refine ⟨y.support.max' hy, fun j hj ↦ ?_, ?_⟩
    · rw [hzero hx (hm.trans hj), hzero hy hj]
    · rw [hzero hx hm]
      exact pos_iff_ne_zero.2 (mem_support_iff.1 (y.support.max'_mem hy))
  · rw [hm] at hval
    simp only [Colex.lt_iff, ofColex_toColex]
    exact ⟨y.support.max' hy, fun j hj ↦ by rw [hzero hx (hm ▸ hj), hzero hy hj], hval⟩
  · rw [hm] at hval herase
    simp only [Colex.lt_iff, ofColex_toColex] at herase ⊢
    obtain ⟨i, hi, hlt⟩ := herase
    have him : i ≠ y.support.max' hy := by
      rintro rfl
      simp at hlt
    refine ⟨i, fun j hj ↦ ?_, by simpa [erase_ne him] using hlt⟩
    by_cases hjm : j = y.support.max' hy
    · exact hjm ▸ hval
    · simpa [erase_ne hjm] using hi j hj

/-- When `α` has no infinite ascending chains and `s : Set N` has no infinite ascending chains,
any set of functions in `α →₀ N` with support cardinality at most `k` and nonzero values in `s` has
no infinite strictly increasing colexicographic chain. -/
theorem wellFoundedOn_toColex_gt_of_card_support_le [WellFoundedGT α]
    [Preorder N] [IsBotZeroClass N] {S : Set (α →₀ N)} {s : Set N} {k : ℕ}
    (hcard : ∀ a ∈ S, a.support.card ≤ k) (hval : ∀ a ∈ S, ∀ i ∈ a.support, a i ∈ s)
    (hs : s.WellFoundedOn (· > ·)) :
    S.WellFoundedOn (fun a b ↦ toColex b < toColex a) := by
  have hne {a b : α →₀ N} (h : toColex b < toColex a) : a ≠ 0 := by
    rintro rfl
    simp only [Colex.lt_iff, ofColex_toColex, zero_apply] at h
    exact not_lt_zero h.choose_spec.2
  induction k generalizing S with
  | zero =>
    refine ⟨fun y ↦ ⟨y, fun x hxy ↦ ?_⟩⟩
    have hx0 : x.val = 0 := by
      simpa [Nat.le_zero, Finset.card_eq_zero, support_eq_empty] using hcard x.val x.property
    exact (hne hxy hx0).elim
  | succ k ih =>
    let S' := {a : α →₀ N | a.support.card ≤ k ∧ ∀ i ∈ a.support, a i ∈ s}
    have ih' : S'.WellFoundedOn (fun a b ↦ toColex b < toColex a) :=
      ih (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    let F : {x : S // x.val ≠ 0} → α × s × S' := fun x ↦
      let hx := support_nonempty_iff.2 x.property
      let m := x.val.val.support.max' hx
      have hm := x.val.val.support.max'_mem hx
      (m, ⟨x.val.val m, hval x.val.val x.val.property m hm⟩,
        ⟨x.val.val.erase m, by
          have hcard' : (x.val.val.erase m).support.card = x.val.val.support.card - 1 := by
            rw [support_erase, Finset.card_erase_of_mem hm]
          exact ⟨by have := hcard x.val.val x.val.property; omega, fun i hi ↦ by
            rw [support_erase, Finset.mem_erase] at hi
            rw [erase_ne hi.1]
            exact hval x.val.val x.val.property i hi.2⟩⟩)
    have hwf := InvImage.wf F ((wellFounded_gt (α := α)).prod_lex (hs.prod_lex ih'))
    have hacc (y : {x : S // x.val ≠ 0}) :
        Acc (fun a b : S ↦ toColex b.val < toColex a.val) y.val := by
      induction y using hwf.induction with
      | _ y ihy =>
        refine ⟨_, fun x hxy ↦ ihy ⟨x, hne hxy⟩ ?_⟩
        rcases max'_lt_or_of_toColex_lt (support_nonempty_iff.2 y.property)
            (support_nonempty_iff.2 (hne hxy)) hxy with hm | ⟨hm, hv | ⟨hv, herase⟩⟩
        · exact Prod.lex_iff.2 (Or.inl hm)
        · exact Prod.lex_iff.2 (Or.inr ⟨hm.symm, Prod.lex_iff.2 (Or.inl hv)⟩)
        · exact Prod.lex_iff.2
            (Or.inr ⟨hm.symm, Prod.lex_iff.2 (Or.inr ⟨Subtype.ext hv.symm, herase⟩)⟩)
    exact ⟨fun y ↦ ⟨_, fun x hxy ↦ hacc ⟨x, hne hxy⟩⟩⟩

end

/-- When `α` has no infinite ascending chains, the colexicographic order on exponents of degree
at most `n` has no infinite ascending chains either. -/
theorem wellFoundedOn_setOf_degree_le_toColex_gt [WellFoundedGT α] (n : ℕ) :
    {a : α →₀ ℕ | a.degree ≤ n}.WellFoundedOn (fun a b ↦ toColex b < toColex a) :=
  wellFoundedOn_toColex_gt_of_card_support_le
    (fun a ha ↦ (card_support_le_degree a).trans ha)
    (fun a ha i _ ↦ (le_degree i a).trans ha)
    (Set.finite_Iic n).wellFoundedOn

end Finsupp

end
