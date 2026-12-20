/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.WithBot

/-!
# The invariant order

The resolution invariant of Abramovich, Temkin and Włodarczyk attaches to an ideal on a smooth
variety in characteristic zero, at a point, a finite sequence of rational numbers
`(a₁, …, a_k)`. The weighted resolution algorithm blows up the locus where this invariant is
largest, and termination is the statement that the largest invariant drops. The comparison used
throughout is the *invariant order* of this file: `s < t` when `sᵢ < tᵢ` at the first index where
they differ, or when `t` is a proper initial segment of `s`. Equivalently, append `+∞` to both
sequences and compare lexicographically. A proper initial segment is therefore *larger*, the
reverse of the lexicographic order of Mathlib on lists, and the empty sequence, the invariant of
the zero ideal, is the largest invariant, while `(0)` is the invariant of the unit ideal. On
sequences of natural numbers this is the Kleene–Brouwer order `Descriptive.KBLT`.

## Main definitions

* `TauCeti.WeightedResolution.Invariant`: finite sequences of rational numbers with the invariant
  order, a linear order with largest element `Invariant.ofList []`.
* The action of `ℚ` on invariants by rescaling every entry (`Invariant.smul_def`).

## Main results

* `Invariant.ofList_cons_lt_ofList_cons_iff`: sequences with a first entry compare first by that
  entry and then by their tails.
* `Invariant.ofList_cons_lt_ofList_singleton`: `(a, s) < (a)` for every nonempty `s`.
* `Invariant.smul_lt_smul_iff`: rescaling by a positive rational preserves the invariant order.
* `Invariant.ofList_singleton_zero_lt_ofList_cons`: `(0) < s` whenever the first entry of `s` is
  positive.
* `Invariant.isWF_of_forall_eq_ofList_cons`: a set of invariants is well-founded when its first
  entries lie in a well-founded set of rationals and, for each first entry, the tails lie in a
  well-founded set of invariants.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Functorial embedded resolution via weighted
  blowings up*, Algebra Number Theory 18 (2024), §1.2 after Remark 1.2.4 and §5.1 after
  Remark 5.1.2.
-/

public section

namespace TauCeti.WeightedResolution

/-- **Invariants with the invariant order** (Abramovich–Temkin–Włodarczyk, §1.2 and §5.1). An
invariant is a finite sequence of rational numbers, compared by appending `+∞` and comparing
lexicographically: `s < t` when `sᵢ < tᵢ` at the first index where they differ, or when `t` is a
proper initial segment of `s`. -/
@[ext]
structure Invariant where
  /-- The invariant with the given entries. -/
  ofList ::
  /-- The entries of an invariant. -/
  toList : List ℚ
  deriving DecidableEq

namespace Invariant

/-- The sequence that the invariant order compares lexicographically: the entries of the
invariant, followed by `⊤`. -/
def key (s : Invariant) : List (WithTop ℚ) :=
  s.toList.map ((↑) : ℚ → WithTop ℚ) ++ [⊤]

theorem key_injective : Function.Injective key := fun _ _ h =>
  Invariant.ext <| (List.map_injective_iff.mpr WithTop.coe_injective) (List.append_cancel_right h)

theorem key_ofList_cons (a : ℚ) (s : List ℚ) :
    key (ofList (a :: s)) = (a : WithTop ℚ) :: key (ofList s) := (rfl)

/-- The invariant order: the order induced by the lexicographic order of Mathlib on
`List (WithTop ℚ)` along `Invariant.key`. -/
instance : LinearOrder Invariant :=
  LinearOrder.lift' key key_injective

theorem lt_iff_key_lt {s t : Invariant} : s < t ↔ s.key < t.key := (Iff.rfl)

theorem le_iff_key_le {s t : Invariant} : s ≤ t ↔ s.key ≤ t.key := (Iff.rfl)

@[simp]
theorem toList_ofList (s : List ℚ) : (ofList s).toList = s := (rfl)

@[simp]
theorem ofList_toList (s : Invariant) : ofList s.toList = s := (rfl)

/-- The empty sequence, the invariant of the zero ideal, is the largest invariant. -/
instance : OrderTop Invariant where
  top := ofList []
  le_top s := by
    rcases s with ⟨_ | ⟨a, s⟩⟩
    · exact le_rfl
    · exact le_of_lt (lt_iff_key_lt.mpr (List.Lex.rel (WithTop.coe_lt_top a)))

theorem top_def : (⊤ : Invariant) = ofList [] := (rfl)

@[simp]
theorem ofList_nil : ofList [] = ⊤ := (rfl)

@[simp]
theorem toList_top : (⊤ : Invariant).toList = [] := (rfl)

@[simp]
theorem ofList_eq_top_iff {s : List ℚ} : ofList s = ⊤ ↔ s = [] := by
  rw [← ofList_nil, ofList.injEq]

@[simp]
theorem toList_eq_nil_iff {s : Invariant} : s.toList = [] ↔ s = ⊤ := by
  rw [← ofList_eq_top_iff, ofList_toList]

@[simp]
theorem ofList_lt_top_iff {s : List ℚ} : ofList s < ⊤ ↔ s ≠ [] := by
  rw [lt_top_iff_ne_top, ← ofList_nil, Ne, ofList.injEq]

/-- Two sequences with a first entry compare first by that entry, then by their tails. -/
theorem ofList_cons_lt_ofList_cons_iff {a b : ℚ} {s t : List ℚ} :
    ofList (a :: s) < ofList (b :: t) ↔ a < b ∨ a = b ∧ ofList s < ofList t := by
  rw [lt_iff_key_lt, lt_iff_key_lt (s := ofList s), key_ofList_cons, key_ofList_cons]
  -- The lexicographic order of Mathlib on lists is `List.Lex (· < ·)` by definition.
  exact List.cons_lex_cons_iff.trans
    (or_congr WithTop.coe_lt_coe (and_congr_left' WithTop.coe_inj))

theorem ofList_cons_le_ofList_cons_iff {a b : ℚ} {s t : List ℚ} :
    ofList (a :: s) ≤ ofList (b :: t) ↔ a < b ∨ a = b ∧ ofList s ≤ ofList t := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ofList_cons_lt_ofList_cons_iff, ofList.injEq,
    ofList.injEq, List.cons_eq_cons]
  grind

@[simp]
theorem ofList_cons_lt_ofList_cons_left_iff {a : ℚ} {s t : List ℚ} :
    ofList (a :: s) < ofList (a :: t) ↔ ofList s < ofList t := by
  simp [ofList_cons_lt_ofList_cons_iff]

@[simp]
theorem ofList_cons_le_ofList_cons_left_iff {a : ℚ} {s t : List ℚ} :
    ofList (a :: s) ≤ ofList (a :: t) ↔ ofList s ≤ ofList t := by
  simp [ofList_cons_le_ofList_cons_iff]

/-- A proper initial segment is larger: `(a, s) < (a)` for every nonempty `s`. -/
theorem ofList_cons_lt_ofList_singleton {a : ℚ} {s : List ℚ} (hs : s ≠ []) :
    ofList (a :: s) < ofList [a] := by
  simpa using hs

/-- `(0)`, the invariant of the unit ideal, lies below every sequence with a positive first
entry. -/
theorem ofList_singleton_zero_lt_ofList_cons {a : ℚ} (ha : 0 < a) (s : List ℚ) :
    ofList [0] < ofList (a :: s) :=
  ofList_cons_lt_ofList_cons_iff.mpr (.inl ha)

/-- Rescale every entry of an invariant by the rational number `c`. -/
instance : SMul ℚ Invariant where
  smul c s := ofList (s.toList.map (c * ·))

theorem smul_def (c : ℚ) (s : Invariant) : c • s = ofList (s.toList.map (c * ·)) := (rfl)

@[simp]
theorem toList_smul (c : ℚ) (s : Invariant) : (c • s).toList = s.toList.map (c * ·) := (rfl)

theorem smul_ofList (c : ℚ) (s : List ℚ) : c • ofList s = ofList (s.map (c * ·)) := (rfl)

theorem smul_ofList_cons (c a : ℚ) (s : List ℚ) :
    c • ofList (a :: s) = ofList (c * a :: (c • ofList s).toList) := (rfl)

@[simp]
theorem smul_top (c : ℚ) : c • (⊤ : Invariant) = ⊤ := (rfl)

theorem smul_eq_top_iff {c : ℚ} {s : Invariant} : c • s = ⊤ ↔ s = ⊤ := by
  rw [← toList_eq_nil_iff, toList_smul, List.map_eq_nil_iff, toList_eq_nil_iff]

instance : MulAction ℚ Invariant where
  one_smul s := by simp [smul_def]
  mul_smul c d s := by simp [smul_def, mul_assoc]

/-- Rescaling by a positive rational preserves the invariant order. -/
theorem smul_lt_smul_iff {c : ℚ} (hc : 0 < c) {s t : Invariant} : c • s < c • t ↔ s < t := by
  rcases s with ⟨s⟩
  rcases t with ⟨t⟩
  induction s generalizing t with
  | nil => simp [smul_ofList]
  | cons a s ih =>
    cases t with
    | nil => simp [smul_ofList]
    | cons b t =>
      simp only [smul_ofList_cons, ofList_toList, ofList_cons_lt_ofList_cons_iff,
        mul_lt_mul_iff_right₀ hc, mul_right_inj' hc.ne', ih]

theorem smul_le_smul_iff {c : ℚ} (hc : 0 < c) {s t : Invariant} : c • s ≤ c • t ↔ s ≤ t := by
  simp only [← not_lt, smul_lt_smul_iff hc]

/-- A set `S` of invariants is well-founded when every element of `S` is `(a, t)` with `a` in a
well-founded set `H` of rationals and `t` in a set `T a` of invariants, each `T a` with `a ∈ H`
being well-founded: the invariant order on sequences with a first entry is the lexicographic order
on first entries and tails. -/
theorem isWF_of_forall_eq_ofList_cons {S : Set Invariant} {H : Set ℚ} {T : ℚ → Set Invariant}
    (hH : H.IsWF) (hT : ∀ a ∈ H, (T a).IsWF)
    (hS : ∀ s ∈ S, ∃ a ∈ H, ∃ t ∈ T a, s = ofList (a :: t.toList)) : S.IsWF := by
  let head : Invariant → ℚ := fun s => s.toList.headD 0
  let tail : Invariant → Invariant := fun s => ofList s.toList.tail
  have hlex : S.WellFoundedOn
      (Function.onFun (Prod.Lex (· < ·) (· < ·)) fun s => (head s, tail s)) := by
    refine Set.WellFoundedOn.prod_lex_of_wellFoundedOn_fiber ?_ fun a => ?_
    · refine Set.wellFoundedOn_image.mp (hH.mono ?_)
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, ha, t, -, rfl⟩ := hS s hs
      exact ha
    · by_cases ha : a ∈ H
      · refine Set.wellFoundedOn_image.mp ((hT a ha).mono ?_)
        rintro _ ⟨s, ⟨hs, rfl⟩, rfl⟩
        obtain ⟨b, -, t, ht, rfl⟩ := hS s hs
        exact ht
      · convert Set.wellFoundedOn_empty _
        refine Set.eq_empty_of_forall_notMem fun s ⟨hs, hsa⟩ => ha ?_
        obtain ⟨b, hb, t, -, rfl⟩ := hS s hs
        rwa [← hsa]
  refine hlex.mono' fun s hs t ht hst => ?_
  obtain ⟨a, -, s', -, rfl⟩ := hS s hs
  obtain ⟨b, -, t', -, rfl⟩ := hS t ht
  have h := ofList_cons_lt_ofList_cons_iff.mp hst
  simp only [ofList_toList] at h
  exact Prod.lex_iff.mpr h

end Invariant

end TauCeti.WeightedResolution
