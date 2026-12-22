/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import TauCeti.Data.List.KleeneBrouwerKey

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
* `Invariant.instPosSMulStrictMonoRat`: rescaling by a positive rational is strictly monotone for
  the invariant order.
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

@[simp]
theorem toList_ofList (s : List ℚ) : (ofList s).toList = s := (rfl)

@[simp]
theorem ofList_toList (s : Invariant) : ofList s.toList = s := (rfl)

/-- The invariant order: the order induced by the lexicographic order of Mathlib on
`List (WithTop ℚ)` along the sort key `List.kbKey`, which appends `⊤` to the entries. -/
instance : LinearOrder Invariant :=
  LinearOrder.lift' (fun s => s.toList.kbKey) fun _ _ h => Invariant.ext (List.kbKey_injective h)

theorem lt_iff_kbKey_lt {s t : Invariant} : s < t ↔ s.toList.kbKey < t.toList.kbKey := (Iff.rfl)

theorem le_iff_kbKey_le {s t : Invariant} : s ≤ t ↔ s.toList.kbKey ≤ t.toList.kbKey := (Iff.rfl)

/-- The empty sequence, the invariant of the zero ideal, is the largest invariant. -/
instance : OrderTop Invariant where
  top := ofList []
  le_top s := by
    rw [le_iff_kbKey_le, toList_ofList]
    exact List.kbKey_le_kbKey_nil s.toList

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
  simp only [lt_iff_kbKey_lt]
  exact List.kbKey_cons_lt_kbKey_cons_iff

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

@[simp]
theorem smul_eq_top_iff {c : ℚ} {s : Invariant} : c • s = ⊤ ↔ s = ⊤ := by
  rw [← toList_eq_nil_iff, toList_smul, List.map_eq_nil_iff, toList_eq_nil_iff]

instance : MulAction ℚ Invariant where
  one_smul s := by simp [smul_def]
  mul_smul c d s := by simp [smul_def, mul_assoc]

/-- Rescaling by a positive rational is strictly monotone for the invariant order. -/
instance : PosSMulStrictMono ℚ Invariant where
  smul_lt_smul_of_pos_left c hc := by
    rintro ⟨s⟩ ⟨t⟩
    induction s generalizing t with
    | nil => simp
    | cons a s ih =>
      cases t with
      | nil => simp [smul_ofList]
      | cons b t =>
        simp only [smul_ofList_cons, ofList_toList, ofList_cons_lt_ofList_cons_iff,
          mul_lt_mul_iff_right₀ hc, mul_right_inj' hc.ne']
        exact Or.imp_right (And.imp_right (ih t))

/-- A set `S` of invariants is well-founded when every element of `S` is `(a, t)` with `a` in a
well-founded set `H` of rationals and `t` in a set `T a` of invariants, each `T a` with `a ∈ H`
being well-founded. -/
theorem isWF_of_forall_eq_ofList_cons {S : Set Invariant} {H : Set ℚ} {T : ℚ → Set Invariant}
    (hH : H.IsWF) (hT : ∀ a ∈ H, (T a).IsWF)
    (hS : ∀ s ∈ S, ∃ a ∈ H, ∃ t ∈ T a, s = ofList (a :: t.toList)) : S.IsWF := by
  -- The invariant order is the order of the sort keys of the entries, so this is
  -- `List.wellFoundedOn_kbKey_of_forall_eq_cons` for the lists of entries.
  have h : (toList '' S).WellFoundedOn fun l l' => l.kbKey < l'.kbKey := by
    refine List.wellFoundedOn_kbKey_of_forall_eq_cons (T := fun a => toList '' T a) hH
      (fun a ha => Set.wellFoundedOn_image.mpr ((hT a ha).mono' fun s _ t _ hst =>
        lt_iff_kbKey_lt.mpr (by simpa only [Function.onFun] using hst))) ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha, t, ht, rfl⟩ := hS s hs
    exact ⟨a, ha, t.toList, ⟨t, ht, rfl⟩, rfl⟩
  refine (Set.wellFoundedOn_image.mp h).mono' fun s _ t _ hst => ?_
  simpa only [Function.onFun] using lt_iff_kbKey_lt.mp hst

end Invariant

end TauCeti.WeightedResolution
