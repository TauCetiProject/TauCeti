/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Fib.Zeckendorf
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski.Representation

/-!
# Ostrowski numeration for the golden ratio

For the golden ratio `φ` the convergent denominators are the Fibonacci numbers
`qₖ = fib (k + 1)` and all partial quotients are `1`. An admissible digit string for `φ` therefore
has digits in `{0, 1}`, a zero digit at position `0` (where `q₀ = q₁ = 1`), and no two consecutive
nonzero digits. These are Zeckendorf's representations: the Ostrowski representation of `N` for
`φ` has a digit `1` at position `k` exactly when the index `k + 1` occurs in `Nat.zeckendorf N`
(`TauCeti.IsOstrowskiRep.goldenRatio_apply`).

## References

* M. Mittal and D. Sharma, *On the representation of an integer in Ostrowski and recurrence
  numeration systems*, arXiv:2409.06232, §1, citing Allouche and Shallit, *Automatic Sequences*,
  Theorem 3.9.1.
-/

public section

namespace TauCeti

open Finset
open scoped goldenRatio

/-- The digit string with a digit `1` at position `i - 1` for each entry `i` of `l`. -/
private noncomputable def zeckendorfDigits (l : List ℕ) : ℕ →₀ ℕ :=
  (l.map fun i ↦ Finsupp.single (i - 1) 1).sum

/-- If the entries of `l` are positive, the digit of `zeckendorfDigits l` at `k` counts the
occurrences of `k + 1` in `l`. -/
private theorem zeckendorfDigits_apply {l : List ℕ} (hl : ∀ i ∈ l, 1 ≤ i) (k : ℕ) :
    zeckendorfDigits l k = l.count (k + 1) := by
  induction l with
  | nil => simp [zeckendorfDigits]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [zeckendorfDigits, List.map_cons, List.sum_cons, Finsupp.add_apply, ← zeckendorfDigits,
      ih fun i hi ↦ hl i (List.mem_cons_of_mem a hi), List.count_cons, Finsupp.single_apply]
    by_cases h : a = k + 1
    · simp [h, add_comm]
    · simp [h, show a - 1 ≠ k by omega]

/-- A Zeckendorf representation `l` gives the admissible string `zeckendorfDigits l` for `φ` of
value `∑ i ∈ l, fib i`. -/
private theorem isOstrowskiRep_zeckendorfDigits {l : List ℕ} (hl : l.IsZeckendorfRep) :
    IsOstrowskiRep φ (zeckendorfDigits l) ∧
      Finsupp.weight (Real.convDen φ) (zeckendorfDigits l) = (l.map Nat.fib).sum := by
  induction l with
  | nil => simp [zeckendorfDigits]
  | cons a l ih =>
    obtain ⟨ha, hlt, htail⟩ := List.isZeckendorfRep_cons_iff.1 hl
    obtain ⟨ihrep, ihval⟩ := ih htail
    have hdig : zeckendorfDigits (a :: l) = zeckendorfDigits l + Finsupp.single (a - 1) 1 := by
      rw [zeckendorfDigits, List.map_cons, List.sum_cons, add_comm, ← zeckendorfDigits]
    have hval : Finsupp.weight (Real.convDen φ) (zeckendorfDigits (a :: l)) =
        Finsupp.weight (Real.convDen φ) (zeckendorfDigits l) + Nat.fib a := by
      rw [hdig, map_add, Finsupp.weight_single, convDen_goldenRatio, one_smul,
        Nat.sub_add_cancel (by omega)]
    refine ⟨hdig ▸ ihrep.add_single ?_, by simp [hval, ihval, add_comm]⟩
    rw [ihval, convDen_goldenRatio, convDen_goldenRatio, one_mul, Nat.sub_add_cancel (by omega)]
    have hsum : (l.map Nat.fib).sum < Nat.fib (a - 1) :=
      htail.sum_fib_lt fun x hx ↦ by
        rcases List.mem_append.1 (List.mem_of_mem_head? hx) with hx | hx
        · have := hlt x hx
          omega
        · rw [List.mem_singleton.1 hx]
          omega
    rw [Nat.fib_add_one (by omega)]
    omega

/-- **Ostrowski meets Zeckendorf.** For the golden ratio, whose convergent denominators are
`qₖ = fib (k + 1)`, the Ostrowski representation of `N` is its Zeckendorf representation: the
digit at position `k` is `1` when the index `k + 1` occurs in `Nat.zeckendorf N`, and `0`
otherwise. Since `Nat.zeckendorf N` lists indices of at least `2`, the digit at position `0`
is always `0`. -/
theorem IsOstrowskiRep.goldenRatio_apply {b : ℕ →₀ ℕ} (hb : IsOstrowskiRep φ b) (k : ℕ) :
    b k = if k + 1 ∈ Nat.zeckendorf (Finsupp.weight (Real.convDen φ) b) then 1 else 0 := by
  set l := Nat.zeckendorf (Finsupp.weight (Real.convDen φ) b)
  have hl : l.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf _
  obtain ⟨hrep, hval⟩ := isOstrowskiRep_zeckendorfDigits hl
  have hbl : b = zeckendorfDigits l :=
    hb.eq_of_weight_eq hrep (by rw [hval, Nat.sum_zeckendorf_fib])
  -- Every digit of an admissible string for `φ` is at most `1`.
  have hle : b k ≤ 1 := by
    obtain ⟨h₀, hle, -⟩ := (isOstrowskiRep_iff Real.goldenRatio_irrational).1 hb
    rcases k with _ | k
    · simpa using h₀.le
    · simpa using hle k
  rw [hbl, zeckendorfDigits_apply fun i hi ↦ (hl.two_le hi).trans' one_le_two] at hle ⊢
  split_ifs with hk
  · exact le_antisymm hle (List.count_pos_iff.2 hk)
  · exact List.count_eq_zero.2 hk

end TauCeti
