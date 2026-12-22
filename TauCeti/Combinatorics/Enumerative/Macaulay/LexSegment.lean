/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Expansion
public import TauCeti.Data.Finsupp.LexSegment
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finset.Sort
import TauCeti.Data.Finsupp.Fin

/-!
# Monomials outside the upper shadow of a lex segment

Let `L` be a lex segment of the monomials of degree `d ≥ 1` in `N` variables, with no bounds on
the exponents. Its upper shadow is a lex segment of degree `d + 1`
(`TauCeti.IsLexSegment.monomialUpShadow`). This file counts it: if `a` monomials of degree `d` lie
outside `L`, then exactly `a^⟨d⟩ = Nat.macaulayUpper d a` monomials of degree `d + 1` lie outside
its upper shadow. Since there are `N.multichoose d` monomials of degree `d`, this reads

  `N.multichoose (d + 1) - #L.monomialUpShadow = Nat.macaulayUpper d (N.multichoose d - #L)`.

This is the numerical side of Macaulay's theorem: a lex ideal whose monomials of degree `d + 1` are
the upper shadow of those of degree `d` grows maximally from degree `d` to degree `d + 1`, and the
growth is given by Macaulay's upper operator. Together with the Clements–Lindström theorem (lex
segments have the smallest upper shadows), it gives Macaulay's bound `H(d + 1) ≤ H(d)^⟨d⟩` on
Hilbert functions.

## Main results

* `TauCeti.IsLexSegment.card_finsuppAntidiag_sdiff_monomialUpShadow`: for `d ≥ 1`, the number of
  monomials of degree `d + 1` outside the upper shadow of a lex segment `L` of degree `d` is
  `Nat.macaulayUpper d` of the number of monomials of degree `d` outside `L`.
* `TauCeti.IsLexSegment.multichoose_sub_card_monomialUpShadow`: the same count, written with
  `Nat.multichoose`.

## Proof

The proof follows Mermin's proof of Theorem 2.2.8. Split the monomials in the variables
`X 0 > X 1 > ⋯ > X n` by whether `X 0` divides them. If `L` contains a monomial without `X 0`,
then it contains every monomial divisible by `X 0`, and so does its upper shadow; both counts
are those of the monomials of `L` without `X 0`, a lex segment in the `n` remaining variables. If
every monomial of `L` is divisible by `X 0`, then `L` is `X 0` times a lex segment `L'` of degree
`d - 1`, and the upper shadow of `L` is `X 0` times that of `L'`. The monomials outside `L` are then
the `C(n + d - 1, d)` monomials without `X 0` together with `X 0` times those outside `L'`, and
`Nat.macaulayUpper_choose_add` raises the binomial term to the count `C(n + d, d + 1)` of monomials
of degree `d + 1` without `X 0`. Induction on the number of variables and on the degree finishes
the proof. A general finite linearly ordered set of variables is reduced to `Fin N` by relabelling.

## References

* J. Mermin, *Lexicographic ideals*, PhD thesis, Cornell University (2006), Theorem 2.2.8 and its
  proof.
* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), §2.
-/

public section

open Finset Finsupp

namespace TauCeti

section Fin

variable {n d : ℕ}

/-- The monomials of `X` not divisible by `X 0`, as monomials in the remaining variables. -/
private noncomputable def withoutX0 (X : Finset (Fin (n + 1) →₀ ℕ)) : Finset (Fin n →₀ ℕ) :=
  X.preimage (cons 0) (Set.injOn_of_injective (cons_right_injective 0))

/-- The monomials of `X` divisible by `X 0`, divided by `X 0`. -/
private noncomputable def divX0 (X : Finset (Fin (n + 1) →₀ ℕ)) : Finset (Fin (n + 1) →₀ ℕ) :=
  X.preimage (· + single 0 1) (Set.injOn_of_injective (add_left_injective _))

private theorem mem_withoutX0 {X : Finset (Fin (n + 1) →₀ ℕ)} {v : Fin n →₀ ℕ} :
    v ∈ withoutX0 X ↔ cons 0 v ∈ X := mem_preimage

private theorem mem_divX0 {X : Finset (Fin (n + 1) →₀ ℕ)} {v : Fin (n + 1) →₀ ℕ} :
    v ∈ divX0 X ↔ v + single 0 1 ∈ X := mem_preimage

private theorem degree_cons_zero (v : Fin n →₀ ℕ) : (cons 0 v).degree = v.degree := by
  rw [← degree_tail_of_apply_zero (cons_zero 0 v), tail_cons]

/-- Splitting the monomials of degree `k + 1` outside `X` by whether `X 0` divides them. -/
private theorem card_sdiff_eq_add (X : Finset (Fin (n + 1) →₀ ℕ)) (k : ℕ) :
    #((univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1) \ X) =
      #((univ : Finset (Fin n)).finsuppAntidiag (k + 1) \ withoutX0 X) +
        #((univ : Finset (Fin (n + 1))).finsuppAntidiag k \ divX0 X) := by
  rw [← card_filter_add_card_filter_not (p := fun w : Fin (n + 1) →₀ ℕ ↦ w 0 = 0)]
  congr 1
  · refine card_bij' (fun w _ ↦ tail w) (fun v _ ↦ cons 0 v) (fun w hw ↦ ?_) (fun v hv ↦ ?_)
      (fun w hw ↦ cons_zero_tail (mem_filter.1 hw).2) (fun v _ ↦ tail_cons 0 v)
    · simp only [mem_filter, mem_sdiff, mem_finsuppAntidiag_univ] at hw
      rw [mem_sdiff, mem_finsuppAntidiag_univ, mem_withoutX0, cons_zero_tail hw.2,
        degree_tail_of_apply_zero hw.2]
      exact hw.1
    · rw [mem_sdiff, mem_finsuppAntidiag_univ, mem_withoutX0] at hv
      rw [mem_filter, mem_sdiff, mem_finsuppAntidiag_univ, degree_cons_zero, cons_zero]
      exact ⟨hv, rfl⟩
  · refine card_bij' (fun w _ ↦ w - single 0 1) (fun v _ ↦ v + single 0 1) (fun w hw ↦ ?_)
      (fun v hv ↦ ?_) (fun w hw ↦ sub_add_single_one_cancel (mem_filter.1 hw).2)
      (fun v _ ↦ add_tsub_cancel_right v _)
    · simp only [mem_filter, mem_sdiff, mem_finsuppAntidiag_univ] at hw
      have h := degree_tsub_single_add_one hw.2
      rw [mem_sdiff, mem_finsuppAntidiag_univ, mem_divX0, sub_add_single_one_cancel hw.2]
      exact ⟨by omega, hw.1.2⟩
    · rw [mem_sdiff, mem_finsuppAntidiag_univ, mem_divX0] at hv
      simp only [mem_filter, mem_sdiff, mem_finsuppAntidiag_univ, map_add, degree_single, hv.1,
        hv.2, add_apply, single_eq_same]
      exact ⟨⟨trivial, not_false⟩, by omega⟩

private theorem withoutX0_monomialUpShadow (L : Finset (Fin (n + 1) →₀ ℕ)) :
    withoutX0 L.monomialUpShadow = (withoutX0 L).monomialUpShadow := by
  ext v
  simp only [mem_withoutX0, mem_monomialUpShadow]
  constructor
  · rintro ⟨u, hu, i, hi⟩
    -- `X i * u` has no `X 0`, so neither has `u`, and `i` is not `0`.
    cases i using Fin.cases with
    | zero => simpa using congr_arg (· 0) hi
    | succ i =>
      have hu0 : u 0 = 0 := by simpa [Fin.succ_ne_zero] using congr_arg (· 0) hi
      refine ⟨u.tail, by rwa [cons_zero_tail hu0], i, ?_⟩
      rw [← cons_zero_single_eq_single_succ, ← cons_zero_tail hu0, cons_add_cons, add_zero] at hi
      exact cons_right_injective 0 hi
  · rintro ⟨u, hu, i, rfl⟩
    exact ⟨cons 0 u, hu, i.succ, by rw [← cons_zero_single_eq_single_succ, cons_add_cons, zero_add]⟩

private theorem divX0_monomialUpShadow (L : Finset (Fin (n + 1) →₀ ℕ)) :
    divX0 L.monomialUpShadow = L ∪ (divX0 L).monomialUpShadow := by
  ext v
  simp only [mem_divX0, mem_monomialUpShadow, mem_union]
  constructor
  · rintro ⟨u, hu, i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0
      exact Or.inl (add_right_cancel hi ▸ hu)
    · -- `X i * u = X 0 * v` with `i ≠ 0`, so `X 0` divides `u`.
      have hu0 : u 0 ≠ 0 := by
        have := congr_arg (· 0) hi
        simp [Ne.symm hi0] at this
        omega
      refine Or.inr ⟨u - single 0 1, by rwa [sub_add_single_one_cancel hu0], i, ?_⟩
      apply add_right_cancel (b := single 0 1)
      rw [add_right_comm, sub_add_single_one_cancel hu0, hi]
  · rintro (h | ⟨u, hu, i, rfl⟩)
    · exact ⟨v, h, 0, rfl⟩
    · exact ⟨u + single 0 1, hu, i, add_right_comm _ _ _⟩

private theorem isLexSegment_withoutX0 {L : Finset (Fin (n + 1) →₀ ℕ)}
    (hL : IsLexSegment ⊤ d L) : IsLexSegment ⊤ d (withoutX0 L) := by
  refine ⟨fun v hv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
  · simpa [degree_cons_zero] using hL.subset_boxMonomials (mem_withoutX0.1 hv)
  · rw [mem_withoutX0] at hu ⊢
    refine hL.mem_of_toLex_le hu (by simpa [degree_cons_zero] using hv) ?_
    rcases huv.lt_or_eq with h | h
    · exact (toLex_cons_lt_toLex_cons_iff.2 (Or.inr ⟨rfl, h⟩)).le
    · rw [toLex_inj.1 h]

private theorem isLexSegment_divX0 {L : Finset (Fin (n + 1) →₀ ℕ)}
    (hL : IsLexSegment ⊤ (d + 1) L) : IsLexSegment ⊤ d (divX0 L) := by
  refine ⟨fun v hv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
  · simpa using hL.subset_boxMonomials (mem_divX0.1 hv)
  · rw [mem_divX0] at hu ⊢
    refine hL.mem_of_toLex_le hu (by simpa using hv) ?_
    rw [toLex_add, toLex_add]
    exact add_le_add huv le_rfl

/-- A lex segment containing a monomial without `X 0` contains every monomial divisible by
`X 0`. -/
private theorem finsuppAntidiag_subset_divX0 {L : Finset (Fin (n + 1) →₀ ℕ)}
    (hL : IsLexSegment ⊤ (d + 1) L) {u : Fin (n + 1) →₀ ℕ} (hu : u ∈ L) (hu0 : u 0 = 0) :
    (univ : Finset (Fin (n + 1))).finsuppAntidiag d ⊆ divX0 L := by
  intro v hv
  rw [mem_finsuppAntidiag_univ] at hv
  rw [mem_divX0]
  refine hL.mem_of_toLex_le hu (by simp [hv]) ?_
  rw [← cons_zero_tail hu0, ← cons_tail (v + single 0 1)]
  exact (toLex_cons_lt_toLex_cons_iff.2 (Or.inl (by simp))).le

/-- In degree `0` a nonempty lex segment is `{1}`, whose upper shadow contains every monomial of
degree `1`. -/
private theorem card_sdiff_monomialUpShadow_of_degree_zero {σ : Type*} [Fintype σ]
    [LinearOrder σ] {L : Finset (σ →₀ ℕ)} (hL : IsLexSegment ⊤ 0 L)
    (hne : L.Nonempty) : #((univ : Finset σ).finsuppAntidiag 1 \ L.monomialUpShadow) = 0 := by
  rw [card_eq_zero, sdiff_eq_empty_iff_subset, ← monomialUpShadow_finsuppAntidiag_univ]
  refine monomialUpShadow_monotone fun w hw ↦ ?_
  obtain ⟨u, hu⟩ := hne
  have hu0 : u = 0 := (degree_eq_zero_iff u).1 (mem_boxMonomials.1 (hL.subset_boxMonomials hu)).1
  rw [mem_finsuppAntidiag_univ, degree_eq_zero_iff] at hw
  rwa [hw, ← hu0]

/-- The inductive step when `L` contains a monomial without `X 0`: then `L` contains every monomial
divisible by `X 0`, and so does its upper shadow, and the count is that of the monomials of `L`
without `X 0`, a lex segment in `n` variables. -/
private theorem card_sdiff_monomialUpShadow_succ_of_mem {k : ℕ} {L : Finset (Fin (n + 1) →₀ ℕ)}
    (hL : IsLexSegment ⊤ (k + 1) L) {u : Fin (n + 1) →₀ ℕ} (hu : u ∈ L) (hu0 : u 0 = 0)
    (ih : #((univ : Finset (Fin n)).finsuppAntidiag (k + 1 + 1) \
        (withoutX0 L).monomialUpShadow) =
      Nat.macaulayUpper (k + 1) #((univ : Finset (Fin n)).finsuppAntidiag (k + 1) \ withoutX0 L)) :
    #((univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1 + 1) \ L.monomialUpShadow) =
      Nat.macaulayUpper (k + 1) #((univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1) \ L) := by
  have hsub := finsuppAntidiag_subset_divX0 hL hu hu0
  have hsub' : (univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1) ⊆
      L ∪ (divX0 L).monomialUpShadow := by
    rw [← monomialUpShadow_finsuppAntidiag_univ]
    exact (monomialUpShadow_monotone hsub).trans subset_union_right
  rw [card_sdiff_eq_add L.monomialUpShadow (k + 1), card_sdiff_eq_add L k,
    withoutX0_monomialUpShadow, divX0_monomialUpShadow, sdiff_eq_empty_iff_subset.2 hsub,
    sdiff_eq_empty_iff_subset.2 hsub', card_empty, add_zero, add_zero, ih]

/-- The inductive step when every monomial of `L` is divisible by `X 0`: then `L` is `X 0` times
the lex segment `divX0 L` of degree `k`, the monomials outside `L` are the `C(n + k, k + 1)`
monomials without `X 0` and `X 0` times those outside `divX0 L`, and the binomial term is raised
by `Nat.macaulayUpper_choose_add`. -/
private theorem card_sdiff_monomialUpShadow_succ_of_forall {k : ℕ}
    {L : Finset (Fin (n + 1) →₀ ℕ)} (hL : IsLexSegment ⊤ (k + 1) L) (h0 : ∀ u ∈ L, u 0 ≠ 0)
    (hne : (divX0 L).Nonempty)
    (ih : #((univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1) \
        (divX0 L).monomialUpShadow) =
      Nat.macaulayUpper k #((univ : Finset (Fin (n + 1))).finsuppAntidiag k \ divX0 L)) :
    #((univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1 + 1) \ L.monomialUpShadow) =
      Nat.macaulayUpper (k + 1) #((univ : Finset (Fin (n + 1))).finsuppAntidiag (k + 1) \ L) := by
  have h00 : withoutX0 L = ∅ :=
    eq_empty_of_forall_notMem fun v hv ↦ h0 _ (mem_withoutX0.1 hv) (cons_zero _ _)
  have hLsub : L ⊆ (divX0 L).monomialUpShadow := fun u hu ↦ by
    rw [← sub_add_single_one_cancel (h0 u hu)]
    exact add_single_mem_monomialUpShadow
      (by rw [mem_divX0, sub_add_single_one_cancel (h0 u hu)]; exact hu) 0
  have ha : #((univ : Finset (Fin (n + 1))).finsuppAntidiag k \ divX0 L) < (n + k).choose k := by
    calc _ < #((univ : Finset (Fin (n + 1))).finsuppAntidiag k) :=
          card_lt_card (sdiff_ssubset (isLexSegment_divX0 hL).subset_finsuppAntidiag_univ hne)
      _ = _ := by
          rw [card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin,
            Nat.multichoose_eq, show n + 1 + k - 1 = n + k by omega]
  rw [card_sdiff_eq_add L.monomialUpShadow (k + 1), card_sdiff_eq_add L k,
    withoutX0_monomialUpShadow, divX0_monomialUpShadow, h00, monomialUpShadow_empty, sdiff_empty,
    sdiff_empty, union_eq_right.2 hLsub, ih, card_finsuppAntidiag_nat_eq_multichoose,
    card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin, Nat.multichoose_eq,
    Nat.multichoose_eq, show n + (k + 1) - 1 = n + k by omega,
    show n + (k + 1 + 1) - 1 = n + k + 1 by omega, Nat.macaulayUpper_choose_add ha]

/-- The count in `Fin n` variables for a nonempty lex segment, by induction on `n` and `d`. -/
private theorem card_sdiff_monomialUpShadow_of_nonempty :
    ∀ (n d : ℕ) (L : Finset (Fin n →₀ ℕ)), IsLexSegment ⊤ d L → L.Nonempty →
      #((univ : Finset (Fin n)).finsuppAntidiag (d + 1) \ L.monomialUpShadow) =
        Nat.macaulayUpper d #((univ : Finset (Fin n)).finsuppAntidiag d \ L) := by
  intro n
  induction n with
  | zero =>
    -- Without variables every monomial has degree `0`.
    intro d L hL ⟨u, hu⟩
    obtain rfl : d = 0 := by
      have h := (mem_boxMonomials.1 (hL.subset_boxMonomials hu)).1
      rw [Subsingleton.elim u 0, map_zero] at h
      exact h.symm
    rw [card_sdiff_monomialUpShadow_of_degree_zero hL ⟨u, hu⟩, Nat.macaulayUpper_zero_degree]
  | succ n ih =>
    intro d
    induction d with
    | zero =>
      intro L hL hne
      rw [card_sdiff_monomialUpShadow_of_degree_zero hL hne, Nat.macaulayUpper_zero_degree]
    | succ k ihk =>
      intro L hL hne
      by_cases h0 : ∃ u ∈ L, u 0 = 0
      · obtain ⟨u, hu, hu0⟩ := h0
        exact card_sdiff_monomialUpShadow_succ_of_mem hL hu hu0
          (ih (k + 1) _ (isLexSegment_withoutX0 hL)
            ⟨u.tail, by rwa [mem_withoutX0, cons_zero_tail hu0]⟩)
      · push Not at h0
        obtain ⟨u, hu⟩ := hne
        have hne1 : (divX0 L).Nonempty :=
          ⟨u - single 0 1, by rw [mem_divX0, sub_add_single_one_cancel (h0 u hu)]; exact hu⟩
        exact card_sdiff_monomialUpShadow_succ_of_forall hL h0 hne1
          (ihk _ (isLexSegment_divX0 hL) hne1)

/-- The count with `Nat.multichoose`, in `Fin n` variables. -/
private theorem multichoose_sub_card_monomialUpShadow_fin {L : Finset (Fin n →₀ ℕ)}
    (hL : IsLexSegment ⊤ d L) (hd : 0 < d) :
    n.multichoose (d + 1) - #L.monomialUpShadow =
      Nat.macaulayUpper d (n.multichoose d - #L) := by
  have hcard (k : ℕ) : #((univ : Finset (Fin n)).finsuppAntidiag k) = n.multichoose k := by
    rw [card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin]
  rcases L.eq_empty_or_nonempty with rfl | hne
  · rw [monomialUpShadow_empty, card_empty, Nat.sub_zero, Nat.sub_zero, Nat.multichoose_eq,
      Nat.multichoose_eq, Nat.macaulayUpper_choose hd]
    congr 1
    omega
  · rw [← hcard, ← hcard, ← card_sdiff_of_subset hL.subset_finsuppAntidiag_univ,
      ← card_sdiff_of_subset hL.monomialUpShadow.subset_finsuppAntidiag_univ]
    exact card_sdiff_monomialUpShadow_of_nonempty n d L hL hne

end Fin

variable {σ : Type*} [Fintype σ] [LinearOrder σ] {d : ℕ}

/-- **The upper shadow of a lex segment**, counted. In `N` variables, for `d ≥ 1` and a lex
segment `L` of the monomials of degree `d`, the number of monomials of degree `d + 1` outside the
upper shadow of `L` is `a^⟨d⟩ = Nat.macaulayUpper d a`, where `a = N.multichoose d - #L` is the
number of monomials of degree `d` outside `L`. -/
theorem IsLexSegment.multichoose_sub_card_monomialUpShadow {L : Finset (σ →₀ ℕ)}
    (hL : IsLexSegment ⊤ d L) (hd : 0 < d) :
    (Fintype.card σ).multichoose (d + 1) - #L.monomialUpShadow =
      Nat.macaulayUpper d ((Fintype.card σ).multichoose d - #L) := by
  -- Relabel the variables in order by `Fin (Fintype.card σ)`.
  let f := (Fintype.orderIsoFinOfCardEq σ rfl).symm
  have h := multichoose_sub_card_monomialUpShadow_fin (hL.map_equivCongrLeft f) hd
  rwa [monomialUpShadow_map_equivCongrLeft, card_map, card_map] at h

/-- **The upper shadow of a lex segment**, counted. For `d ≥ 1` and a lex segment `L` of the
monomials of degree `d`, if `a` monomials of degree `d` lie outside `L`, then exactly
`a^⟨d⟩ = Nat.macaulayUpper d a` monomials of degree `d + 1` lie outside the upper shadow of `L`. -/
theorem IsLexSegment.card_finsuppAntidiag_sdiff_monomialUpShadow {L : Finset (σ →₀ ℕ)}
    (hL : IsLexSegment ⊤ d L) (hd : 0 < d) :
    #((univ : Finset σ).finsuppAntidiag (d + 1) \ L.monomialUpShadow) =
      Nat.macaulayUpper d #((univ : Finset σ).finsuppAntidiag d \ L) := by
  rw [card_sdiff_of_subset hL.subset_finsuppAntidiag_univ,
    card_sdiff_of_subset hL.monomialUpShadow.subset_finsuppAntidiag_univ,
    card_finsuppAntidiag_nat_eq_multichoose, card_finsuppAntidiag_nat_eq_multichoose, card_univ]
  exact hL.multichoose_sub_card_monomialUpShadow hd

end TauCeti
