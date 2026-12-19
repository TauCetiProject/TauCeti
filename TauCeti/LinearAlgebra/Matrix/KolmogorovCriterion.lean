/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Communication
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
public import TauCeti.LinearAlgebra.Matrix.Metzler

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Logic.Relation

/-!
# Kolmogorov's criterion for detailed balance

For a square matrix `B` and a sequence of states `c : ℕ → S`, read
`∏ k ∈ range n, B (c k) (c (k + 1))` as the product of the entries of `B` along the walk
`c 0, c 1, ..., c n`, and `∏ k ∈ range n, B (c (k + 1)) (c k)` as the product along the reversed
walk. The walk is closed when `c n = c 0`.

Kolmogorov's criterion says that an irreducible generator `B` whose off-diagonal entries are
nonnegative has strictly positive weights `π` with `π i * B i j = π j * B j i` for all `i, j` if
and only if the two products agree along every closed walk.

Multiplying the detailed balance equations along a walk gives
`π (c 0) * ∏ forward = π (c n) * ∏ backward`, so the criterion holds whenever `π (c 0)` can be
cancelled. Conversely, fix a state `o`, choose for each state `j` a chain of positive
off-diagonal entries from `o` to `j`, and let `π j` be the quotient of its forward product by its
backward product. The criterion makes the backward entries of such a chain positive and makes
this quotient satisfy detailed balance.

## Main statements

* `Matrix.prod_mul_prod_eq_of_forall_cycle`: under the cycle condition, two walks with the same
  ends have proportional forward and backward products.
* `Matrix.HasDetailedBalance.mul_prod_range_eq`: detailed balance multiplies along a walk.
* `Matrix.HasDetailedBalance.prod_range_eq_of_cycle`: detailed balance with a cancellable
  weight at the start gives equal products along a closed walk and its reverse.
* `Matrix.IsMetzler.apply_pos_of_forall_cycle`: under the criterion, for a Metzler matrix, a
  positive entry `B a b` with `b` leading to `a` gives a positive entry `B b a`.
* `Matrix.exists_detailedBalance_iff_cycle`: Kolmogorov's criterion.

## References

* Frank P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Chapter 1, §1.5,
  Theorems 1.7 and 1.8, pp. 21-23, equations (1.21) and (1.22).
-/

public section

open Finset Relation

namespace Matrix

variable {S R : Type*}

section Walk

variable [CommMonoid R]

/-- The product of entries along a walk that follows `c` up to step `n` and then takes one more
step. -/
private theorem prod_range_succ_apply_of_forall_le (B : Matrix S S R) {n : ℕ} {c e : ℕ → S}
    (hc : ∀ k ≤ n, e k = c k) :
    ∏ k ∈ range (n + 1), B (e k) (e (k + 1)) =
      (∏ k ∈ range n, B (c k) (c (k + 1))) * B (c n) (e (n + 1)) := by
  rw [prod_range_succ, hc n le_rfl]
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [hc k (mem_range.1 hk).le, hc (k + 1) (mem_range.1 hk)]

/-- The product of entries along a walk that follows `c` for `n` steps and then follows `d`
backwards for `m` steps is the forward product along `c` times the backward product along `d`. -/
private theorem prod_range_add_apply_of_reverse (B : Matrix S S R) {n m : ℕ} {c d e : ℕ → S}
    (hc : ∀ k ≤ n, e k = c k) (hd : ∀ k ≤ m, e (n + k) = d (m - k)) :
    ∏ k ∈ range (n + m), B (e k) (e (k + 1)) =
      (∏ k ∈ range n, B (c k) (c (k + 1))) * ∏ k ∈ range m, B (d (k + 1)) (d k) := by
  rw [prod_range_add, ← prod_range_reflect (fun k ↦ B (d (k + 1)) (d k)) m]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by rw [hc k (mem_range.1 hk).le, hc (k + 1) (mem_range.1 hk)]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [hd k hk.le, add_assoc, hd (k + 1) hk, show m - 1 - k + 1 = m - k by omega,
    show m - 1 - k = m - (k + 1) by omega]

/-- **Detailed balance along a walk.** If `π` satisfies detailed balance for `B`, then along any
walk `c 0, ..., c n` the weight of the start times the forward product of entries equals the
weight of the end times the backward product. -/
theorem HasDetailedBalance.mul_prod_range_eq {B : Matrix S S R} {π : S → R}
    (h : B.HasDetailedBalance π) (n : ℕ) (c : ℕ → S) :
    π (c 0) * ∏ k ∈ range n, B (c k) (c (k + 1)) =
      π (c n) * ∏ k ∈ range n, B (c (k + 1)) (c k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih, mul_right_comm,
      hasDetailedBalance_iff.1 h (c n) (c (n + 1))]
    ac_rfl

/-- Two walks with the same start and the same end: under the cycle condition, the forward
product along the first times the backward product along the second equals the backward product
along the first times the forward product along the second. -/
theorem prod_mul_prod_eq_of_forall_cycle {B : Matrix S S R}
    (hcyc : ∀ (n : ℕ) (c : ℕ → S), c n = c 0 →
      ∏ k ∈ range n, B (c k) (c (k + 1)) = ∏ k ∈ range n, B (c (k + 1)) (c k))
    {n m : ℕ} {c d : ℕ → S} (h0 : c 0 = d 0) (hnm : c n = d m) :
    (∏ k ∈ range n, B (c k) (c (k + 1))) * ∏ k ∈ range m, B (d (k + 1)) (d k) =
      (∏ k ∈ range n, B (c (k + 1)) (c k)) * ∏ k ∈ range m, B (d k) (d (k + 1)) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → S, ∀ k, e k = if k ≤ n then c k else d (n + m - k) :=
    ⟨_, fun _ ↦ rfl⟩
  have hc (k : ℕ) (hk : k ≤ n) : e k = c k := by simp [he, hk]
  have hd (k : ℕ) (hk : k ≤ m) : e (n + k) = d (m - k) := by
    rcases k.eq_zero_or_pos with rfl | hk0
    · rw [add_zero, hc n le_rfl, hnm, Nat.sub_zero]
    · simp [he, show ¬n + k ≤ n by omega, show n + m - (n + k) = m - k by omega]
  have hcl : e (n + m) = e 0 := by rw [hd m le_rfl, hc 0 (Nat.zero_le _), Nat.sub_self, h0]
  have h2 := prod_range_add_apply_of_reverse Bᵀ hc hd
  simp only [transpose_apply] at h2
  rw [← prod_range_add_apply_of_reverse B hc hd, ← h2]
  exact hcyc _ e hcl

end Walk

/-- **Detailed balance gives the cycle condition.** If `π` satisfies detailed balance for `B` and
the weight `π (c 0)` is nonzero, then along a closed walk `c 0, ..., c n = c 0` the product of the
entries equals the product of the entries of the reversed walk. -/
theorem HasDetailedBalance.prod_range_eq_of_cycle [CommMonoid R] [Zero R] [IsLeftCancelMulZero R]
    {B : Matrix S S R} {π : S → R} (h : B.HasDetailedBalance π) {n : ℕ} {c : ℕ → S}
    (hc : c n = c 0) (hπ : π (c 0) ≠ 0) :
    ∏ k ∈ range n, B (c k) (c (k + 1)) = ∏ k ∈ range n, B (c (k + 1)) (c k) :=
  mul_left_cancel₀ hπ (by rw [h.mul_prod_range_eq, hc])

/-- Under the cycle condition, for a Metzler matrix, a positive entry `B a b` gives a positive
entry `B b a` as soon as `b` leads to `a`. -/
theorem IsMetzler.apply_pos_of_forall_cycle [CommMonoidWithZero R] [PartialOrder R]
    [PosMulStrictMono R] {B : Matrix S S R} (hB : B.IsMetzler)
    (hcyc : ∀ (n : ℕ) (c : ℕ → S), c n = c 0 →
      ∏ k ∈ range n, B (c k) (c (k + 1)) = ∏ k ∈ range n, B (c (k + 1)) (c k))
    {a b : S} (hba : B.LeadsTo b a) (h : 0 < B a b) : 0 < B b a := by
  rcases eq_or_ne a b with rfl | hab
  · exact h
  obtain ⟨m, d, hd0, hdm, hd⟩ := reflTransGen_iff_exists_chain.1 (leadsTo_iff.1 hba)
  obtain ⟨e, he⟩ : ∃ e : ℕ → S, ∀ k, e k = if k ≤ m then d k else b := ⟨_, fun _ ↦ rfl⟩
  have hed (k : ℕ) (hk : k ≤ m) : e k = d k := by simp [he, hk]
  have hem : e (m + 1) = b := by simp [he]
  have hcl := hcyc (m + 1) e (by rw [hem, hed 0 (Nat.zero_le _), hd0])
  have h2 := prod_range_succ_apply_of_forall_le Bᵀ hed
  simp only [transpose_apply] at h2
  rw [prod_range_succ_apply_of_forall_le B hed, h2, hem, hdm] at hcl
  have hprod (j : ℕ) (hj : j ≤ m) : 0 < (∏ k ∈ range j, B (d k) (d (k + 1))) * B a b := by
    induction j with
    | zero => rwa [prod_range_zero, one_mul]
    | succ j ih =>
      rw [prod_range_succ, mul_right_comm]
      exact mul_pos (ih (by omega)) (hd j (by omega)).2
  have hpos := hprod m le_rfl
  rw [hcl] at hpos
  refine lt_of_le_of_ne (hB.apply_nonneg hab.symm) fun h0 ↦ ?_
  rw [← h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Under the cycle condition, the quotients of the forward product by the backward product along
two walks `c` and `d` with the same start satisfy detailed balance between their ends. -/
private theorem div_mul_apply_eq_of_forall_cycle [CommGroupWithZero R] {B : Matrix S S R}
    (hcyc : ∀ (n : ℕ) (c : ℕ → S), c n = c 0 →
      ∏ k ∈ range n, B (c k) (c (k + 1)) = ∏ k ∈ range n, B (c (k + 1)) (c k))
    {n m : ℕ} {c d : ℕ → S} (h0 : c 0 = d 0)
    (hc : ∏ k ∈ range n, B (c (k + 1)) (c k) ≠ 0) (hd : ∏ k ∈ range m, B (d (k + 1)) (d k) ≠ 0) :
    (∏ k ∈ range n, B (c k) (c (k + 1))) / (∏ k ∈ range n, B (c (k + 1)) (c k)) * B (c n) (d m) =
      (∏ k ∈ range m, B (d k) (d (k + 1))) / (∏ k ∈ range m, B (d (k + 1)) (d k)) *
        B (d m) (c n) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → S, ∀ k, e k = if k ≤ n then c k else d m := ⟨_, fun _ ↦ rfl⟩
  have hec (k : ℕ) (hk : k ≤ n) : e k = c k := by simp [he, hk]
  have hen : e (n + 1) = d m := by simp [he]
  have key := prod_mul_prod_eq_of_forall_cycle hcyc (n := n + 1) (m := m)
    (by rw [hec 0 (Nat.zero_le _), h0]) hen
  have h2 := prod_range_succ_apply_of_forall_le Bᵀ hec
  simp only [transpose_apply] at h2
  rw [prod_range_succ_apply_of_forall_le B hec, h2, hen] at key
  rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, div_eq_div_iff hc hd, key]
  ac_rfl

/-- **Kolmogorov's criterion.** A Metzler matrix `B` that is an irreducible generator has strictly
positive weights satisfying detailed balance if and only if, along every closed walk
`c 0, ..., c n = c 0`, the product of the entries equals the product of the entries of the
reversed walk. This is Theorem 1.8 and equation (1.22) of Kelly, p. 23. -/
theorem exists_detailedBalance_iff_cycle [CommGroupWithZero R] [PartialOrder R]
    [ZeroLEOneClass R] [PosMulReflectLT R]
    {B : Matrix S S R} (hB : B.IsMetzler) (hirr : B.IsIrreducibleGenerator) :
    (∃ π : S → R, (∀ i, 0 < π i) ∧ B.HasDetailedBalance π) ↔
      ∀ (n : ℕ) (c : ℕ → S), c n = c 0 →
        ∏ k ∈ range n, B (c k) (c (k + 1)) = ∏ k ∈ range n, B (c (k + 1)) (c k) := by
  -- In a group with zero, `PosMulReflectLT` gives `PosMulStrictMono`.
  have : PosMulStrictMono R := PosMulReflectLT.toPosMulStrictMono R
  refine ⟨fun ⟨π, hπ, h⟩ n c hc ↦ h.prod_range_eq_of_cycle hc (hπ _).ne', fun hcyc ↦ ?_⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨o⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, hasDetailedBalance_iff.2 fun i ↦ isEmptyElim i⟩
  have hlead := isIrreducibleGenerator_iff.1 hirr
  choose N c hc0 hcN hc using fun j ↦ reflTransGen_iff_exists_chain.1 (leadsTo_iff.1 (hlead o j))
  have hbwd (j : S) : 0 < ∏ k ∈ range (N j), B (c j (k + 1)) (c j k) :=
    prod_pos fun k hk ↦ hB.apply_pos_of_forall_cycle hcyc (hlead _ _)
      (hc j k (mem_range.1 hk)).2
  refine ⟨fun j ↦ (∏ k ∈ range (N j), B (c j k) (c j (k + 1))) /
      ∏ k ∈ range (N j), B (c j (k + 1)) (c j k),
    fun j ↦ div_pos (prod_pos fun k hk ↦ (hc j k (mem_range.1 hk)).2) (hbwd j),
    hasDetailedBalance_iff.2 fun i j ↦ ?_⟩
  have h := div_mul_apply_eq_of_forall_cycle hcyc (by rw [hc0, hc0]) (hbwd i).ne' (hbwd j).ne'
  rwa [hcN, hcN] at h

/-- The cyclic generator on three states, with rates `1` along `0 → 1 → 2 → 0` and no reverse
rates, has no positive weights that satisfy detailed balance: along the closed walk `0, 1, 2, 0`
the product of the entries is `1` and the product along the reversed walk is `0`. -/
example [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬∃ π : Fin 3 → R, (∀ i, 0 < π i) ∧
      (!![-1, 1, 0; 0, -1, 1; 1, 0, -1] : Matrix (Fin 3) (Fin 3) R).HasDetailedBalance π := by
  rintro ⟨π, hπ, h⟩
  have hcyc := h.prod_range_eq_of_cycle (n := 3)
    (c := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0) (by simp) (hπ _).ne'
  simp [prod_range_succ] at hcyc

/-- The matrix `!![-1, 1; 0, 0]` satisfies the cycle condition but has no positive weights that
satisfy detailed balance. -/
example [Field R] [LinearOrder R] [IsStrictOrderedRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (hB : B = !![-1, 1; 0, 0]) :
    (∀ (n : ℕ) (c : ℕ → Fin 2), c n = c 0 →
      ∏ k ∈ range n, B (c k) (c (k + 1)) = ∏ k ∈ range n, B (c (k + 1)) (c k)) ∧
    ¬∃ π : Fin 2 → R, (∀ i, 0 < π i) ∧ B.HasDetailedBalance π := by
  subst hB
  refine ⟨fun n c hc ↦ ?_, fun ⟨π, hπ, h⟩ ↦ by
    simpa [(hπ 0).ne'] using hasDetailedBalance_iff.1 h 0 1⟩
  obtain h0 | h0 := (Fin.exists_fin_two (p := fun i ↦ c 0 = i)).1 ⟨_, rfl⟩
  · have h2 : (!![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)ᵀ.HasDetailedBalance ![1, 0] := by
      simp [hasDetailedBalance_iff, Fin.forall_fin_two]
    simpa only [transpose_apply] using (h2.prod_range_eq_of_cycle hc (by simp [h0])).symm
  · have h1 : (!![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R).HasDetailedBalance ![0, 1] := by
      simp [hasDetailedBalance_iff, Fin.forall_fin_two]
    exact h1.prod_range_eq_of_cycle hc (by simp [h0])

end Matrix
