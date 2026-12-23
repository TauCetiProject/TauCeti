/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Communication
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance

import TauCeti.Logic.Relation

/-!
# Kolmogorov's criterion for detailed balance

For a square matrix `B` and a word `w : Fin (n + 1) → S` of states, `B.pathWeight w` is the product
of the entries of `B` along the walk `w 0, w 1, ..., w n`, and `Bᵀ.pathWeight w` is the product
along the reversed walk (`Matrix.pathWeight_transpose`). The walk is closed when
`w (Fin.last n) = w 0`.

Kolmogorov's criterion says that an irreducible generator `B` whose off-diagonal entries are
nonnegative has strictly positive weights `π` with `π i * B i j = π j * B j i` for all `i, j` if
and only if the two products agree along every closed walk. This last condition is the cycle
condition.

Multiplying the detailed balance equations along a walk
(`Matrix.HasDetailedBalance.mul_pathWeight_eq`) shows that the cycle condition holds whenever the
weight at the start can be cancelled. Conversely, fix a state `o`, choose for each state `j` a
chain of positive off-diagonal entries from `o` to `j`, and let `π j` be the quotient of its
forward product by its backward product. The cycle condition makes the backward entries of such a
chain positive and makes this quotient satisfy detailed balance.

## Main statements

* `Matrix.pathWeight_mul_pathWeight_transpose_eq_of_cycle_condition`: under the cycle condition,
  for two walks with the same ends, the forward product of each walk times the backward product of
  the other gives the same result.
* `Matrix.apply_pos_of_cycle_condition`: under the cycle condition, a positive entry `B a b` with
  `b` leading to `a` gives a positive entry `B b a` as soon as `B b a` is nonnegative.
* `Matrix.exists_pos_hasDetailedBalance_iff_cycle_condition`: Kolmogorov's criterion.

## References

* Frank P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Chapter 1, §1.5,
  Theorems 1.7 and 1.8, pp. 21-23, equations (1.21) and (1.22).
-/

public section

open Finset Relation

open scoped Matrix

namespace Matrix

variable {S R : Type*}

/-- Two walks with the same start and the same end: under the cycle condition, the forward
product along the first times the backward product along the second equals the backward product
along the first times the forward product along the second. -/
theorem pathWeight_mul_pathWeight_transpose_eq_of_cycle_condition [CommMonoid R]
    {B : Matrix S S R}
    (hcyc : ∀ (n : ℕ) (w : Fin (n + 1) → S), w (Fin.last n) = w 0 →
      B.pathWeight w = Bᵀ.pathWeight w)
    {n m : ℕ} {u : Fin (n + 1) → S} {v : Fin (m + 1) → S} (h0 : u 0 = v 0)
    (hlast : u (Fin.last n) = v (Fin.last m)) :
    B.pathWeight u * Bᵀ.pathWeight v = Bᵀ.pathWeight u * B.pathWeight v := by
  -- Follow `u` and then `v` backwards: this is a closed walk.
  let w : Fin (n + (m + 1)) → S := Fin.append (Fin.init u) (v ∘ Fin.rev)
  have hjoin : u (Fin.last n) = (v ∘ Fin.rev) 0 := by simpa using hlast
  have hw0 : w 0 = u 0 := by
    cases n with
    | zero => exact (Fin.append_right (Fin.init u) (v ∘ Fin.rev) 0).trans hjoin.symm
    | succ n => exact Fin.append_left (Fin.init u) (v ∘ Fin.rev) 0
  have hwlast : w (Fin.last (n + m)) = v 0 :=
    (Fin.append_right (Fin.init u) (v ∘ Fin.rev) (Fin.last m)).trans (by simp)
  have h := hcyc (n + m) w (by rw [hw0, hwlast, h0])
  rwa [pathWeight_append_init B u _ hjoin, pathWeight_append_init Bᵀ u _ hjoin,
    ← pathWeight_transpose, ← pathWeight_transpose, transpose_transpose] at h

/-- Under the cycle condition, a positive entry `B a b` gives a positive entry `B b a` as soon as
`b` leads to `a` and `B b a` is nonnegative. -/
theorem apply_pos_of_cycle_condition [CommMonoidWithZero R] [PartialOrder R]
    [PosMulStrictMono R] {B : Matrix S S R}
    (hcyc : ∀ (n : ℕ) (w : Fin (n + 1) → S), w (Fin.last n) = w 0 →
      B.pathWeight w = Bᵀ.pathWeight w)
    {a b : S} (hrev : 0 ≤ B b a) (hba : B.LeadsTo b a) (h : 0 < B a b) : 0 < B b a := by
  obtain ⟨m, d, hd0, hdm, hd⟩ := reflTransGen_iff_exists_chain.1 (leadsTo_iff.1 hba)
  -- Close the chain `d` from `b` to `a` by the step from `a` to `b`.
  let w : Fin (m + 1) → S := fun k ↦ d k
  have hw : w (Fin.last m) = a := hdm
  have hpos : 0 < B.pathWeight (Fin.snoc w b : Fin (m + 2) → S) := by
    rw [pathWeight_def]
    refine prod_induction_nonempty _ (0 < ·) (fun _ _ ↦ mul_pos) univ_nonempty fun k _ ↦ ?_
    cases k using Fin.lastCases with
    | last => simpa [hw] using h
    | cast k => simpa [w, ← Fin.castSucc_succ] using (hd k k.isLt).2
  rw [hcyc _ _ (by simp [w, hd0]), pathWeight_snoc, hw, transpose_apply] at hpos
  exact hrev.lt_of_ne' (right_ne_zero_of_mul hpos.ne')

/-- Under the cycle condition, the quotients of the forward product by the backward product along
two walks `u` and `v` with the same start satisfy detailed balance between their ends, provided
that both backward products are nonzero. -/
private theorem div_mul_apply_eq_of_cycle_condition [CommGroupWithZero R] {B : Matrix S S R}
    (hcyc : ∀ (n : ℕ) (w : Fin (n + 1) → S), w (Fin.last n) = w 0 →
      B.pathWeight w = Bᵀ.pathWeight w)
    {n m : ℕ} {u : Fin (n + 1) → S} {v : Fin (m + 1) → S} (h0 : u 0 = v 0)
    (hu : Bᵀ.pathWeight u ≠ 0) (hv : Bᵀ.pathWeight v ≠ 0) :
    B.pathWeight u / Bᵀ.pathWeight u * B (u (Fin.last n)) (v (Fin.last m)) =
      B.pathWeight v / Bᵀ.pathWeight v * B (v (Fin.last m)) (u (Fin.last n)) := by
  have key := pathWeight_mul_pathWeight_transpose_eq_of_cycle_condition hcyc
    (u := (Fin.snoc u (v (Fin.last m)) : Fin (n + 2) → S)) (v := v)
    (by rw [Fin.snoc_apply_zero, h0]) (Fin.snoc_last _ _)
  rw [pathWeight_snoc, pathWeight_snoc, transpose_apply] at key
  rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, div_eq_div_iff hu hv, key]
  ac_rfl

/-- **Kolmogorov's criterion.** A Metzler matrix `B` that is an irreducible generator has strictly
positive weights satisfying detailed balance if and only if, along every closed walk `w`, the
product of the entries equals the product of the entries of the reversed walk. This is
Theorem 1.8 and equation (1.22) of Kelly, p. 23. -/
theorem exists_pos_hasDetailedBalance_iff_cycle_condition [CommGroupWithZero R] [PartialOrder R]
    [ZeroLEOneClass R] [PosMulReflectLT R]
    {B : Matrix S S R} (hB : B.IsMetzler) (hirr : B.IsIrreducibleGenerator) :
    (∃ π : S → R, (∀ i, 0 < π i) ∧ B.HasDetailedBalance π) ↔
      ∀ (n : ℕ) (w : Fin (n + 1) → S), w (Fin.last n) = w 0 →
        B.pathWeight w = Bᵀ.pathWeight w := by
  -- In a group with zero, `PosMulReflectLT` gives `PosMulStrictMono`.
  have : PosMulStrictMono R := PosMulReflectLT.toPosMulStrictMono R
  refine ⟨fun ⟨π, hπ, h⟩ n w hw ↦ h.pathWeight_eq_of_closed_walk hw (hπ _).ne', fun hcyc ↦ ?_⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨o⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, hasDetailedBalance_iff.2 fun i ↦ isEmptyElim i⟩
  have hlead := isIrreducibleGenerator_iff.1 hirr
  choose N c hc0 hcN hc using fun j ↦ reflTransGen_iff_exists_chain.1 (leadsTo_iff.1 (hlead o j))
  let w (j : S) : Fin (N j + 1) → S := fun k ↦ c j k
  have hw0 (j : S) : w j 0 = o := hc0 j
  have hwN (j : S) : w j (Fin.last (N j)) = j := hcN j
  have hfwd (j : S) : 0 < B.pathWeight (w j) := by
    rw [pathWeight_def]
    exact prod_pos fun k _ ↦ (hc j k k.isLt).2
  have hbwd (j : S) : 0 < Bᵀ.pathWeight (w j) := by
    rw [pathWeight_def]
    exact prod_pos fun k _ ↦ apply_pos_of_cycle_condition hcyc
      (hB.apply_nonneg (hc j k k.isLt).1.symm) (hlead _ _) (hc j k k.isLt).2
  refine ⟨fun j ↦ B.pathWeight (w j) / Bᵀ.pathWeight (w j), fun j ↦ div_pos (hfwd j) (hbwd j),
    hasDetailedBalance_iff.2 fun i j ↦ ?_⟩
  simpa only [hwN] using div_mul_apply_eq_of_cycle_condition hcyc ((hw0 i).trans (hw0 j).symm)
    (hbwd i).ne' (hbwd j).ne'

/-- The cyclic generator on three states, with rates `1` along `0 → 1 → 2 → 0` and no reverse
rates, has no positive weights that satisfy detailed balance: along the closed walk `0, 1, 2, 0`
the product of the entries is `1` and the product along the reversed walk is `0`. -/
example [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬∃ π : Fin 3 → R, (∀ i, 0 < π i) ∧
      (!![-1, 1, 0; 0, -1, 1; 1, 0, -1] : Matrix (Fin 3) (Fin 3) R).HasDetailedBalance π := by
  rintro ⟨π, hπ, h⟩
  have hcyc := h.pathWeight_eq_of_closed_walk (w := ![0, 1, 2, 0]) rfl (hπ _).ne'
  simp [pathWeight_def, Fin.prod_univ_succ] at hcyc

/-- The matrix `!![-1, 1; 0, 0]` satisfies the cycle condition but has no positive weights that
satisfy detailed balance. -/
example [Field R] [LinearOrder R] [IsStrictOrderedRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (hB : B = !![-1, 1; 0, 0]) :
    (∀ (n : ℕ) (w : Fin (n + 1) → Fin 2), w (Fin.last n) = w 0 →
      B.pathWeight w = Bᵀ.pathWeight w) ∧
    ¬∃ π : Fin 2 → R, (∀ i, 0 < π i) ∧ B.HasDetailedBalance π := by
  subst hB
  refine ⟨fun n w hw ↦ ?_, fun ⟨π, hπ, h⟩ ↦ by
    simpa [(hπ 0).ne'] using hasDetailedBalance_iff.1 h 0 1⟩
  obtain h0 | h0 := (Fin.exists_fin_two (p := fun i ↦ w 0 = i)).1 ⟨_, rfl⟩
  · have h2 : (!![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)ᵀ.HasDetailedBalance ![1, 0] := by
      simp [hasDetailedBalance_iff, Fin.forall_fin_two]
    simpa only [transpose_transpose] using
      (h2.pathWeight_eq_of_closed_walk hw (by simp [h0])).symm
  · have h1 : (!![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R).HasDetailedBalance ![0, 1] := by
      simp [hasDetailedBalance_iff, Fin.forall_fin_two]
    exact h1.pathWeight_eq_of_closed_walk hw (by simp [h0])

end Matrix
