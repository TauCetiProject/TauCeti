/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.RingTheory.Polynomial.Eulerian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eulerian numbers and permutation descents

For `n, q : ℕ`, the Eulerian number `TauCeti.eulerianNumber n q` counts permutations
`σ : Equiv.Perm (Fin n)` with exactly `q` descents (`Equiv.Perm.descentCount σ = q`), where a
descent of `σ` is a position `i : Fin n` with `i.val + 1 < n` and `σ (i + 1) < σ i`.
Equivalently, `TauCeti.eulerianNumber n q` counts permutations of `Fin n` with `q` ascents
(`Equiv.Perm.ascentCount σ = q`).

With the combinatorial convention on `Equiv.Perm (Fin 0)`, the empty permutation has zero descents,
so `eulerianNumber 0 0 = 1` and `eulerianNumber 0 (q + 1) = 0`; for `1 ≤ n ≤ q`,
`eulerianNumber n q = 0`. In Stanley's one-based indexing `A_Stanley(d, k) = A(d, k - 1)` for
`d ≥ 1`.

## Main definitions

* `Equiv.Perm.descentCount` — number of positions `i` with `i + 1 < n` and `σ (i + 1) < σ i`.
* `Equiv.Perm.ascentCount` — number of positions `i` with `i + 1 < n` and `σ i < σ (i + 1)`.
* `TauCeti.eulerianNumber` — `#{σ : Equiv.Perm (Fin n) | σ.descentCount = q}`.

## Main results

* `Equiv.Perm.descentCount_add_ascentCount` — `σ.descentCount + σ.ascentCount = n - 1`.
* `Equiv.Perm.descentCount_eq_zero_iff` — `σ.descentCount = 0 ↔ σ = 1`.
* `TauCeti.sum_range_eulerianNumber` — row sum `∑ q ∈ Finset.range (n + 1), A(n, q) = n!`.
* `TauCeti.eulerianNumber_symm` — row symmetry `A(n, n - 1 - q) = A(n, q)` for `q < n`.
* `TauCeti.eulerianNumber_succ_succ` — recurrence
  `A(n + 1, q + 1) = (q + 2) * A(n, q + 1) + (n - q) * A(n, q)`.
* `TauCeti.worpitzky` — Worpitzky's identity
  `(q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), A(n, j) * Nat.choose (n + q - j) n`.
* `TauCeti.eulerianNumber_one` — `A(n, 1) = 2 ^ n - n - 1`.
* `TauCeti.eulerianNumber_le_succ_of_two_mul_le` — unimodality of each Eulerian row.
* `TauCeti.eulerianNumber_le_add_one_pow`, `TauCeti.eulerianNumber_le_factorial`,
  `TauCeti.sub_le_eulerianNumber` — power and factorial bounds on `A(n, q)`.
* `TauCeti.coeff_eulerianPolynomial` — agreement with the coefficients of
  `TauCeti.eulerianPolynomial`.

## References

* Richard P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., §1.4, pp. 39–40,
  and Exercise 1.50(e).
* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix C, Lemmas C.1–C.2.
-/

public section

open Finset

namespace Equiv.Perm

/-- The number of descent positions of a permutation `σ : Equiv.Perm (Fin n)`, i.e. indices `i`
with `i + 1 < n` and `σ (i + 1) < σ i`. -/
def descentCount : ∀ {n : ℕ}, Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, σ => #{i : Fin n | σ i.succ < σ i.castSucc}

/-- The number of ascent positions of a permutation `σ : Equiv.Perm (Fin n)`, i.e. indices `i`
with `i + 1 < n` and `σ i < σ (i + 1)`. -/
def ascentCount : ∀ {n : ℕ}, Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, σ => #{i : Fin n | σ i.castSucc < σ i.succ}

@[simp]
theorem descentCount_zero (σ : Equiv.Perm (Fin 0)) : σ.descentCount = 0 := by rfl

theorem descentCount_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.descentCount = #{i : Fin n | σ i.succ < σ i.castSucc} := by rfl

@[simp]
theorem ascentCount_zero (σ : Equiv.Perm (Fin 0)) : σ.ascentCount = 0 := by rfl

theorem ascentCount_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.ascentCount = #{i : Fin n | σ i.castSucc < σ i.succ} := by rfl

/-- Characterization of `descentCount` as a filter over `Fin n`. -/
theorem descentCount_eq_card_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount =
      #{i : Fin n | if h : i.val + 1 < n then σ ⟨i.val + 1, h⟩ < σ i else False} := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ]
    refine Finset.card_bij (fun i _ => i.castSucc) ?_ (fun a _ b _ h => Fin.castSucc_inj.1 h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      split_ifs with h
      · simpa [Fin.succ] using hi
      · exact absurd (Nat.succ_lt_succ i.isLt) h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      split_ifs at hj with h
      refine ⟨⟨j.val, Nat.lt_of_succ_lt_succ h⟩, ?_, Fin.ext rfl⟩
      simpa [Finset.mem_filter, Finset.mem_univ, Fin.succ] using hj

/-- Characterization of `ascentCount` as a filter over `Fin n`. -/
theorem ascentCount_eq_card_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ascentCount =
      #{i : Fin n | if h : i.val + 1 < n then σ i < σ ⟨i.val + 1, h⟩ else False} := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ascentCount_succ]
    refine Finset.card_bij (fun i _ => i.castSucc) ?_ (fun a _ b _ h => Fin.castSucc_inj.1 h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      split_ifs with h
      · simpa [Fin.succ] using hi
      · exact absurd (Nat.succ_lt_succ i.isLt) h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      split_ifs at hj with h
      refine ⟨⟨j.val, Nat.lt_of_succ_lt_succ h⟩, ?_, Fin.ext rfl⟩
      simpa [Finset.mem_filter, Finset.mem_univ, Fin.succ] using hj

@[simp]
theorem descentCount_one {n : ℕ} : (1 : Equiv.Perm (Fin n)).descentCount = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp [Fin.castSucc_lt_succ.not_gt]

@[simp]
theorem ascentCount_one {n : ℕ} : (1 : Equiv.Perm (Fin n)).ascentCount = n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ascentCount_succ, Nat.add_sub_cancel]
    convert Finset.card_fin n
    rw [Finset.filter_eq_self]
    intro i _
    exact Fin.castSucc_lt_succ

/-- A permutation of `Fin n` has at most `n - 1` descents. -/
theorem descentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.descentCount ≤ n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ, Nat.add_sub_cancel]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- A permutation of `Fin n` has at most `n - 1` ascents. -/
theorem ascentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.ascentCount ≤ n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ascentCount_succ, Nat.add_sub_cancel]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Every adjacent pair of a permutation of `Fin n` is either a descent or an ascent. -/
theorem descentCount_add_ascentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount + σ.ascentCount = n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ, ascentCount_succ, Nat.add_sub_cancel]
    have hpart := Finset.card_filter_add_card_filter_not
      (fun i : Fin n => σ i.succ < σ i.castSucc) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    refine Eq.trans ?_ hpart
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact lt_iff_le_and_ne.trans
      (and_iff_left (σ.injective.ne (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne))

/-- A permutation of `Fin n` has zero descents if and only if it is the identity. -/
theorem descentCount_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ.descentCount = 0 ↔ σ = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      rw [descentCount_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      have hmono : StrictMono σ := Fin.strictMono_iff_lt_succ.2 fun i => by
        have hi := h (Finset.mem_univ i)
        rw [not_lt] at hi
        exact lt_of_le_of_ne hi (σ.injective.ne (Fin.ne_of_val_ne (by simp)))
      have hsymm : StrictMono σ.symm := fun a b hab => by
        by_contra hba
        exact absurd (hmono.monotone (le_of_not_gt hba)) (by simpa using hab.not_ge)
      have hid : ∀ {τ : Equiv.Perm (Fin (n + 1))}, StrictMono τ →
          ∀ i : Fin (n + 1), i.val ≤ (τ i).val := by
        intro τ hτ i
        induction i using Fin.induction with
        | zero => simp
        | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hτ Fin.castSucc_lt_succ))
      ext i
      exact le_antisymm (by simpa using hid hsymm (σ i)) (hid hmono i)
  · rintro rfl
    exact descentCount_one

/-- Complementing values via `Fin.revPerm` swaps descents and ascents. -/
@[simp]
theorem descentCount_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm * σ).descentCount = σ.ascentCount := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [descentCount_succ, ascentCount_succ, mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Complementing values via `Fin.revPerm` swaps ascents and descents. -/
@[simp]
theorem ascentCount_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm * σ).ascentCount = σ.descentCount := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [ascentCount_succ, descentCount_succ, mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Reversing indices via `Fin.revPerm` swaps descents and ascents. -/
@[simp]
theorem descentCount_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).descentCount = σ.ascentCount := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ, ascentCount_succ]
    refine Finset.card_bij (fun i _ => i.rev) ?_ (fun a _ b _ h => Fin.rev_injective h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_apply, Fin.revPerm_apply] at hi ⊢
      rwa [Fin.rev_succ, Fin.rev_castSucc] at hi
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_apply, Fin.revPerm_apply,
        Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
      exact hj

/-- Reversing indices via `Fin.revPerm` swaps ascents and descents. -/
@[simp]
theorem ascentCount_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).ascentCount = σ.descentCount := by
  have h := (descentCount_mul_revPerm (σ * Fin.revPerm)).symm
  have hr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp [Fin.revPerm_apply]
  rwa [mul_assoc, hr, mul_one] at h

/-- Reversing indices sends a permutation with `d` descents to one with `n - 1 - d` descents. -/
theorem descentCount_mul_revPerm_eq_sub {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).descentCount = n - 1 - σ.descentCount := by
  rw [descentCount_mul_revPerm]
  have h := descentCount_add_ascentCount σ
  omega

/-- A permutation of `Fin n` has zero ascents if and only if it is `Fin.revPerm`. -/
theorem ascentCount_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ.ascentCount = 0 ↔ σ = Fin.revPerm := by
  rw [← descentCount_revPerm_mul, descentCount_eq_zero_iff]
  constructor
  · intro h
    calc
      σ = Fin.revPerm * (Fin.revPerm * σ) := by
        ext i; simp [Fin.revPerm_apply]
      _ = Fin.revPerm := by rw [h, mul_one]
  · rintro rfl
    ext i
    simp [Fin.revPerm_apply]

end Equiv.Perm

namespace TauCeti

/-- The Eulerian number `A(n, q)`, counting permutations of `Fin n` with exactly `q` descents. -/
def eulerianNumber (n q : ℕ) : ℕ :=
  #{σ : Equiv.Perm (Fin n) | σ.descentCount = q}

@[simp]
theorem eulerianNumber_zero_succ (q : ℕ) : eulerianNumber 0 (q + 1) = 0 := by
  rw [eulerianNumber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  simp

/-- The Eulerian number `A(n, q)` vanishes whenever `n - 1 < q`. -/
theorem eulerianNumber_eq_zero_of_sub_one_lt {n q : ℕ} (hq : n - 1 < q) :
    eulerianNumber n q = 0 := by
  rw [eulerianNumber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hσ
  exact absurd (hσ ▸ σ.descentCount_le) hq.not_ge

/-- For `n ≥ 1`, `A(n, q) = 0` whenever `q ≥ n`. -/
theorem eulerianNumber_eq_zero_of_le {n q : ℕ} (hn : 0 < n) (hq : n ≤ q) :
    eulerianNumber n q = 0 :=
  eulerianNumber_eq_zero_of_sub_one_lt (by omega)

@[simp]
theorem eulerianNumber_at_zero (n : ℕ) : eulerianNumber n 0 = 1 := by
  rw [eulerianNumber]
  have h : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.descentCount = 0) = {1} := by
    ext σ
    simp [Equiv.Perm.descentCount_eq_zero_iff]
  rw [h, Finset.card_singleton]

/-- The row sum of the Eulerian numbers equals `n!`. -/
theorem sum_range_eulerianNumber (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), eulerianNumber n q = Nat.factorial n := by
  simp only [eulerianNumber]
  rw [← Finset.card_biUnion]
  · have h : (Finset.range (n + 1)).biUnion
        (fun q => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.descentCount = q) =
        Finset.univ := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun _ => trivial, fun _ => ⟨σ.descentCount, ?_, rfl⟩⟩
      have := σ.descentCount_le
      omega
    rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- For `n ≥ 1`, summing `eulerianNumber n q` over `q < n` gives `n!`. -/
theorem sum_range_eulerianNumber_of_pos {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ Finset.range n, eulerianNumber n q = Nat.factorial n := by
  have h := sum_range_eulerianNumber n
  rw [Finset.sum_range_succ, eulerianNumber_eq_zero_of_le hn le_rfl, add_zero] at h
  exact h

/-- The number of permutations of `Fin n` with `q` ascents equals `eulerianNumber n q`. -/
theorem card_ascentCount_eq_eulerianNumber (n q : ℕ) :
    #{σ : Equiv.Perm (Fin n) | σ.ascentCount = q} = eulerianNumber n q := by
  rw [eulerianNumber]
  refine Finset.card_bij (fun σ _ => Fin.revPerm * σ) ?_ ?_ ?_
  · intro σ hσ
    simpa using hσ
  · intro σ₁ _ σ₂ _ h
    simpa using congrArg (Fin.revPerm * ·) h
  · intro τ hτ
    refine ⟨Fin.revPerm * τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa using hτ
    · ext i; simp [Fin.revPerm_apply]

/-- Row symmetry of the Eulerian numbers: `A(n, n - 1 - q) = A(n, q)` for `q < n`. -/
theorem eulerianNumber_symm {n q : ℕ} (hq : q < n) :
    eulerianNumber n (n - 1 - q) = eulerianNumber n q := by
  simp only [eulerianNumber]
  refine Finset.card_bij (fun σ _ => σ * Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.descentCount_mul_revPerm_eq_sub, hσ]
    omega
  · intro σ₁ _ σ₂ _ h
    simpa using congrArg (· * Fin.revPerm) h
  · intro τ hτ
    refine ⟨τ * Fin.revPerm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [Equiv.Perm.descentCount_mul_revPerm_eq_sub, hτ]
    · ext i; simp [Fin.revPerm_apply]

section Recurrence

/-- Insert the maximum element `Fin.last n` at position `p : Fin (n + 1)` into a permutation `σ` of
`Fin n`. -/
private def insertLastPerm {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := p.insertNth (Fin.last n) (Fin.castSucc ∘ σ)
  invFun := (Fin.last n).insertNth p (p.succAbove ∘ σ.symm)
  left_inv x := by
    induction x using p.succAboveCases
    · simp
    · simp [Function.comp_apply]
  right_inv y := by
    induction y using (Fin.last n).succAboveCases
    · simp
    · simp [Function.comp_apply]

@[simp]
private theorem insertLastPerm_apply_self {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertLastPerm p σ p = Fin.last n :=
  Fin.insertNth_apply_same (α := fun _ => Fin (n + 1)) _ _ _

@[simp]
private theorem insertLastPerm_apply_succAbove {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    insertLastPerm p σ (p.succAbove j) = Fin.castSucc (σ j) :=
  Fin.insertNth_apply_succAbove (α := fun _ => Fin (n + 1)) _ _ _ j

private theorem insertLastPerm_bijective (n : ℕ) :
    Function.Bijective (fun x : Fin (n + 1) × Equiv.Perm (Fin n) =>
      insertLastPerm x.1 x.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨p, σ⟩ ⟨p', σ'⟩ h => ?_, ?_⟩
  · have hp : p = p' := by
      apply (insertLastPerm p' σ').injective
      rw [insertLastPerm_apply_self]
      simpa [insertLastPerm_apply_self] using congrArg (fun τ => τ p) h.symm
    subst hp
    have hσ : σ = σ' := by
      ext j
      simpa [insertLastPerm_apply_succAbove, Fin.ext_iff] using
        congrArg (fun τ => τ (p.succAbove j)) h
    rw [hσ]
  · simp [Fintype.card_perm, Nat.factorial_succ]

private theorem descentCount_insertLastPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (insertLastPerm 0 σ).descentCount = σ.descentCount + 1 := by
  rw [Equiv.Perm.descentCount_succ, Equiv.Perm.descentCount_succ,
    Finset.card_filter, Finset.card_filter]
  rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) =>
    if (insertLastPerm 0 σ) i.succ < (insertLastPerm 0 σ) i.castSucc then 1 else 0)]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
  have h0 : insertLastPerm 0 σ 1 < insertLastPerm 0 σ 0 := by
    rw [show (1 : Fin (n + 2)) = (0 : Fin (n + 2)).succAbove 0 from rfl,
      insertLastPerm_apply_self, insertLastPerm_apply_succAbove]
    exact Fin.castSucc_lt_last _
  simp only [h0, ↓reduceIte]
  rw [Nat.add_comm 1]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : (0 : Fin (n + 2)).succAbove i.succ = i.succ.succ :=
    congrFun Fin.succAbove_zero i.succ
  have h2 : (0 : Fin (n + 2)).succAbove i.castSucc = i.castSucc.succ :=
    congrFun Fin.succAbove_zero i.castSucc
  rw [Fin.castSucc_succ, ← h1, ← h2, insertLastPerm_apply_succAbove, insertLastPerm_apply_succAbove]
  simp [Fin.castSucc_lt_castSucc_iff]

private theorem descentCount_insertLastPerm_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (insertLastPerm (Fin.last (n + 1)) σ).descentCount = σ.descentCount := by
  rw [Equiv.Perm.descentCount_succ, Equiv.Perm.descentCount_succ]
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ insertLastPerm (Fin.last (n + 1)) σ (Fin.last n).succ <
      insertLastPerm (Fin.last (n + 1)) σ (Fin.last n).castSucc := by
    rw [Fin.succ_last, insertLastPerm_apply_self, ← Fin.succAbove_last,
      insertLastPerm_apply_succAbove]
    exact (Fin.castSucc_lt_last _).not_gt
  simp only [hlast, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (Fin.last (n + 1)).succAbove i.succ = i.succ.castSucc :=
    congrFun Fin.succAbove_last i.succ
  have h2 : (Fin.last (n + 1)).succAbove i.castSucc = i.castSucc.castSucc :=
    congrFun Fin.succAbove_last i.castSucc
  rw [← Fin.castSucc_succ, ← h1, ← h2, insertLastPerm_apply_succAbove,
    insertLastPerm_apply_succAbove]
  simp [Fin.castSucc_lt_castSucc_iff]

private theorem insertLastPerm_mid_sum_term {n : ℕ} (k j : Fin n) (hjk : j ≠ k)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (if σ j.succ < σ j.castSucc then (1 : ℕ) else 0) =
      if insertLastPerm k.succ.castSucc σ (if j < k then j.castSucc else j.succ).succ <
          insertLastPerm k.succ.castSucc σ (if j < k then j.castSucc else j.succ).castSucc then
        1 else 0 := by
  let p : Fin (n + 2) := k.succ.castSucc
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h1 : p.succAbove j.castSucc = j.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt p j.castSucc (Nat.lt_succ_of_lt hlt)
    have h2 : p.succAbove j.succ = j.succ.castSucc :=
      Fin.succAbove_of_castSucc_lt p j.succ (Nat.succ_lt_succ hlt)
    simp only [hlt, ↓reduceIte]
    change (if σ j.succ < σ j.castSucc then 1 else 0) =
      if insertLastPerm p σ j.succ.castSucc < insertLastPerm p σ j.castSucc.castSucc then 1 else 0
    rw [← h1, ← h2, insertLastPerm_apply_succAbove, insertLastPerm_apply_succAbove]
    simp [Fin.castSucc_lt_castSucc_iff]
  · have h1 : p.succAbove j.castSucc = j.castSucc.succ :=
      Fin.succAbove_of_le_castSucc p j.castSucc (Nat.succ_le_of_lt hgt)
    have h2 : p.succAbove j.succ = j.succ.succ :=
      Fin.succAbove_of_le_castSucc p j.succ (Nat.succ_le_succ hgt.le)
    simp only [hgt.not_gt, ↓reduceIte]
    change (if σ j.succ < σ j.castSucc then 1 else 0) =
      if insertLastPerm p σ j.succ.succ < insertLastPerm p σ j.castSucc.succ then 1 else 0
    rw [← h1, ← h2, insertLastPerm_apply_succAbove, insertLastPerm_apply_succAbove]
    simp [Fin.castSucc_lt_castSucc_iff]

private theorem insertLastPerm_mid_sum_erase {n : ℕ} (k : Fin n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ∑ j ∈ Finset.univ.erase k, (if σ j.succ < σ j.castSucc then (1 : ℕ) else 0) =
      ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ,
        (if insertLastPerm k.succ.castSucc σ i.succ <
            insertLastPerm k.succ.castSucc σ i.castSucc then (1 : ℕ) else 0) := by
  refine Finset.sum_bij (fun j _ => if j < k then j.castSucc else j.succ) ?_ ?_ ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.1 hj).1 with hjk | hkj
    · simp only [hjk, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨Fin.ne_of_val_ne (by dsimp; have : j.val < k.val := hjk; omega),
        Fin.ne_of_val_ne (by dsimp; have : j.val < k.val := hjk; omega)⟩
    · simp only [hkj.not_gt, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨Fin.ne_of_val_ne (by dsimp; have : k.val < j.val := hkj; omega),
        Fin.ne_of_val_ne (by dsimp; have : k.val < j.val := hkj; omega)⟩
  · intro j₁ _ j₂ _ h
    split_ifs at h with h₁ h₂ h₂ <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢ <;> omega
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    rcases lt_or_gt_of_ne hi.2 with hik | hki
    · have hikv : i.val < k.val := hik
      refine ⟨⟨i.val, by omega⟩, Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Finset.mem_univ _⟩, ?_⟩
      have hlt : (⟨i.val, by omega⟩ : Fin n) < k := hikv
      simp [hlt]
    · have hki1 : k.val + 1 < i.val := by
        have hne_val : i.val ≠ k.val + 1 := Fin.val_ne_of_ne hi.1
        have hle_val : k.val + 1 ≤ i.val := hki
        omega
      refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Finset.mem_univ _⟩, ?_⟩
      have hnot : ¬ (⟨i.val - 1, by omega⟩ : Fin n) < k := by simp [Fin.lt_def]; omega
      simp only [hnot, ↓reduceIte, Fin.ext_iff, Fin.val_succ]; omega
  · intro j hj
    exact insertLastPerm_mid_sum_term k j (Finset.mem_erase.1 hj).1 σ

private theorem descentCount_insertLastPerm_mid {n : ℕ} (k : Fin n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (insertLastPerm k.succ.castSucc σ).descentCount =
      if σ k.succ < σ k.castSucc then σ.descentCount else σ.descentCount + 1 := by
  let p : Fin (n + 2) := k.succ.castSucc
  let f : Fin (n + 1) → ℕ := fun i =>
    if insertLastPerm p σ i.succ < insertLastPerm p σ i.castSucc then 1 else 0
  let g : Fin n → ℕ := fun j => if σ j.succ < σ j.castSucc then 1 else 0
  have hcast : insertLastPerm p σ k.castSucc.castSucc = Fin.castSucc (σ k.castSucc) := by
    rw [← Fin.succAbove_of_castSucc_lt p k.castSucc (Fin.lt_def.2 (by simp [p])),
      insertLastPerm_apply_succAbove]
  have hsucc : insertLastPerm p σ k.succ.succ = Fin.castSucc (σ k.succ) := by
    rw [← Fin.succAbove_of_le_castSucc p k.succ le_rfl, insertLastPerm_apply_succAbove]
  have hf_cast : f k.castSucc = 0 := by
    have hnot : ¬ insertLastPerm p σ k.castSucc.succ < insertLastPerm p σ k.castSucc.castSucc := by
      rw [← Fin.castSucc_succ]
      change ¬ insertLastPerm p σ p < insertLastPerm p σ k.castSucc.castSucc
      rw [insertLastPerm_apply_self, hcast]
      exact (Fin.castSucc_lt_last _).not_gt
    simp only [f, hnot, ↓reduceIte]
  have hf_succ : f k.succ = 1 := by
    have hlt : insertLastPerm p σ k.succ.succ < insertLastPerm p σ k.succ.castSucc := by
      change insertLastPerm p σ k.succ.succ < insertLastPerm p σ p
      rw [insertLastPerm_apply_self, hsucc]
      exact Fin.castSucc_lt_last _
    simp only [f, hlt, ↓reduceIte]
  have hf_sum : (insertLastPerm p σ).descentCount =
      f k.castSucc + f k.succ + ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ, f i := by
    rw [Equiv.Perm.descentCount_succ, Finset.card_filter]
    have hmem : k.succ ∈ Finset.univ := Finset.mem_univ _
    have hmem2 : k.castSucc ∈ Finset.univ.erase k.succ :=
      Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ f hmem,
      ← Finset.add_sum_erase (Finset.univ.erase k.succ) f hmem2, Finset.erase_right_comm]
    change _ = f k.castSucc + f k.succ + _
    ring
  have hg_sum : σ.descentCount = g k + ∑ j ∈ Finset.univ.erase k, g j := by
    rw [Equiv.Perm.descentCount_succ, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)]
  rw [hf_sum, hf_cast, hf_succ, ← insertLastPerm_mid_sum_erase k σ, hg_sum]
  dsimp [g]
  split_ifs <;> omega

private theorem descentCount_insertLastPerm_or {n : ℕ} (p : Fin (n + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    (insertLastPerm p σ).descentCount = σ.descentCount ∨
      (insertLastPerm p σ).descentCount = σ.descentCount + 1 := by
  induction p using Fin.cases with
  | zero => right; exact descentCount_insertLastPerm_zero σ
  | succ q =>
    induction q using Fin.lastCases with
    | last => left; rw [Fin.succ_last]; exact descentCount_insertLastPerm_last σ
    | cast k =>
      rw [← Fin.castSucc_succ, descentCount_insertLastPerm_mid]
      split_ifs <;> simp

private theorem card_insertLastPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    #{p : Fin (n + 2) | (insertLastPerm p σ).descentCount = σ.descentCount} =
      σ.descentCount + 1 := by
  have h1 : ∀ p : Fin (n + 2),
      ((insertLastPerm p σ).descentCount = σ.descentCount) ↔
        (p = Fin.last (n + 1) ∨ ∃ k : Fin n, p = k.succ.castSucc ∧ σ k.succ < σ k.castSucc) := by
    intro p
    induction p using Fin.cases with
    | zero => simp [descentCount_insertLastPerm_zero, Fin.ext_iff]
    | succ q =>
      induction q using Fin.lastCases with
      | last => simp [Fin.succ_last, descentCount_insertLastPerm_last]
      | cast k =>
        rw [← Fin.castSucc_succ, descentCount_insertLastPerm_mid]
        constructor
        · intro h
          refine Or.inr ⟨k, rfl, ?_⟩
          by_contra hc
          simp only [hc, ↓reduceIte] at h
          omega
        · rintro (h | ⟨k', hk', hdesc⟩)
          · exfalso; simp [Fin.ext_iff] at h; omega
          · have hk : k = k' := Fin.ext (by simpa [Fin.ext_iff] using hk')
            subst hk
            simp [hdesc]
  let emb : Fin n ↪ Fin (n + 2) :=
    ⟨fun k => k.succ.castSucc, fun a b h => Fin.succ_injective _ (Fin.castSucc_inj.1 h)⟩
  have hset : Finset.univ.filter (fun p : Fin (n + 2) =>
        (insertLastPerm p σ).descentCount = σ.descentCount) =
      insert (Fin.last (n + 1))
        ((Finset.univ.filter fun k : Fin n => σ k.succ < σ k.castSucc).map emb) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1 p, Finset.mem_insert,
      Finset.mem_map, emb]
    exact ⟨fun h => h.imp id fun ⟨k, hk, hd⟩ => ⟨k, hd, hk.symm⟩,
      fun h => h.imp id fun ⟨k, hd, hk⟩ => ⟨k, hk.symm, hd⟩⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_map, Equiv.Perm.descentCount_succ,
    Nat.add_comm]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb, Fin.ext_iff,
    not_exists, not_and]
  intro k _ hk
  have hlt : k.succ.castSucc.val < n + 1 := by simp
  rw [Fin.val_last] at hk
  exact hlt.ne (by simpa [emb] using hk)

private theorem card_insertLastPerm_eq_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    #{p : Fin (n + 2) | (insertLastPerm p σ).descentCount = σ.descentCount + 1} =
      n + 1 - σ.descentCount := by
  have hpart : Finset.univ.filter (fun p : Fin (n + 2) =>
        (insertLastPerm p σ).descentCount = σ.descentCount + 1) =
      (Finset.univ.filter fun p : Fin (n + 2) =>
        (insertLastPerm p σ).descentCount = σ.descentCount)ᶜ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rcases descentCount_insertLastPerm_or p σ with h | h <;> simp [h]
  rw [hpart, Finset.card_compl, Fintype.card_fin, card_insertLastPerm_eq]
  omega

private theorem card_insertLastPerm_fiber {n q : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    #{p : Fin (n + 2) | (insertLastPerm p σ).descentCount = q + 1} =
      (if σ.descentCount = q + 1 then q + 2 else 0) +
        (if σ.descentCount = q then n + 1 - q else 0) := by
  by_cases h1 : σ.descentCount = q + 1
  · simp only [h1, ↓reduceIte, Nat.add_eq_left, Nat.add_one_ne_zero]
    simpa [h1] using card_insertLastPerm_eq σ
  · by_cases h2 : σ.descentCount = q
    · simp only [h2, ↓reduceIte]
      simpa [h2] using card_insertLastPerm_eq_succ σ
    · simp only [h1, ↓reduceIte, h2, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      rcases descentCount_insertLastPerm_or p σ with h | h <;> omega

end Recurrence

/-- Recurrence for the Eulerian numbers:
`A(n + 1, q + 1) = (q + 2) * A(n, q + 1) + (n - q) * A(n, q)`. -/
theorem eulerianNumber_succ_succ (n q : ℕ) :
    eulerianNumber (n + 1) (q + 1) =
      (q + 2) * eulerianNumber n (q + 1) + (n - q) * eulerianNumber n q := by
  cases n with
  | zero =>
    have h1 : eulerianNumber 1 (q + 1) = 0 := eulerianNumber_eq_zero_of_le Nat.one_pos (by omega)
    simp [h1]
  | succ m =>
    rw [eulerianNumber]
    have hbij : #{τ : Equiv.Perm (Fin (m + 2)) | τ.descentCount = q + 1} =
        #{x : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) |
          (insertLastPerm x.1 x.2).descentCount = q + 1} := by
      let e := Equiv.ofBijective _ (insertLastPerm_bijective (m + 1))
      have he : ∀ τ, insertLastPerm (e.symm τ).1 (e.symm τ).2 = τ := fun τ => e.apply_symm_apply τ
      refine Finset.card_bij (fun τ _ => e.symm τ) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rwa [he]
      · rintro ⟨p, σ⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨insertLastPerm p σ, by simpa using hp, e.symm_apply_apply (p, σ)⟩
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [← Finset.card_filter, card_insertLastPerm_fiber, Finset.sum_add_distrib]
    have hA : ∑ x : Equiv.Perm (Fin (m + 1)), (if x.descentCount = q + 1 then q + 2 else 0) =
        (q + 2) * eulerianNumber (m + 1) (q + 1) := by
      rw [eulerianNumber, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have hB : ∑ x : Equiv.Perm (Fin (m + 1)), (if x.descentCount = q then m + 1 - q else 0) =
        (m + 1 - q) * eulerianNumber (m + 1) q := by
      rw [eulerianNumber, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hA, hB]

private theorem worpitzky_step_coeff (n q j : ℕ) (hjq : j ≤ q) (hjn : j ≤ n) :
    (j + 1) * Nat.choose (n + 1 + q - j) (n + 1) +
        (n - j) * Nat.choose (n + q - j) (n + 1) =
      (q + 1) * Nat.choose (n + q - j) n := by
  have h1 : n + 1 + q - j = (n + q - j) + 1 := by omega
  rw [h1, Nat.choose_succ_succ (n + q - j) n]
  have h2 : (j + 1) * (Nat.choose (n + q - j) n + Nat.choose (n + q - j) (n + 1)) +
      (n - j) * Nat.choose (n + q - j) (n + 1) =
      (j + 1) * Nat.choose (n + q - j) n +
        (n + 1) * Nat.choose (n + q - j) (n + 1) := by
    have hsub : j + 1 + (n - j) = n + 1 := by omega
    calc
      (j + 1) * (Nat.choose (n + q - j) n + Nat.choose (n + q - j) (n + 1)) +
          (n - j) * Nat.choose (n + q - j) (n + 1)
          = (j + 1) * Nat.choose (n + q - j) n +
              (j + 1 + (n - j)) * Nat.choose (n + q - j) (n + 1) := by ring
      _ = _ := by rw [hsub]
  rw [h2, mul_comm (n + 1), Nat.choose_succ_right_eq, mul_comm (Nat.choose _ n)]
  have hqsub : n + q - j - n = q - j := by omega
  rw [hqsub, ← Nat.add_mul]
  have hjq' : j + 1 + (q - j) = q + 1 := by omega
  rw [hjq']

private theorem worpitzky_step_term (n q j : ℕ) :
    ((j + 1) * Nat.choose (n + 1 + q - j) (n + 1) +
        (n - j) * Nat.choose (n + q - j) (n + 1)) * eulerianNumber n j =
      (q + 1) * (eulerianNumber n j * Nat.choose (n + q - j) n) := by
  by_cases hjn : j ≤ n
  · by_cases hjq : j ≤ q
    · rw [worpitzky_step_coeff n q j hjq hjn]
      ring
    · have h1 : n + 1 + q - j < n + 1 := by omega
      have h2 : n + q - j < n + 1 := by omega
      have h3 : n + q - j < n := by omega
      simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.choose_eq_zero_of_lt h3]
  · have hzero : eulerianNumber n j = 0 := by
      cases n with
      | zero =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        exact eulerianNumber_zero_succ k
      | succ m =>
        exact eulerianNumber_eq_zero_of_le (Nat.succ_pos m) (by omega)
    simp [hzero]

private theorem worpitzky_succ_rhs_split (n q : ℕ) :
    ∑ j ∈ Finset.range (q + 2),
        eulerianNumber (n + 1) j * Nat.choose (n + 1 + (q + 1) - j) (n + 1) =
      Nat.choose (n + 1 + (q + 1)) (n + 1) * eulerianNumber n 0 +
        (∑ k ∈ Finset.range (q + 1),
          ((k + 2) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1)) *
            eulerianNumber n (k + 1) +
        ∑ k ∈ Finset.range (q + 1),
          ((n - k) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1)) *
            eulerianNumber n k) := by
  have hrhs0 : eulerianNumber (n + 1) 0 * Nat.choose (n + 1 + (q + 1) - 0) (n + 1) =
      Nat.choose (n + 1 + (q + 1)) (n + 1) * eulerianNumber n 0 := by simp
  rw [Finset.sum_range_succ', add_comm _ (eulerianNumber (n + 1) 0 * _), hrhs0]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eulerianNumber_succ_succ]
  ring

private theorem worpitzky_succ_mid_sum (n q : ℕ) :
    ∑ k ∈ Finset.range q,
        ((k + 2) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1)) *
          eulerianNumber n (k + 1) +
      ∑ k ∈ Finset.range q,
        ((n - (k + 1)) * Nat.choose (n + 1 + (q + 1) - (k + 2)) (n + 1)) *
          eulerianNumber n (k + 1) =
      ∑ k ∈ Finset.range q,
        (q + 2) * (eulerianNumber n (k + 1) * Nat.choose (n + (q + 1) - (k + 1)) n) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstep := worpitzky_step_term n (q + 1) (k + 1)
  have hi2 : n + 1 + (q + 1) - (k + 2) = n + (q + 1) - (k + 1) := by omega
  rw [hi2, ← Nat.add_mul]
  exact hstep

private theorem worpitzky_succ_sum (n q : ℕ) :
    ∑ j ∈ Finset.range (q + 2),
        (q + 2) * (eulerianNumber n j * Nat.choose (n + (q + 1) - j) n) =
      ∑ j ∈ Finset.range (q + 2),
        eulerianNumber (n + 1) j * Nat.choose (n + 1 + (q + 1) - j) (n + 1) := by
  have hlhs : ∑ j ∈ Finset.range (q + 2),
        (q + 2) * (eulerianNumber n j * Nat.choose (n + (q + 1) - j) n) =
      (q + 2) * (eulerianNumber n 0 * Nat.choose (n + (q + 1)) n) +
        (∑ k ∈ Finset.range q,
          (q + 2) * (eulerianNumber n (k + 1) * Nat.choose (n + (q + 1) - (k + 1)) n) +
          (q + 2) * (eulerianNumber n (q + 1) * Nat.choose n n)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, Nat.add_sub_cancel]
    ring
  rw [hlhs, worpitzky_succ_rhs_split, Finset.sum_range_succ (fun k =>
      ((k + 2) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1)) * eulerianNumber n (k + 1)),
    Finset.sum_range_succ' (fun k =>
      ((n - k) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1)) * eulerianNumber n k) q]
  have h0 : Nat.choose (n + 1 + (q + 1)) (n + 1) * eulerianNumber n 0 +
      ((n - 0) * Nat.choose (n + 1 + (q + 1) - 1) (n + 1)) * eulerianNumber n 0 =
      (q + 2) * (eulerianNumber n 0 * Nat.choose (n + (q + 1)) n) := by
    have hidx : n + 1 + (q + 1) - 1 = n + (q + 1) := by omega
    simpa [hidx] using worpitzky_step_term n (q + 1) 0
  have hlast : ((q + 2) * Nat.choose (n + 1 + (q + 1) - (q + 1)) (n + 1)) *
      eulerianNumber n (q + 1) =
      (q + 2) * (eulerianNumber n (q + 1) * Nat.choose n n) := by
    have hsub : n + 1 + (q + 1) - (q + 1) = n + 1 := by omega
    rw [hsub, Nat.choose_self, Nat.choose_self]
    ring
  rw [← h0, ← worpitzky_succ_mid_sum, ← hlast]
  simp only [Nat.sub_zero, zero_add]
  ring

/-- Worpitzky's identity:
`(q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), A(n, j) * Nat.choose (n + q - j) n`. -/
theorem worpitzky (n q : ℕ) :
    (q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), eulerianNumber n j * Nat.choose (n + q - j) n := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.sum_range_succ']
    simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    cases q with
    | zero => simp
    | succ q => exact worpitzky_succ_sum n q

/-- Closed form for `A(n, 1) = 2 ^ n - n - 1`. -/
@[simp]
theorem eulerianNumber_one (n : ℕ) : eulerianNumber n 1 = 2 ^ n - n - 1 := by
  have hw := worpitzky n 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hw
  simp only [Nat.sub_zero, Nat.add_sub_cancel, eulerianNumber_at_zero, Nat.one_mul,
    Nat.choose_succ_self_right, Nat.choose_self, Nat.mul_one] at hw
  have h1 : eulerianNumber n 1 = 2 ^ n - (n + 1) := Nat.eq_sub_of_add_eq' hw.symm
  rw [h1, Nat.sub_sub]

/-- An Eulerian number `A(n, q)` is positive if and only if `q ≤ n - 1`. -/
theorem eulerianNumber_pos_iff {n q : ℕ} : 0 < eulerianNumber n q ↔ q ≤ n - 1 := by
  refine ⟨fun hpos => ?_, fun hle => ?_⟩
  · by_contra hgt
    rw [not_le] at hgt
    exact hpos.ne' (eulerianNumber_eq_zero_of_sub_one_lt hgt)
  · induction n generalizing q with
    | zero =>
      obtain rfl : q = 0 := by omega
      simp
    | succ n ih =>
      cases q with
      | zero => simp
      | succ k =>
        rw [eulerianNumber_succ_succ]
        have hk : k ≤ n - 1 := by omega
        have hpos := ih hk
        have hnk : 0 < n - k := by omega
        positivity

/-- An Eulerian number `A(n, q)` vanishes if and only if `n - 1 < q`. -/
theorem eulerianNumber_eq_zero_iff {n q : ℕ} : eulerianNumber n q = 0 ↔ n - 1 < q := by
  have h := @eulerianNumber_pos_iff n q
  omega

/-- For `q < n`, the Eulerian number `A(n, q)` is positive. -/
theorem eulerianNumber_pos_of_lt {n q : ℕ} (hq : q < n) : 0 < eulerianNumber n q :=
  eulerianNumber_pos_iff.2 (by omega)

/-- Unimodality on the rising half of each Eulerian row:
`A(n, q) ≤ A(n, q + 1)` whenever `2 * (q + 1) ≤ n`. -/
theorem eulerianNumber_le_succ_of_two_mul_le {n q : ℕ} (hq : 2 * (q + 1) ≤ n) :
    eulerianNumber n q ≤ eulerianNumber n (q + 1) := by
  induction n generalizing q with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hq with heq | hlt
    · have hsym := eulerianNumber_symm (n := m + 1) (q := q) (by omega)
      have hidx : m + 1 - 1 - q = q + 1 := by omega
      rw [hidx] at hsym
      exact hsym.symm.le
    · cases q with
      | zero =>
        rw [eulerianNumber_at_zero, eulerianNumber_one]
        have hm : 2 ≤ m := by omega
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
        have hpow : ∀ r : ℕ, r + 5 ≤ 2 ^ (r + 3) := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ihk =>
            rw [show k + 1 + 3 = (k + 3) + 1 from by omega, pow_succ']
            linarith
        have hpowr := hpow r
        rw [show r + 2 + 1 = r + 3 from by omega]
        omega
      | succ k =>
        rw [eulerianNumber_succ_succ, eulerianNumber_succ_succ]
        have h1 : eulerianNumber m k ≤ eulerianNumber m (k + 1) := ih (by omega)
        have h2 : eulerianNumber m (k + 1) ≤ eulerianNumber m (k + 2) := ih (by omega)
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub]
        nlinarith

/-- Monotonicity on the rising half of an Eulerian row:
`A(n, i) ≤ A(n, j)` whenever `i ≤ j` and `2 * j ≤ n`. -/
theorem eulerianNumber_le_of_le_of_two_mul_le {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    eulerianNumber n i ≤ eulerianNumber n j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (eulerianNumber_le_succ_of_two_mul_le hj)

/-- Monotonicity on the falling half of an Eulerian row:
`A(n, j) ≤ A(n, i)` whenever `i ≤ j` and `n ≤ 2 * i + 2`. -/
theorem eulerianNumber_le_of_le_of_le_two_mul_add_two {n i j : ℕ} (hij : i ≤ j)
    (hi : n ≤ 2 * i + 2) : eulerianNumber n j ≤ eulerianNumber n i := by
  by_cases hjn : j < n
  · have hin : i < n := hij.trans_lt hjn
    rw [← eulerianNumber_symm hjn, ← eulerianNumber_symm hin]
    exact eulerianNumber_le_of_le_of_two_mul_le (by omega) (by omega)
  · rw [not_lt] at hjn
    cases n with
    | zero =>
      cases j with
      | zero =>
        obtain rfl : i = 0 := by omega
        exact le_rfl
      | succ k => simp
    | succ m =>
      rw [eulerianNumber_eq_zero_of_le (Nat.succ_pos m) hjn]
      exact Nat.zero_le _

/-- Exponential upper bound `A(n, q) ≤ (q + 1) ^ n`. -/
theorem eulerianNumber_le_add_one_pow (n q : ℕ) : eulerianNumber n q ≤ (q + 1) ^ n := by
  rw [worpitzky n q]
  have hmem : q ∈ Finset.range (q + 1) := Finset.mem_range.2 (Nat.lt_succ_self q)
  have hle := Finset.single_le_sum
    (f := fun j => eulerianNumber n j * Nat.choose (n + q - j) n)
    (fun _ _ => Nat.zero_le _) hmem
  simpa using hle

/-- Factorial upper bound `A(n, q) ≤ n!`. -/
theorem eulerianNumber_le_factorial (n q : ℕ) : eulerianNumber n q ≤ Nat.factorial n := by
  by_cases hq : q ≤ n
  · rw [← sum_range_eulerianNumber n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  · rw [eulerianNumber_eq_zero_of_sub_one_lt (by omega)]
    exact Nat.zero_le _

private theorem choose_add_sub_le_mul (n q j : ℕ) (hjq : j < q) :
    Nat.choose (n + q - j) n ≤ (n + 1) * Nat.choose (n + q - 1 - j) n := by
  let m := n + q - 1 - j
  have hm : m + 1 = n + q - j := by omega
  have hmul := Nat.choose_mul_succ_eq m n
  have hmn : m + 1 - n = q - j := by omega
  have h1 : (n + q - j).choose n * (q - j) = m.choose n * (m + 1) := by
    rw [← hm, ← hmn]
    exact hmul.symm
  have h2 : m + 1 ≤ (n + 1) * (q - j) := by
    have hpos : 1 ≤ q - j := by omega
    have hm2 : m + 1 = n + (q - j) := by omega
    rw [hm2]
    nlinarith
  have h3 : (n + q - j).choose n * (q - j) ≤ ((n + 1) * m.choose n) * (q - j) :=
    calc
      (n + q - j).choose n * (q - j) = m.choose n * (m + 1) := h1
      _ ≤ m.choose n * ((n + 1) * (q - j)) := Nat.mul_le_mul_left _ h2
      _ = ((n + 1) * m.choose n) * (q - j) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-- Natural-number lower bound `(q + 1) ^ n ≤ (n + 1) * q ^ n + A(n, q)`. -/
theorem add_one_pow_le_add_eulerianNumber (n q : ℕ) :
    (q + 1) ^ n ≤ (n + 1) * q ^ n + eulerianNumber n q := by
  cases q with
  | zero =>
    simp only [zero_add, one_pow, eulerianNumber_at_zero]
    omega
  | succ q =>
    rw [worpitzky n (q + 1), Finset.sum_range_succ, Nat.add_sub_cancel, Nat.choose_self,
      Nat.mul_one]
    refine Nat.add_le_add_right ?_ _
    calc
      ∑ j ∈ Finset.range (q + 1), eulerianNumber n j * Nat.choose (n + (q + 1) - j) n
          ≤ ∑ j ∈ Finset.range (q + 1),
              eulerianNumber n j * ((n + 1) * Nat.choose (n + (q + 1) - 1 - j) n) := by
        refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
        exact choose_add_sub_le_mul n (q + 1) j (Finset.mem_range.1 hj)
      _ = (n + 1) * ∑ j ∈ Finset.range (q + 1),
            eulerianNumber n j * Nat.choose (n + q - j) n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          have hsub : n + (q + 1) - 1 - j = n + q - j := by omega
          rw [hsub]
          ring
      _ = (n + 1) * (q + 1) ^ n := by rw [← worpitzky n q]

/-- Integer lower bound `(q + 1) ^ n - (n + 1) * q ^ n ≤ A(n, q)`. -/
theorem sub_le_eulerianNumber (n q : ℕ) :
    ((q + 1 : ℤ) ^ n - (n + 1 : ℤ) * (q : ℤ) ^ n) ≤ (eulerianNumber n q : ℤ) := by
  have h : ((q + 1 : ℕ) ^ n : ℤ) ≤ (((n + 1) * q ^ n + eulerianNumber n q : ℕ) : ℤ) :=
    Int.ofNat_le.2 (add_one_pow_le_add_eulerianNumber n q)
  push_cast at h
  linarith

private theorem coeff_X_mul_derivative (P : Polynomial ℤ) (k : ℕ) :
    (Polynomial.X * P.derivative).coeff k = (k : ℤ) * P.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- The `q`-th coefficient of `TauCeti.eulerianPolynomial n` is `eulerianNumber n q`. -/
theorem coeff_eulerianPolynomial (n q : ℕ) :
    (eulerianPolynomial n).coeff q = (eulerianNumber n q : ℤ) := by
  induction n generalizing q with
  | zero =>
    rw [eulerianPolynomial_zero, Polynomial.coeff_one]
    cases q <;> simp
  | succ n ih =>
    cases q with
    | zero =>
      rw [eulerianPolynomial_succ, eulerianNumber_at_zero]
      simp [ih 0]
    | succ k =>
      rw [eulerianPolynomial_succ, eulerianNumber_succ_succ]
      have hring : Polynomial.X * (1 - Polynomial.X) * (eulerianPolynomial n).derivative =
          Polynomial.X * (eulerianPolynomial n).derivative -
            Polynomial.X * (Polynomial.X * (eulerianPolynomial n).derivative) := by ring
      have hlin :
          ((1 + Polynomial.C (n : ℤ) * Polynomial.X) * eulerianPolynomial n +
              Polynomial.X * (1 - Polynomial.X) * (eulerianPolynomial n).derivative).coeff
              (k + 1) =
            (k + 2 : ℤ) * (eulerianPolynomial n).coeff (k + 1) +
              ((n : ℤ) - k) * (eulerianPolynomial n).coeff k := by
        rw [hring]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, one_add_mul, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
          coeff_X_mul_derivative]
        ring
      rw [hlin, ih (k + 1), ih k]
      by_cases hkn : k ≤ n
      · have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Int.ofNat_sub hkn
        push_cast
        rw [hsub]
      · have hzero : eulerianNumber n k = 0 := by
          cases n with
          | zero =>
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact eulerianNumber_zero_succ m
          | succ m =>
            exact eulerianNumber_eq_zero_of_le (Nat.succ_pos m) (by omega)
        have hnk : n - k = 0 := by omega
        simp [hzero, hnk]

/-- Expansion of `TauCeti.eulerianPolynomial n` in terms of `eulerianNumber n q`. -/
theorem eulerianPolynomial_eq_sum (n : ℕ) :
    eulerianPolynomial n =
      ∑ q ∈ Finset.range (n + 1), Polynomial.C (eulerianNumber n q : ℤ) * Polynomial.X ^ q := by
  ext q
  rw [coeff_eulerianPolynomial, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hq : q < n + 1
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.2 hq) hnot
  · rw [Finset.sum_eq_zero]
    · have hzero : eulerianNumber n q = 0 := eulerianNumber_eq_zero_of_sub_one_lt (by omega)
      simp [hzero]
    · intro b hb
      have hb' := Finset.mem_range.1 hb
      have hne : b ≠ q := by omega
      simp [hne.symm]

section Checks

example : eulerianNumber 2 0 = 1 := by simp
example : eulerianNumber 2 1 = 1 := by simp
example : eulerianNumber 3 1 = 4 := by simp
example : eulerianNumber 4 1 = 11 := by simp
example : eulerianNumber 4 2 = 11 := by
  have := eulerianNumber_symm (n := 4) (q := 1) (by omega)
  simpa using this
example : eulerianNumber 5 1 = 26 := by simp
example : eulerianNumber 5 2 = 66 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, eulerianNumber_succ_succ]
  have h42 : eulerianNumber 4 2 = 11 := by
    have := eulerianNumber_symm (n := 4) (q := 1) (by omega)
    simpa using this
  simp [h42]

end Checks

end TauCeti
