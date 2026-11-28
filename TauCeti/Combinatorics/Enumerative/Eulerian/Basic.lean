/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.RingTheory.Polynomial.Eulerian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Fin

/-!
# Eulerian numbers and basic identities

This file defines the descent and ascent counts of permutations of `Fin n` and the
descent-indexed Eulerian numbers `TauCeti.eulerianNumber n q`, counting permutations of `Fin n`
with `q` descents.

Use the counting definition `TauCeti.eulerianNumber` (via `Equiv.Perm.descentCount` and
`Equiv.Perm.ascentCount`) for permutation and bijection arguments such as row sums, reversal
symmetry, and the insertion recurrence; use the fast row-based recurrence `TauCeti.eulerianRec`
(via `TauCeti.eulerianNumber_eq_eulerianRec`) to evaluate entries without enumerating permutations
in `decide`-based finite checks; and use the coefficient bridge `TauCeti.eulerianPolynomial_coeff`
to transfer identities between Eulerian numbers and `TauCeti.eulerianPolynomial`.

By convention, `eulerianNumber 0 0 = 1` and `eulerianNumber 0 (q + 1) = 0`, while for `n ≥ 1`,
`eulerianNumber n q = 0` for `q ≥ n`. This matches Stanley's `A(n, q + 1)` for `n ≥ 1` (whereas
Stanley sets `A(0, k) = δ_{0, k}` separately at `n = 0`, matching `eulerianNumber 0 k`),
Lawrence–Sawin's `A(n, q)` (extended by zero outside `0 ≤ q < n` for `n ≥ 1`), and the
coefficients of `TauCeti.eulerianPolynomial n`.

## Main definitions

* `Equiv.Perm.descentCount`: the number of positions `i` with `i + 1 < n` and `σ (i + 1) < σ i`.
* `Equiv.Perm.ascentCount`: the number of positions `i` with `i + 1 < n` and `σ i < σ (i + 1)`.
* `TauCeti.eulerianNumber`: `eulerianNumber n q` is the number of permutations of `Fin n` with
  `q` descents.
* `TauCeti.eulerianRec`: the computable row-based Pascal recurrence agreeing with `eulerianNumber`.

## Main results

* `TauCeti.sum_range_eulerianNumber`: `∑ q ∈ Finset.range (n + 1), eulerianNumber n q = n !`.
* `TauCeti.eulerianNumber_symm`: `eulerianNumber n q = eulerianNumber n (n - 1 - q)` for `q < n`.
* `TauCeti.eulerianNumber_succ_succ`:
  `eulerianNumber (n + 1) (q + 1) =`
  `(q + 2) * eulerianNumber n (q + 1) + (n - q) * eulerianNumber n q`.
* `TauCeti.pow_eq_sum_eulerianNumber_mul_choose` (Worpitzky's identity):
  `(q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), eulerianNumber n j * (n + q - j).choose n`.
* `TauCeti.eulerianNumber_one_right`: `eulerianNumber n 1 = 2 ^ n - n - 1`.
* `TauCeti.eulerianPolynomial_coeff`: `(eulerianPolynomial n).coeff q = eulerianNumber n q`.
* `TauCeti.eulerianNumber_monotoneOn`, `TauCeti.eulerianNumber_antitoneOn`: unimodality of the
  rows of Eulerian numbers.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §1.4, Propositions 1.4.3–1.4.4,
  and Exercise 1.50(e).
* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  Annals of Mathematics 202 (2025), §3 and Appendix B–C.
-/

public section

open Finset

namespace Equiv.Perm

/-- The number of descents of a permutation `σ` of `Fin n`, i.e., positions `i` with
`i + 1 < n` and `σ (i + 1) < σ i`. -/
def descentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    if h : i.val + 1 < n then σ ⟨i.val + 1, h⟩ < σ i else False).card

/-- The number of ascents of a permutation `σ` of `Fin n`, i.e., positions `i` with
`i + 1 < n` and `σ i < σ (i + 1)`. -/
def ascentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    if h : i.val + 1 < n then σ i < σ ⟨i.val + 1, h⟩ else False).card

/-- Defining filtered-cardinality formula for `Equiv.Perm.descentCount`. -/
theorem descentCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount =
      (Finset.univ.filter fun i : Fin n =>
        if h : i.val + 1 < n then σ ⟨i.val + 1, h⟩ < σ i else False).card := by
  rw [descentCount]

/-- Defining filtered-cardinality formula for `Equiv.Perm.ascentCount`. -/
theorem ascentCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ascentCount =
      (Finset.univ.filter fun i : Fin n =>
        if h : i.val + 1 < n then σ i < σ ⟨i.val + 1, h⟩ else False).card := by
  rw [ascentCount]

/-- Any permutation of `Fin 0` has zero descents. -/
@[simp]
theorem descentCount_zero (σ : Equiv.Perm (Fin 0)) : σ.descentCount = 0 := by
  simp [descentCount]

/-- Any permutation of `Fin 0` has zero ascents. -/
@[simp]
theorem ascentCount_zero (σ : Equiv.Perm (Fin 0)) : σ.ascentCount = 0 := by
  simp [ascentCount]

/-- Any permutation of `Fin 1` has zero descents. -/
@[simp]
theorem descentCount_one (σ : Equiv.Perm (Fin 1)) : σ.descentCount = 0 := by
  simp [descentCount]

/-- Any permutation of `Fin 1` has zero ascents. -/
@[simp]
theorem ascentCount_one (σ : Equiv.Perm (Fin 1)) : σ.ascentCount = 0 := by
  simp [ascentCount]

/-- The identity permutation of `Fin n` has zero descents. -/
@[simp]
theorem descentCount_one_perm (n : ℕ) : (1 : Equiv.Perm (Fin n)).descentCount = 0 := by
  rw [descentCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  split_ifs with h
  · simp [Fin.lt_def]
  · simp

private lemma card_adjacent_filter {n : ℕ} (P : Fin (n + 1) → Fin (n + 1) → Prop)
    [DecidableRel P] :
    (Finset.univ.filter fun i : Fin (n + 1) =>
      if h : i.val + 1 < n + 1 then P i ⟨i.val + 1, h⟩ else False).card =
      (Finset.univ.filter fun i : Fin n => P i.castSucc i.succ).card := by
  have hset :
      (Finset.univ.filter fun i : Fin (n + 1) =>
        if h : i.val + 1 < n + 1 then P i ⟨i.val + 1, h⟩ else False) =
      (Finset.univ.filter fun i : Fin n => P i.castSucc i.succ).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      split_ifs with h
      · rfl
      · exact absurd (Nat.succ_lt_succ j.isLt) h
  rw [hset, Finset.card_map]

/-- Adjacent-position formula for the descent count of a permutation of `Fin (n + 1)`:
`σ.descentCount` is the number of `i : Fin n` with `σ i.succ < σ i.castSucc`. -/
theorem descentCount_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.descentCount = (Finset.univ.filter fun i : Fin n => σ i.succ < σ i.castSucc).card := by
  rw [descentCount]
  exact card_adjacent_filter fun a b => σ b < σ a

/-- Adjacent-position formula for the ascent count of a permutation of `Fin (n + 1)`:
`σ.ascentCount` is the number of `i : Fin n` with `σ i.castSucc < σ i.succ`. -/
theorem ascentCount_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.ascentCount = (Finset.univ.filter fun i : Fin n => σ i.castSucc < σ i.succ).card := by
  rw [ascentCount]
  exact card_adjacent_filter fun a b => σ a < σ b

/-- Every adjacent pair `(i, i + 1)` in `Fin n` is either a descent or an ascent of `σ`, so
`σ.descentCount + σ.ascentCount = n - 1` (including `0 + 0 = 0 - 1` when `n = 0`). -/
theorem descentCount_add_ascentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount + σ.ascentCount = n - 1 := by
  rcases n with _ | m
  · simp
  · rw [descentCount_succ, ascentCount_succ, Nat.succ_sub_one]
    have hdisj : _root_.Disjoint
        (Finset.univ.filter fun i : Fin m => σ i.succ < σ i.castSucc)
        (Finset.univ.filter fun i : Fin m => σ i.castSucc < σ i.succ) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact lt_asymm h1 h2
    have hunion :
        (Finset.univ.filter fun i : Fin m => σ i.succ < σ i.castSucc) ∪
          (Finset.univ.filter fun i : Fin m => σ i.castSucc < σ i.succ) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (σ.injective.ne i.castSucc_lt_succ.ne')
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- A permutation of a nonempty `Fin n` has strictly fewer than `n` descents. -/
theorem descentCount_lt_of_pos {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    σ.descentCount < n := by
  have h := descentCount_add_ascentCount σ
  omega

/-- Every permutation of `Fin n` has at most `n - 1` descents (including `0 ≤ 0 - 1` when `n = 0`).
-/
theorem descentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.descentCount ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.le_pred_of_lt (descentCount_lt_of_pos hn σ)

/-- A permutation of a nonempty `Fin n` has strictly fewer than `n` ascents. -/
theorem ascentCount_lt_of_pos {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    σ.ascentCount < n := by
  have h := descentCount_add_ascentCount σ
  omega

/-- Every permutation of `Fin n` has at most `n - 1` ascents (including `0 ≤ 0 - 1` when `n = 0`).
-/
theorem ascentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.ascentCount ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.le_pred_of_lt (ascentCount_lt_of_pos hn σ)

/-- The identity permutation of `Fin n` has `n - 1` ascents. -/
@[simp]
theorem ascentCount_one_perm (n : ℕ) : (1 : Equiv.Perm (Fin n)).ascentCount = n - 1 := by
  have h := descentCount_add_ascentCount (1 : Equiv.Perm (Fin n))
  simpa using h

/-- The identity permutation is the unique permutation of `Fin n` with zero descents. -/
@[simp]
theorem descentCount_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount = 0 ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ descentCount_one_perm n⟩
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · rw [descentCount_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    have hmono : Monotone σ := by
      refine Fin.monotone_iff_le_succ.mpr fun i => ?_
      exact not_lt.mp (h (Finset.mem_univ i))
    ext x
    exact congrArg Fin.val ((hmono.strictMono_of_injective σ.injective).apply_eq (x := x))

/-- Position reversal (`σ * Fin.revPerm`, reversing the one-line order of entries `i ↦ σ i.rev`)
turns descents of `σ` into ascents, so `(σ * Fin.revPerm).descentCount = σ.ascentCount`. -/
@[simp]
theorem descentCount_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).descentCount = σ.ascentCount := by
  rcases n with _ | m
  · simp
  · rw [descentCount_succ, ascentCount_succ]
    refine Finset.card_equiv (Fin.revPerm (n := m)) fun i => ?_
    simp [Equiv.Perm.mul_apply, Fin.rev_succ, Fin.rev_castSucc]

/-- Value complementation (`Fin.revPerm * σ`, replacing each value `σ i` by `n - 1 - σ i`) turns
descents of `σ` into ascents, so `(Fin.revPerm * σ).descentCount = σ.ascentCount`. -/
@[simp]
theorem descentCount_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm * σ).descentCount = σ.ascentCount := by
  rcases n with _ | m
  · simp
  · rw [descentCount_succ, ascentCount_succ]
    congr 1
    ext i
    simp [Fin.rev_lt_rev]

private lemma revPerm_mul_revPerm (n : ℕ) :
    (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
  ext x; simp

/-- Position reversal turns ascents of `σ` into descents, so
`(σ * Fin.revPerm).ascentCount = σ.descentCount`. -/
@[simp]
theorem ascentCount_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).ascentCount = σ.descentCount := by
  have h := descentCount_mul_revPerm (σ * Fin.revPerm)
  rw [mul_assoc, revPerm_mul_revPerm, mul_one] at h
  exact h.symm

/-- Value complementation turns ascents of `σ` into descents, so
`(Fin.revPerm * σ).ascentCount = σ.descentCount`. -/
@[simp]
theorem ascentCount_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm * σ).ascentCount = σ.descentCount := by
  have h := descentCount_revPerm_mul (Fin.revPerm * σ)
  rw [← mul_assoc, revPerm_mul_revPerm, one_mul] at h
  exact h.symm

/-- The reversal permutation `Fin.revPerm` is the unique permutation of `Fin n` with zero
ascents. -/
@[simp]
theorem ascentCount_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ascentCount = 0 ↔ σ = Fin.revPerm := by
  rw [← descentCount_mul_revPerm, descentCount_eq_zero_iff]
  constructor
  · intro h
    calc
      σ = (σ * Fin.revPerm) * Fin.revPerm := by rw [mul_assoc, revPerm_mul_revPerm, mul_one]
      _ = Fin.revPerm := by rw [h, one_mul]
  · intro h
    rw [h, revPerm_mul_revPerm]

/-! ### Inserting `Fin.last n` via `Equiv.Perm.snocFin` -/

private lemma snocFin_inv_self {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.snocFin p σ⁻¹)⁻¹ p = Fin.last n :=
  Equiv.Perm.snocFin_symm_self p σ⁻¹

private lemma snocFin_inv_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : (Equiv.Perm.snocFin p σ⁻¹)⁻¹ (p.succAbove i) = (σ i).castSucc := by
  simpa using Equiv.Perm.snocFin_symm_succAbove p σ⁻¹ (σ i)

private lemma descentCount_snocFin_inv_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    ((Equiv.Perm.snocFin 0 σ⁻¹)⁻¹).descentCount = σ.descentCount + 1 := by
  rw [descentCount_succ, descentCount_succ]
  have hsplit : (Finset.univ.filter fun i : Fin (m + 1) =>
      (Equiv.Perm.snocFin 0 σ⁻¹)⁻¹ i.succ <
        (Equiv.Perm.snocFin 0 σ⁻¹)⁻¹ i.castSucc) =
      insert 0 ((Finset.univ.filter fun j : Fin m => σ j.succ < σ j.castSucc).map
        (Fin.succEmb m)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_zero,
        snocFin_inv_self, Fin.succ_zero_eq_one, Finset.mem_insert, true_or, iff_true]
      have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 2)).succAbove 0 := by
        rw [Fin.succAbove_zero]; rfl
      rw [h1, snocFin_inv_succAbove]
      exact Fin.castSucc_lt_last _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.succ_ne_zero, false_or, Finset.mem_map]
      have h1 : j.succ.succ = (0 : Fin (m + 2)).succAbove j.succ := by rw [Fin.succAbove_zero]
      have h2 : j.succ.castSucc = (0 : Fin (m + 2)).succAbove j.castSucc := by
        rw [Fin.succAbove_zero]; exact Fin.ext rfl
      rw [h1, h2, snocFin_inv_succAbove, snocFin_inv_succAbove, Fin.castSucc_lt_castSucc_iff]
      constructor
      · intro h; exact ⟨j, h, rfl⟩
      · rintro ⟨a, ha, hae⟩
        have hja : a = j := Fin.succ_inj.mp hae
        subst hja; exact ha
  rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

private lemma descentCount_snocFin_inv_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    ((Equiv.Perm.snocFin (Fin.last (m + 1)) σ⁻¹)⁻¹).descentCount = σ.descentCount := by
  rw [descentCount_succ, descentCount_succ]
  have hsplit : (Finset.univ.filter fun i : Fin (m + 1) =>
      (Equiv.Perm.snocFin (Fin.last (m + 1)) σ⁻¹)⁻¹ i.succ <
        (Equiv.Perm.snocFin (Fin.last (m + 1)) σ⁻¹)⁻¹ i.castSucc) =
      (Finset.univ.filter fun j : Fin m => σ j.succ < σ j.castSucc).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_last,
        snocFin_inv_self, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro h; exact absurd h (not_lt_of_ge (Fin.le_last _))
      · rintro ⟨j, _, hj⟩; exact absurd hj (Fin.castSucc_lt_last _).ne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      have h1 : j.castSucc.succ = (Fin.last (m + 1)).succAbove j.succ := by
        rw [Fin.succAbove_last]; exact Fin.ext rfl
      have h2 : j.castSucc.castSucc = (Fin.last (m + 1)).succAbove j.castSucc := by
        rw [Fin.succAbove_last]
      rw [h1, h2, snocFin_inv_succAbove, snocFin_inv_succAbove, Fin.castSucc_lt_castSucc_iff]
  rw [hsplit, Finset.card_map]

private lemma descent_snocFin_succ_castSucc_iff {m : ℕ} (k : Fin m)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    ((Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹ (k.castSucc.succAbove j).succ <
      (Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹ (k.castSucc.succAbove j).castSucc) ↔
      if j = k then True else σ j.succ < σ j.castSucc := by
  set p : Fin (m + 2) := k.succ.castSucc
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have hlt : j.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hjk
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have h1 : (j.castSucc : Fin (m + 1)).castSucc = p.succAbove j.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      exact Fin.lt_def.mpr (Nat.lt_succ_of_lt (Fin.lt_def.mp hjk))
    have h2 : (j.castSucc : Fin (m + 1)).succ = p.succAbove j.succ := by
      rw [Fin.succAbove_of_castSucc_lt]
      · exact Fin.ext rfl
      · exact Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hjk))
    simp only [hjk.ne, ↓reduceIte]
    rw [h1, h2, snocFin_inv_succAbove, snocFin_inv_succAbove, Fin.castSucc_lt_castSucc_iff]
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
    have hk1 : (j.succ : Fin (m + 1)).castSucc = p := Fin.ext rfl
    have hk2 : (j.succ : Fin (m + 1)).succ = p.succAbove j.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
    simp only [↓reduceIte, hk1, hk2, snocFin_inv_self, snocFin_inv_succAbove, Fin.castSucc_lt_last]
  · have hle : k.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hjk.le
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have h1 : (j.succ : Fin (m + 1)).castSucc = p.succAbove j.castSucc := by
      rw [Fin.succAbove_of_le_castSucc]
      · exact Fin.ext rfl
      · exact Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjk))
    have h2 : (j.succ : Fin (m + 1)).succ = p.succAbove j.succ := by
      rw [Fin.succAbove_of_le_castSucc]
      exact Fin.le_def.mpr (Nat.le_succ_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hjk)))
    simp only [hjk.ne', ↓reduceIte]
    rw [h1, h2, snocFin_inv_succAbove, snocFin_inv_succAbove, Fin.castSucc_lt_castSucc_iff]

private lemma not_descent_snocFin_succ_castSucc_castSucc {m : ℕ} (k : Fin m)
    (σ : Equiv.Perm (Fin (m + 1))) :
    ¬ ((Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹ (k.castSucc : Fin (m + 1)).succ <
        (Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹ (k.castSucc : Fin (m + 1)).castSucc) := by
  set p : Fin (m + 2) := k.succ.castSucc
  have hk1 : (k.castSucc : Fin (m + 1)).succ = p := Fin.ext rfl
  have hk2 : (k.castSucc : Fin (m + 1)).castSucc = p.succAbove k.castSucc := by
    rw [Fin.succAbove_of_castSucc_lt]; exact Fin.lt_def.mpr (by simp [p])
  rw [hk1, hk2, snocFin_inv_self, snocFin_inv_succAbove]
  exact not_lt_of_ge (Fin.le_last _)

private lemma filter_descent_snocFin_succ_castSucc {m : ℕ} (k : Fin m)
    (σ : Equiv.Perm (Fin (m + 1))) :
    (Finset.univ.filter fun i : Fin (m + 1) =>
      (Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹ i.succ <
        (Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹ i.castSucc) =
      (Finset.univ.filter fun j : Fin m =>
        if j = k then True else σ j.succ < σ j.castSucc).map k.castSucc.succAboveEmb := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.succAboveEmb_apply]
  constructor
  · intro hi
    have hne : i ≠ k.castSucc := by
      rintro rfl
      exact not_descent_snocFin_succ_castSucc_castSucc k σ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, (descent_snocFin_succ_castSucc_iff k σ j).mp hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact (descent_snocFin_succ_castSucc_iff k σ j).mpr hj

private lemma descentCount_snocFin_inv_succ_castSucc {m : ℕ} (k : Fin m)
    (σ : Equiv.Perm (Fin (m + 1))) :
    ((Equiv.Perm.snocFin k.succ.castSucc σ⁻¹)⁻¹).descentCount =
      if σ k.succ < σ k.castSucc then σ.descentCount else σ.descentCount + 1 := by
  rw [descentCount_succ, descentCount_succ,
    filter_descent_snocFin_succ_castSucc, Finset.card_map]
  split_ifs with hkd
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hjk
    · subst hjk; exact iff_of_true trivial hkd
    · rfl
  · have hsplit : (Finset.univ.filter fun j : Fin m =>
        if j = k then True else σ j.succ < σ j.castSucc) =
        insert k (Finset.univ.filter fun j : Fin m => σ j.succ < σ j.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      split_ifs with hjk
      · subst hjk; simp
      · simp [hjk]
    rw [hsplit, Finset.card_insert_of_notMem (by simp [Finset.mem_filter, hkd])]

end Equiv.Perm

namespace TauCeti

/-- The descent-indexed Eulerian number `eulerianNumber n q`: the number of permutations of
`Fin n` having exactly `q` descents. By convention `eulerianNumber 0 0 = 1` and
`eulerianNumber 0 (q + 1) = 0`. -/
def eulerianNumber (n q : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.descentCount = q).card

/-- Defining filtered-cardinality formula for `TauCeti.eulerianNumber`. -/
theorem eulerianNumber_def (n q : ℕ) :
    eulerianNumber n q =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.descentCount = q).card := by
  rw [eulerianNumber]

/-- `eulerianNumber n q` also counts permutations of `Fin n` with `q` ascents. -/
theorem eulerianNumber_eq_card_ascentCount (n q : ℕ) :
    eulerianNumber n q =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.ascentCount = q).card := by
  rw [eulerianNumber]
  refine Finset.card_equiv (Equiv.mulRight (Fin.revPerm (n := n))) fun σ => ?_
  simp

/-- The zeroth row of Eulerian numbers: `eulerianNumber 0 q = if q = 0 then 1 else 0`. -/
@[simp]
theorem eulerianNumber_zero_left (q : ℕ) :
    eulerianNumber 0 q = if q = 0 then 1 else 0 := by
  rw [eulerianNumber]
  split_ifs with hq
  · subst hq; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _
    simp [Ne.symm hq]

/-- Base value `eulerianNumber 0 0 = 1`. -/
theorem eulerianNumber_zero_zero : eulerianNumber 0 0 = 1 := by simp

/-- Vanishing in the zeroth row: `eulerianNumber 0 (q + 1) = 0`. -/
theorem eulerianNumber_zero_succ (q : ℕ) : eulerianNumber 0 (q + 1) = 0 := by simp

/-- Exact vanishing bound for Eulerian numbers: `eulerianNumber n q = 0` whenever `n - 1 < q`. -/
theorem eulerianNumber_eq_zero_of_sub_one_lt {n q : ℕ} (hq : n - 1 < q) :
    eulerianNumber n q = 0 := by
  rw [eulerianNumber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  exact (lt_of_le_of_lt (Equiv.Perm.descentCount_le σ) hq).ne

/-- For `1 ≤ n ≤ q`, `eulerianNumber n q = 0`. -/
theorem eulerianNumber_eq_zero_of_le {n q : ℕ} (hn : 1 ≤ n) (hq : n ≤ q) :
    eulerianNumber n q = 0 :=
  eulerianNumber_eq_zero_of_sub_one_lt (by omega)

/-- For `n < q`, `eulerianNumber n q = 0`. -/
theorem eulerianNumber_eq_zero_of_lt {n q : ℕ} (hq : n < q) : eulerianNumber n q = 0 :=
  eulerianNumber_eq_zero_of_sub_one_lt (by omega)

/-- For `1 ≤ n`, `eulerianNumber n n = 0`. -/
@[simp]
theorem eulerianNumber_self {n : ℕ} (hn : 1 ≤ n) : eulerianNumber n n = 0 :=
  eulerianNumber_eq_zero_of_sub_one_lt (by omega)

/-- Every row starts with `eulerianNumber n 0 = 1`. -/
@[simp]
theorem eulerianNumber_zero_right (n : ℕ) : eulerianNumber n 0 = 1 := by
  rw [eulerianNumber]
  have h : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.descentCount = 0) = {1} := by
    ext σ; simp [Equiv.Perm.descentCount_eq_zero_iff]
  rw [h, Finset.card_singleton]

/-- Row sum of Eulerian numbers: `∑ q ∈ Finset.range (n + 1), eulerianNumber n q = n.factorial`. -/
theorem sum_range_eulerianNumber (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), eulerianNumber n q = n.factorial := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      σ.descentCount ∈ Finset.range (n + 1) := by
    intro σ _; rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Equiv.Perm.descentCount_lt_of_pos hn σ).trans (Nat.lt_succ_self n)
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Equiv.Perm (Fin n))) (Finset.range (n + 1)) (fun σ => σ.descentCount)
  rw [Finset.filter_true_of_mem hmaps, hcard] at hsum
  simpa [eulerianNumber] using hsum

/-- For `0 < n`, `∑ q ∈ Finset.range n, eulerianNumber n q = n.factorial`. -/
theorem sum_range_eulerianNumber_of_pos {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ Finset.range n, eulerianNumber n q = n.factorial := by
  rw [← sum_range_eulerianNumber n, Finset.sum_range_succ, eulerianNumber_self hn, add_zero]

/-- Symmetry of the Eulerian triangle: `A(n, q) = A(n, n - 1 - q)` for `q < n`. -/
theorem eulerianNumber_symm {n q : ℕ} (hq : q < n) :
    eulerianNumber n q = eulerianNumber n (n - 1 - q) := by
  rw [eulerianNumber_eq_card_ascentCount, eulerianNumber]
  congr 1; ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum := Equiv.Perm.descentCount_add_ascentCount σ
  omega

private lemma sum_univ_ite_zero {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (c : ℕ) :
    ∑ x : α, (if P x then c else 0) = c * (Finset.univ.filter P).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma eulerianNumber_succ_eq_sum_snocFin_fiber (m q : ℕ) :
    eulerianNumber (m + 2) (q + 1) =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        (Finset.univ.filter fun p : Fin (m + 2) =>
          ((Equiv.Perm.snocFin p σ⁻¹)⁻¹).descentCount = q + 1).card := by
  let e : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) :=
    (Equiv.prodCongr (Equiv.refl (Fin (m + 2))) (Equiv.inv (Equiv.Perm (Fin (m + 1))))).trans
      ((Equiv.Perm.snocFinEquiv (m + 1)).trans (Equiv.inv (Equiv.Perm (Fin (m + 2)))))
  rw [eulerianNumber, Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.card_filter]
  simp only [e, Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.inv_apply, Equiv.Perm.snocFinEquiv_apply]

private lemma sum_snocFin_mid_descentCount {m : ℕ} (q : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    ∑ k : Fin m, (if (if σ k.succ < σ k.castSucc then σ.descentCount
        else σ.descentCount + 1) = q + 1 then 1 else 0) =
      (if σ.descentCount = q + 1 then σ.descentCount else 0) +
        (if σ.descentCount = q then σ.ascentCount else 0) := by
  have hsplit_k : ∀ k : Fin m,
      (if (if σ k.succ < σ k.castSucc then σ.descentCount
        else σ.descentCount + 1) = q + 1 then (1 : ℕ) else 0) =
      (if σ k.succ < σ k.castSucc then (if σ.descentCount = q + 1 then 1 else 0) else 0) +
      (if σ k.castSucc < σ k.succ then (if σ.descentCount = q then 1 else 0) else 0) := by
    intro k
    rcases lt_or_gt_of_ne (σ.injective.ne k.castSucc_lt_succ.ne') with hlt | hgt
    · have hn : ¬ σ k.castSucc < σ k.succ := lt_asymm hlt
      simp only [hlt, ↓reduceIte, hn, add_zero]
    · have hn : ¬ σ k.succ < σ k.castSucc := lt_asymm hgt
      simp only [hn, ↓reduceIte, hgt, zero_add]
      split_ifs with h1 h2 <;> simp_all
  simp_rw [hsplit_k, Finset.sum_add_distrib]
  rw [sum_univ_ite_zero (fun k : Fin m => σ k.succ < σ k.castSucc),
    sum_univ_ite_zero (fun k : Fin m => σ k.castSucc < σ k.succ),
    ← Equiv.Perm.descentCount_succ, ← Equiv.Perm.ascentCount_succ]
  split_ifs <;> simp

private lemma card_snocFin_fiber_descentCount (m q : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (Finset.univ.filter fun p : Fin (m + 2) =>
      ((Equiv.Perm.snocFin p σ⁻¹)⁻¹).descentCount = q + 1).card =
      (if σ.descentCount = q + 1 then q + 2 else 0) +
        (if σ.descentCount = q then m + 1 - q else 0) := by
  have hcard_p : (Finset.univ.filter fun p : Fin (m + 2) =>
      ((Equiv.Perm.snocFin p σ⁻¹)⁻¹).descentCount = q + 1).card =
      (if σ.descentCount + 1 = q + 1 then 1 else 0) +
      (if σ.descentCount = q + 1 then 1 else 0) +
      ∑ k : Fin m, if (if σ k.succ < σ k.castSucc then σ.descentCount
          else σ.descentCount + 1) = q + 1 then 1 else 0 := by
    rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0' := congrArg (fun d => if d = q + 1 then 1 else 0)
      (Equiv.Perm.descentCount_snocFin_inv_zero σ)
    have hlast' := congrArg (fun d => if d = q + 1 then 1 else 0)
      (Equiv.Perm.descentCount_snocFin_inv_last σ)
    have hmid' : ∀ k : Fin m,
        (if ((Equiv.Perm.snocFin k.castSucc.succ σ⁻¹)⁻¹).descentCount = q + 1
          then 1 else 0) =
          if (if σ k.succ < σ k.castSucc then σ.descentCount else σ.descentCount + 1) = q + 1
            then 1 else 0 := by
      intro k
      rw [Fin.succ_castSucc, Equiv.Perm.descentCount_snocFin_inv_succ_castSucc]
    simp_rw [Fin.succ_last, h0', hlast', hmid']; ring
  rw [hcard_p, sum_snocFin_mid_descentCount]
  have htot := Equiv.Perm.descentCount_add_ascentCount σ
  rw [Nat.succ_sub_one] at htot
  split_ifs <;> omega

/-- The Pascal-style recurrence for Eulerian numbers:
`A(n + 1, q + 1) = (q + 2) * A(n, q + 1) + (n - q) * A(n, q)`. -/
theorem eulerianNumber_succ_succ (n q : ℕ) :
    eulerianNumber (n + 1) (q + 1) =
      (q + 2) * eulerianNumber n (q + 1) + (n - q) * eulerianNumber n q := by
  rcases n with _ | m
  · simp [eulerianNumber_eq_zero_of_le (by omega : 1 ≤ 1) (by omega : 1 ≤ q + 1)]
  · rw [eulerianNumber_succ_eq_sum_snocFin_fiber]
    simp_rw [card_snocFin_fiber_descentCount, Finset.sum_add_distrib, sum_univ_ite_zero]
    simp only [eulerianNumber_def]

/-- Computable row-based Pascal recurrence for `eulerianNumber n q`. -/
@[expose] def eulerianRec (n q : ℕ) : ℕ :=
  let nextRow (row : List ℕ) : List ℕ :=
    1 :: List.zipWith (fun k p => (k + 2) * p.1 + (row.length - 1 - k) * p.2)
      (List.range row.length) (List.zip (row.drop 1 ++ [0]) row)
  (Nat.rec (motive := fun _ => List ℕ) [1] (fun _ r => nextRow r) n).getD q 0

private def nextEulerianRow (row : List ℕ) : List ℕ :=
  1 :: List.zipWith (fun k p => (k + 2) * p.1 + (row.length - 1 - k) * p.2)
    (List.range row.length) (List.zip (row.drop 1 ++ [0]) row)

private def eulerianRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextEulerianRow (eulerianRow n)

private lemma eulerianRow_eq_rec (n : ℕ) :
    eulerianRow n = Nat.rec (motive := fun _ => List ℕ) [1] (fun _ r => nextEulerianRow r) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg nextEulerianRow ih

private lemma eulerianRow_length (n : ℕ) : (eulerianRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eulerianRow, nextEulerianRow, List.length_cons, List.length_zipWith,
      List.length_range, List.length_zip, List.length_append, List.length_drop, ih]
    omega

private lemma nextEulerianRow_getD_succ (row : List ℕ) (k : ℕ) :
    (nextEulerianRow row).getD (k + 1) 0 =
      if k < row.length then
        (k + 2) * row.getD (k + 1) 0 + (row.length - 1 - k) * row.getD k 0
      else 0 := by
  simp only [nextEulerianRow, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  have hlen_zip : (List.zipWith
      (fun j p => (j + 2) * p.1 + (row.length - 1 - j) * p.2)
      (List.range row.length) (List.zip (row.drop 1 ++ [0]) row)).length = row.length := by
    simp only [List.length_zipWith, List.length_range, List.length_zip, List.length_append,
      List.length_drop, List.length_singleton]
    omega
  split_ifs with hk
  · have hk' : k < (List.zipWith _ _ _).length := hlen_zip ▸ hk
    rw [List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_zipWith]
    simp only [List.getElem_range, List.getElem_zip]
    have hdrop : (row.drop 1 ++ [0])[k]'(by
        simp only [List.length_append, List.length_drop, List.length_singleton]; omega) =
        (row[k + 1]?).getD 0 := by
      rcases lt_or_ge (k + 1) row.length with hk1 | hk1
      · have hlt_drop : k < (row.drop 1).length := by simp; omega
        rw [List.getElem_append_left hlt_drop, List.getElem_drop,
          List.getElem?_eq_getElem hk1, Option.getD_some]
        congr 1; omega
      · have hlen_drop : (row.drop 1).length = row.length - 1 := List.length_drop
        rw [List.getElem_append_right (by omega : (row.drop 1).length ≤ k)]
        simp [List.getElem?_eq_none hk1]
    rw [hdrop, List.getElem?_eq_getElem hk, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [hlen_zip]; exact Nat.le_of_not_lt hk), Option.getD_none]

private lemma eulerianRow_getD (n q : ℕ) :
    (eulerianRow n).getD q 0 = eulerianNumber n q := by
  induction n generalizing q with
  | zero => cases q <;> simp [eulerianRow]
  | succ n ih =>
    cases q with
    | zero => simp [eulerianRow, nextEulerianRow]
    | succ k =>
      rw [eulerianRow, nextEulerianRow_getD_succ, eulerianRow_length]
      split_ifs with hk
      · rw [ih (k + 1), ih k, Nat.add_sub_cancel, eulerianNumber_succ_succ]
      · exact (eulerianNumber_eq_zero_of_le (by omega) (by omega)).symm

/-- `eulerianNumber` agrees with the computable row-based recurrence `eulerianRec`. -/
theorem eulerianNumber_eq_eulerianRec (n q : ℕ) : eulerianNumber n q = eulerianRec n q := by
  rw [← eulerianRow_getD n q, eulerianRow_eq_rec]
  rfl

@[csimp]
theorem eulerianNumber_eq_eulerianRec_csimp :
    @TauCeti.eulerianNumber = @TauCeti.eulerianRec :=
  funext fun n => funext fun q => eulerianNumber_eq_eulerianRec n q

/-- Small Eulerian value `eulerianNumber 2 1 = 1`. -/
@[simp] theorem eulerianNumber_two_one : eulerianNumber 2 1 = 1 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

/-- Small Eulerian value `eulerianNumber 3 1 = 4`. -/
@[simp] theorem eulerianNumber_three_one : eulerianNumber 3 1 = 4 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

/-- Small Eulerian value `eulerianNumber 3 2 = 1`. -/
@[simp] theorem eulerianNumber_three_two : eulerianNumber 3 2 = 1 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

/-- Small Eulerian value `eulerianNumber 4 1 = 11`. -/
@[simp] theorem eulerianNumber_four_one : eulerianNumber 4 1 = 11 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

/-- Small Eulerian value `eulerianNumber 4 2 = 11`. -/
@[simp] theorem eulerianNumber_four_two : eulerianNumber 4 2 = 11 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

/-- Small Eulerian value `eulerianNumber 5 1 = 26`. -/
@[simp] theorem eulerianNumber_five_one : eulerianNumber 5 1 = 26 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

/-- Small Eulerian value `eulerianNumber 5 2 = 66`. -/
@[simp] theorem eulerianNumber_five_two : eulerianNumber 5 2 = 66 := by
  rw [eulerianNumber_eq_eulerianRec]; decide

private lemma worpitzky_step (n q j : ℕ) (hjq : j ≤ q) :
    (q + 1) * ((n + 1) * (eulerianNumber n j * (n + q - j).choose n)) =
      (n + 1) * ((j + 1) * eulerianNumber n j * (n + 1 + q - j).choose (n + 1) +
        (n - j) * eulerianNumber n j * (n + q - j).choose (n + 1)) := by
  rcases le_or_gt j n with hjn | hnj
  · have h1 : (n + 1) * (n + 1 + q - j).choose (n + 1) =
        (n + 1 + q - j) * (n + q - j).choose n := by
      have hsub : n + 1 + q - j = (n + q - j) + 1 := by omega
      rw [hsub, Nat.add_one_mul_choose_eq, mul_comm (n + 1)]
    have h2 : (n + 1) * (n + q - j).choose (n + 1) = (q - j) * (n + q - j).choose n := by
      have hch := Nat.choose_succ_right_eq (n + q - j) n
      have hsub : n + q - j - n = q - j := by omega
      rw [hsub] at hch
      linarith
    have hjle : j ≤ n + 1 + q := by omega
    calc
      (q + 1) * ((n + 1) * (eulerianNumber n j * (n + q - j).choose n))
          = eulerianNumber n j * ((n + 1) * (q + 1) * (n + q - j).choose n) := by ring
      _ = eulerianNumber n j *
            (((j + 1) * (n + 1 + q - j) + (n - j) * (q - j)) * (n + q - j).choose n) := by
          congr 2; zify [hjq, hjn, hjle]; ring
      _ = (j + 1) * eulerianNumber n j * ((n + 1) * (n + 1 + q - j).choose (n + 1)) +
            (n - j) * eulerianNumber n j * ((n + 1) * (n + q - j).choose (n + 1)) := by
          rw [h1, h2]; ring
      _ = _ := by ring
  · simp [eulerianNumber_eq_zero_of_lt hnj]

private lemma sum_eulerianNumber_succ_mul_choose (n q : ℕ) :
    ∑ j ∈ Finset.range (q + 1),
        eulerianNumber (n + 1) j * (n + 1 + q - j).choose (n + 1) =
      ∑ j ∈ Finset.range (q + 1),
        ((j + 1) * eulerianNumber n j * (n + 1 + q - j).choose (n + 1) +
          (n - j) * eulerianNumber n j * (n + q - j).choose (n + 1)) := by
  have hL : ∑ j ∈ Finset.range (q + 1),
      eulerianNumber (n + 1) j * (n + 1 + q - j).choose (n + 1) =
      (n + 1 + q).choose (n + 1) +
        (∑ k ∈ Finset.range q, (k + 2) * eulerianNumber n (k + 1) * (n + q - k).choose (n + 1) +
         ∑ k ∈ Finset.range q, (n - k) * eulerianNumber n k * (n + q - k).choose (n + 1)) := by
    rw [Finset.sum_range_succ', eulerianNumber_zero_right, one_mul, Nat.sub_zero, add_comm,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : n + 1 + q - (k + 1) = n + q - k := by omega
    rw [eulerianNumber_succ_succ, hsub, add_mul]
  have hhead : (n + 1 + q).choose (n + 1) +
      ∑ k ∈ Finset.range q, (k + 2) * eulerianNumber n (k + 1) * (n + q - k).choose (n + 1) =
      ∑ j ∈ Finset.range (q + 1),
        (j + 1) * eulerianNumber n j * (n + 1 + q - j).choose (n + 1) := by
    rw [Finset.sum_range_succ', eulerianNumber_zero_right, zero_add, one_mul, one_mul,
      Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : n + 1 + q - (k + 1) = n + q - k := by omega
    have hadd : k + 1 + 1 = k + 2 := by omega
    rw [hsub, hadd]
  have htail : ∑ k ∈ Finset.range q, (n - k) * eulerianNumber n k * (n + q - k).choose (n + 1) =
      ∑ j ∈ Finset.range (q + 1), (n - j) * eulerianNumber n j * (n + q - j).choose (n + 1) := by
    have hsub : n + q - q = n := by omega
    rw [Finset.sum_range_succ, hsub, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero,
      add_zero]
  rw [hL, ← add_assoc, hhead, htail, ← Finset.sum_add_distrib]

/-- **Worpitzky's identity**:
`(q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), A(n, j) * C(n + q - j, n)`. -/
theorem pow_eq_sum_eulerianNumber_mul_choose (n q : ℕ) :
    (q + 1) ^ n =
      ∑ j ∈ Finset.range (q + 1), eulerianNumber n j * (n + q - j).choose n := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [pow_succ', ← mul_assoc, mul_comm (n + 1) (q + 1), mul_assoc, ih q, Finset.mul_sum,
      Finset.mul_sum, sum_eulerianNumber_succ_mul_choose, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      worpitzky_step n q j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Closed form for `eulerianNumber n 1`: `A(n, 1) = 2 ^ n - n - 1`. -/
theorem eulerianNumber_one_right (n : ℕ) : eulerianNumber n 1 = 2 ^ n - n - 1 := by
  have hw := pow_eq_sum_eulerianNumber_mul_choose n 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    eulerianNumber_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_self,
    mul_one, Nat.choose_succ_self_right] at hw
  have htwo : 1 + 1 = 2 := by norm_num
  rw [htwo] at hw
  omega

/-- Every entry `eulerianNumber n q` with `q < n` is strictly positive. -/
theorem eulerianNumber_pos_of_lt {n q : ℕ} (hq : q < n) : 0 < eulerianNumber n q := by
  induction n generalizing q with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ n ih =>
    cases q with
    | zero => simp
    | succ q =>
      rw [eulerianNumber_succ_succ]
      have hq' : q < n := Nat.lt_of_succ_lt_succ hq
      have hpos := ih hq'
      have hsub : 0 < n - q := Nat.sub_pos_of_lt hq'
      exact Nat.add_pos_right _ (Nat.mul_pos hsub hpos)

/-- Exact support characterization for Eulerian numbers:
`0 < eulerianNumber n q ↔ q = 0 ∨ q < n`. -/
@[grind =]
theorem eulerianNumber_pos_iff (n q : ℕ) :
    0 < eulerianNumber n q ↔ q = 0 ∨ q < n := by
  constructor
  · intro h
    by_contra hnot
    have hzero : eulerianNumber n q = 0 := by
      apply eulerianNumber_eq_zero_of_sub_one_lt
      by_cases hq0 : q = 0
      · exact absurd (Or.inl hq0) hnot
      · have : n ≤ q := Nat.le_of_not_lt fun hlt => hnot (Or.inr hlt)
        omega
    omega
  · rintro (rfl | hlt)
    · simp
    · exact eulerianNumber_pos_of_lt hlt

/-- The coefficients of `TauCeti.eulerianPolynomial n` are the Eulerian numbers
`eulerianNumber n q`. -/
@[simp]
theorem eulerianPolynomial_coeff (n q : ℕ) :
    (eulerianPolynomial n).coeff q = (eulerianNumber n q : ℤ) := by
  induction n generalizing q with
  | zero =>
    simp only [eulerianPolynomial_zero, Polynomial.coeff_one, eulerianNumber_zero_left]
    split_ifs <;> rfl
  | succ n ih =>
    rw [eulerianPolynomial_succ]
    have hsplit : (1 + Polynomial.C (n : ℤ) * Polynomial.X) * eulerianPolynomial n +
        Polynomial.X * (1 - Polynomial.X) * (eulerianPolynomial n).derivative =
        eulerianPolynomial n + Polynomial.C (n : ℤ) * (Polynomial.X * eulerianPolynomial n) +
        (Polynomial.X * (eulerianPolynomial n).derivative -
          Polynomial.X * (Polynomial.X * (eulerianPolynomial n).derivative)) := by
      ring
    rw [hsplit]
    cases q with
    | zero =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, add_zero, sub_zero, ih 0,
        eulerianNumber_zero_right]
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ih (k + 1), ih k]
      rw [eulerianNumber_succ_succ]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, sub_zero, Nat.cast_zero, zero_add, Nat.sub_zero]
        push_cast
        ring
      | succ k' =>
        simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ih (k' + 1)]
        rcases le_or_gt (k' + 1) n with hkn | hnk
        · zify [hkn]
          ring
        · have hzero : eulerianNumber n (k' + 1) = 0 := eulerianNumber_eq_zero_of_lt hnk
          simp only [hzero, Nat.cast_zero, mul_zero, add_zero]
          push_cast
          ring

/-- Along the first half of each row, Eulerian numbers increase:
`A(n, q) ≤ A(n, q + 1)` whenever `2 * (q + 1) ≤ n`. -/
theorem eulerianNumber_le_succ_of_two_mul_le {n q : ℕ} (hq : 2 * (q + 1) ≤ n) :
    eulerianNumber n q ≤ eulerianNumber n (q + 1) := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    cases q with
    | zero =>
      rw [eulerianNumber_zero_right]
      exact eulerianNumber_pos_of_lt (by omega)
    | succ k =>
      rw [eulerianNumber_succ_succ, eulerianNumber_succ_succ]
      rcases lt_or_eq_of_le hq with hlt | heq
      · have ih1 : eulerianNumber n k ≤ eulerianNumber n (k + 1) := ih (by omega)
        have ih2 : eulerianNumber n (k + 1) ≤ eulerianNumber n (k + 2) := ih (by omega)
        calc
          (k + 2) * eulerianNumber n (k + 1) + (n - k) * eulerianNumber n k
              ≤ (k + 2) * eulerianNumber n (k + 1) + (n - k) * eulerianNumber n (k + 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ ih1) _
          _ = (k + 3) * eulerianNumber n (k + 1) + (n - (k + 1)) * eulerianNumber n (k + 1) := by
            have hk : k ≤ n := by omega
            have hnk : k + 1 ≤ n := by omega
            zify [hk, hnk]
            ring
          _ ≤ (k + 3) * eulerianNumber n (k + 2) + (n - (k + 1)) * eulerianNumber n (k + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ ih2) _
      · have hsym : eulerianNumber n (k + 2) = eulerianNumber n k := by
          have hsub1 : n - 1 - (k + 2) = k := by omega
          rw [eulerianNumber_symm (by omega), hsub1]
        have hsub2 : n - (k + 1) = k + 2 := by omega
        have hsub3 : n - k = k + 3 := by omega
        rw [hsym, hsub2, hsub3]
        ring_nf
        rfl

/-- On the first half `Set.Iic (n / 2)`, `eulerianNumber n` is monotone. -/
theorem eulerianNumber_monotoneOn (n : ℕ) : MonotoneOn (eulerianNumber n) (Set.Iic (n / 2)) :=
  monotoneOn_of_le_add_one Set.ordConnected_Iic fun _ _ _ hb =>
    eulerianNumber_le_succ_of_two_mul_le (by have := Set.mem_Iic.mp hb; omega)

/-- On the second half `Set.Ici ((n - 1) / 2)`, `eulerianNumber n` is antitone. -/
theorem eulerianNumber_antitoneOn (n : ℕ) :
    AntitoneOn (eulerianNumber n) (Set.Ici ((n - 1) / 2)) := by
  intro a ha b _ hab
  have ha' : (n - 1) / 2 ≤ a := Set.mem_Ici.mp ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases a <;> cases b <;> simp_all
  · rcases le_or_gt n b with hnb | hbn
    · rw [eulerianNumber_eq_zero_of_le hn hnb]
      exact Nat.zero_le _
    · have han : a < n := lt_of_le_of_lt hab hbn
      rw [eulerianNumber_symm han, eulerianNumber_symm hbn]
      refine eulerianNumber_monotoneOn n ?_ ?_ (by omega)
      · rw [Set.mem_Iic]
        omega
      · rw [Set.mem_Iic]
        omega

end TauCeti
