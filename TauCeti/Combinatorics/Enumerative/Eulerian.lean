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
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.GroupTheory.Perm.Fin
public import TauCeti.RingTheory.Polynomial.Eulerian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Choose.Cast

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
* `TauCeti.eulerianRow` — the row `[A(n, 0), …, A(n, n - 1)]` (`[1]` for `n = 0`), computed by the
  recurrence, for evaluating Eulerian numbers of small `n`.

## Main results

* `Equiv.Perm.card_descentSet` — the descent set `TauCeti.descentSet σ` of the word of `σ` has
  `σ.descentCount` elements.
* `Equiv.Perm.descentCount_add_ascentCount` — `σ.descentCount + σ.ascentCount = n - 1`.
* `Equiv.Perm.descentCount_eq_zero_iff` — `σ.descentCount = 0 ↔ σ = 1`.
* `Equiv.Perm.descentSubset_revPerm_mul`, `Equiv.Perm.descentSubset_revPerm_mul_mul_revPerm` — the
  descent sets of `Fin.revPerm * σ` and of `Fin.revPerm * σ * Fin.revPerm`.
* `TauCeti.sum_range_eulerianNumber` — row sum `∑ q ∈ Finset.range (n + 1), A(n, q) = n!`.
* `TauCeti.eulerianNumber_symm` — row symmetry `A(n, n - 1 - q) = A(n, q)` for `q < n`.
* `TauCeti.eulerianNumber_succ_succ` — recurrence
  `A(n + 1, q + 1) = (q + 2) * A(n, q + 1) + (n - q) * A(n, q)`.
* `TauCeti.getD_eulerianRow` — the list `TauCeti.eulerianRow n`, computed by the recurrence,
  evaluates the row `A(n, 0), A(n, 1), …`.
* `TauCeti.add_one_pow_eq_sum_eulerianNumber_mul_choose` — Worpitzky's identity
  `(q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), A(n, j) * Nat.choose (n + q - j) n`.
* `TauCeti.eulerianNumber_one_right`, `TauCeti.eulerianNumber_one_right_add_add_one` —
  `A(n, 1) = 2 ^ n - n - 1`.
* `TauCeti.cast_eulerianNumber_eq_sum` — the alternating-sum formula
  `A(n, q) = ∑ j ∈ Finset.range (q + 1), (-1) ^ j * Nat.choose (n + 1) j * (q + 1 - j) ^ n`
  in `ℤ`.
* `TauCeti.seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right` —
  `7 * 2 ^ n ≤ 8 * A(n, 1)` for `n ≥ 6`.
* `TauCeti.eulerianNumber_le_succ_of_two_mul_le`, `TauCeti.eulerianNumber_le_of_le_of_two_mul_le`,
  `TauCeti.eulerianNumber_le_of_le_of_le_two_mul_add_two` — unimodality of each Eulerian row
  (rising and falling halves).
* `TauCeti.two_le_eulerianNumber` — `2 ≤ A(n, q)` for `1 ≤ q ≤ n - 2`.
* `TauCeti.eulerianNumber_le_add_one_pow`, `TauCeti.eulerianNumber_le_factorial`,
  `TauCeti.sub_le_eulerianNumber` — power and factorial bounds on `A(n, q)`.
* `TauCeti.coeff_eulerianPolynomial` — agreement with the coefficients of
  `TauCeti.eulerianPolynomial`.
* `TauCeti.natDegree_eulerianPolynomial`, `TauCeti.monic_eulerianPolynomial` — the Eulerian
  polynomial is monic of degree `n - 1`.

## References

* Richard P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., §1.4, pp. 39–40,
  and Exercise 1.50(e).
* Ronald L. Graham, Donald E. Knuth and Oren Patashnik, *Concrete Mathematics*, 2nd ed., §6.2,
  equation (6.38), for the alternating-sum formula.
* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix C, Lemmas C.1–C.2.
* AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Colin
  Defant, Apache-2.0): `Equiv.Perm.descentSubset_revPerm_mul` and
  `Equiv.Perm.descentSubset_revPerm_mul_mul_revPerm` follow `descentSet_complPerm`
  (`EnumerativeCombinatorics/PPartition/Reciprocity.lean`) and `descentSet_revPerm_mul_mul_revPerm`
  (`EnumerativeCombinatorics/Permutation/DoubleEulerian.lean`) there.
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

/-- A permutation of `Fin 0` has no descents. -/
@[simp]
theorem descentCount_zero (σ : Equiv.Perm (Fin 0)) : σ.descentCount = 0 := by rfl

/-- The descents of `σ : Equiv.Perm (Fin (n + 1))` are the `i : Fin n` with
`σ (i + 1) < σ i`. -/
theorem descentCount_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.descentCount = #{i : Fin n | σ i.succ < σ i.castSucc} := by rfl

/-- A permutation of `Fin 0` has no ascents. -/
@[simp]
theorem ascentCount_zero (σ : Equiv.Perm (Fin 0)) : σ.ascentCount = 0 := by rfl

/-- The ascents of `σ : Equiv.Perm (Fin (n + 1))` are the `i : Fin n` with
`σ i < σ (i + 1)`. -/
theorem ascentCount_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.ascentCount = #{i : Fin n | σ i.castSucc < σ i.succ} := by rfl

/-- Characterization of `descentCount` as a filter over `Fin n`. -/
theorem descentCount_eq_card_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount =
      #{i : Fin n | if h : i.val + 1 < n then σ ⟨i.val + 1, h⟩ < σ i else False} := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsucc (i : Fin n) (h : i.val + 1 < n + 1) : (⟨i.val + 1, h⟩ : Fin (n + 1)) = i.succ :=
      Fin.ext (Fin.val_succ i).symm
    simp [hsucc]

/-- The descent set of a permutation `σ`, read as the word `σ 0, …, σ (n - 1)`, has
`σ.descentCount` elements. -/
@[simp]
theorem card_descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    #(TauCeti.descentSet σ) = σ.descentCount := by
  rw [descentCount_eq_card_fin, ← card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [TauCeti.mem_descentSet, mem_map, mem_filter_univ, Fin.valEmbedding_apply]
  grind

/-- The identity permutation has no descents. -/
@[simp]
theorem descentCount_one {n : ℕ} : (1 : Equiv.Perm (Fin n)).descentCount = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [descentCount_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp [Fin.castSucc_lt_succ.not_gt]

/-- The identity permutation of `Fin n` has `n - 1` ascents. -/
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
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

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
@[simp]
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
      exact Equiv.ext fun _ => hmono.apply_eq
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

/-- Complementing the values of a permutation of `Fin n` replaces its descent set, with positions
counted from `1`, by the complementary subset of `{1, …, n - 1}`. -/
theorem descentSubset_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.descentSubset (Fin.revPerm * σ : Equiv.Perm (Fin n)) =
      Icc 1 (n - 1) \ TauCeti.descentSubset σ := by
  rw [← TauCeti.descentSubset_toDual_comp σ.injective,
    ← Fin.revOrderIso.strictMono.descentSubset_comp]
  exact congrArg TauCeti.descentSubset (funext fun i ↦ by simp)

/-- Complementing the values of a permutation of `Fin n` and reversing its word replaces its
descent positions `s`, counted from `1`, by `n - s`. -/
theorem descentSubset_revPerm_mul_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.descentSubset (Fin.revPerm * σ * Fin.revPerm : Equiv.Perm (Fin n)) =
      (TauCeti.descentSubset σ).image (n - ·) := by
  rw [← TauCeti.descentSubset_toDual_comp_rev, ← Fin.revOrderIso.strictMono.descentSubset_comp]
  exact congrArg TauCeti.descentSubset (funext fun i ↦ by simp)

/-- A permutation of `Fin n` has at most `n - 1` ascents. -/
theorem ascentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.ascentCount ≤ n - 1 := by
  rw [← descentCount_revPerm_mul]
  exact descentCount_le (Fin.revPerm * σ)

/-- Characterization of `ascentCount` as a filter over `Fin n`. -/
theorem ascentCount_eq_card_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ascentCount =
      #{i : Fin n | if h : i.val + 1 < n then σ i < σ ⟨i.val + 1, h⟩ else False} := by
  rw [← descentCount_revPerm_mul, descentCount_eq_card_fin]
  simp only [mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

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
    exact Finset.card_equiv (Fin.revPerm : Equiv.Perm (Fin n)) fun i => by
      simp [Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc]

/-- Reversing indices via `Fin.revPerm` swaps ascents and descents. -/
@[simp]
theorem ascentCount_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).ascentCount = σ.descentCount := by
  have h := (descentCount_mul_revPerm (σ * Fin.revPerm)).symm
  rwa [mul_assoc, Fin.revPerm_mul_self, mul_one] at h

/-- Reversing indices sends a permutation with `d` descents to one with `n - 1 - d` descents. -/
theorem descentCount_mul_revPerm_eq_sub {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).descentCount = n - 1 - σ.descentCount := by
  rw [descentCount_mul_revPerm]
  have h := descentCount_add_ascentCount σ
  omega

/-- A permutation of `Fin n` has zero ascents if and only if it is `Fin.revPerm`. -/
@[simp]
theorem ascentCount_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ.ascentCount = 0 ↔ σ = Fin.revPerm := by
  rw [← descentCount_revPerm_mul, descentCount_eq_zero_iff, mul_eq_one_iff_eq_inv',
    inv_eq_of_mul_eq_one_right Fin.revPerm_mul_self]

/-- Inserting `Fin.last (n + 1)` at position `0` into `σ : Equiv.Perm (Fin (n + 1))`
increases its descent count by one. -/
@[simp]
theorem descentCount_insertLastEquiv_zero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (insertLastEquiv (n + 1) (0, σ)).descentCount = σ.descentCount + 1 := by
  rw [descentCount_succ, descentCount_succ, Finset.card_filter, Finset.card_filter]
  rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) =>
    if (insertLastEquiv (n + 1) (0, σ)) i.succ <
        (insertLastEquiv (n + 1) (0, σ)) i.castSucc then 1 else 0)]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
  have h0 : insertLastEquiv (n + 1) (0, σ) 1 < insertLastEquiv (n + 1) (0, σ) 0 := by
    rw [← Fin.succ_zero_eq_one, ← Fin.succAbove_zero_apply (0 : Fin (n + 1)),
      insertLastEquiv_apply_self, insertLastEquiv_apply_succAbove]
    exact Fin.castSucc_lt_last _
  simp only [h0, ↓reduceIte]
  rw [Nat.add_comm 1]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.castSucc_succ, ← Fin.succAbove_zero_apply i.succ,
    ← Fin.succAbove_zero_apply i.castSucc]
  simp only [insertLastEquiv_apply_succAbove_lt_iff]

/-- Inserting `Fin.last n` at the last position `Fin.last n` into `σ : Equiv.Perm (Fin n)`
preserves its descent count. -/
@[simp]
theorem descentCount_insertLastEquiv_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (insertLastEquiv n (Fin.last n, σ)).descentCount = σ.descentCount := by
  cases n with
  | zero => simp [descentCount_succ]
  | succ m =>
    rw [descentCount_succ, descentCount_succ, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_castSucc]
    have hlast : ¬ insertLastEquiv (m + 1) (Fin.last (m + 1), σ) (Fin.last m).succ <
        insertLastEquiv (m + 1) (Fin.last (m + 1), σ) (Fin.last m).castSucc := by
      rw [Fin.succ_last, insertLastEquiv_apply_self, ← Fin.succAbove_last_apply,
        insertLastEquiv_apply_succAbove]
      exact (Fin.castSucc_lt_last _).not_gt
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.castSucc_succ, ← Fin.succAbove_last_apply i.succ,
      ← Fin.succAbove_last_apply i.castSucc]
    simp only [insertLastEquiv_apply_succAbove_lt_iff]

private theorem insertLastEquiv_mid_sum_term {n : ℕ} (k j : Fin n) (hjk : j ≠ k)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (if σ j.succ < σ j.castSucc then (1 : ℕ) else 0) =
      if insertLastEquiv (n + 1) (k.succ.castSucc, σ) (k.castSucc.succAbove j).succ <
          insertLastEquiv (n + 1) (k.succ.castSucc, σ) (k.castSucc.succAbove j).castSucc then
        1 else 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hk : k.castSucc.succAbove j = j.castSucc :=
      Fin.succAbove_castSucc_of_lt k j hlt
    have h1 : k.succ.castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
      Fin.succAbove_castSucc_of_lt k.succ j.castSucc (Fin.castSucc_lt_succ_iff.2 hlt.le)
    have h2 : k.succ.castSucc.succAbove j.succ = j.succ.castSucc :=
      Fin.succAbove_castSucc_of_lt k.succ j.succ (Fin.succ_lt_succ_iff.2 hlt)
    rw [hk, ← Fin.castSucc_succ j, ← h1, ← h2]
    simp only [insertLastEquiv_apply_succAbove_lt_iff]
  · have hk : k.castSucc.succAbove j = j.succ :=
      Fin.succAbove_castSucc_of_le k j hgt.le
    have h1 : k.succ.castSucc.succAbove j.castSucc = j.castSucc.succ :=
      Fin.succAbove_castSucc_of_le k.succ j.castSucc (by simp [Fin.le_def]; omega)
    have h2 : k.succ.castSucc.succAbove j.succ = j.succ.succ :=
      Fin.succAbove_castSucc_of_le k.succ j.succ (Fin.succ_le_succ_iff.2 hgt.le)
    rw [hk, Fin.castSucc_succ j, ← h1, ← h2]
    simp only [insertLastEquiv_apply_succAbove_lt_iff]

private theorem insertLastEquiv_mid_sum_erase {n : ℕ} (k : Fin n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ∑ j ∈ Finset.univ.erase k, (if σ j.succ < σ j.castSucc then (1 : ℕ) else 0) =
      ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ,
        (if insertLastEquiv (n + 1) (k.succ.castSucc, σ) i.succ <
            insertLastEquiv (n + 1) (k.succ.castSucc, σ) i.castSucc then
          (1 : ℕ) else 0) := by
  have hset : (Finset.univ.erase k.castSucc).erase k.succ =
      (Finset.univ.erase k).map (Fin.succAboveEmb k.castSucc) := by
    rw [Finset.map_erase, Fin.succAboveEmb_apply, Fin.succAbove_castSucc_self,
      Fin.univ_succAbove, Finset.erase_cons]
  rw [hset, Finset.sum_map]
  exact Finset.sum_congr rfl fun j hj =>
    insertLastEquiv_mid_sum_term k j (Finset.mem_erase.1 hj).1 σ

/-- Inserting `Fin.last (n + 1)` at the interior position `k.succ.castSucc` creates no descent at
position `k.castSucc`: the inserted maximum follows `σ k.castSucc`. -/
private theorem not_insertLastEquiv_mid_succ_lt {n : ℕ} (k : Fin n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ¬ insertLastEquiv (n + 1) (k.succ.castSucc, σ) k.castSucc.succ <
      insertLastEquiv (n + 1) (k.succ.castSucc, σ) k.castSucc.castSucc := by
  rw [← Fin.castSucc_succ, insertLastEquiv_apply_self,
    ← Fin.succAbove_castSucc_of_lt k.succ k.castSucc (Fin.castSucc_lt_succ_iff.2 le_rfl),
    insertLastEquiv_apply_succAbove]
  exact (Fin.castSucc_lt_last _).not_gt

/-- Inserting `Fin.last (n + 1)` at the interior position `k.succ.castSucc` creates a descent at
position `k.succ`: the inserted maximum precedes `σ k.succ`. -/
private theorem insertLastEquiv_mid_succ_succ_lt {n : ℕ} (k : Fin n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    insertLastEquiv (n + 1) (k.succ.castSucc, σ) k.succ.succ <
      insertLastEquiv (n + 1) (k.succ.castSucc, σ) k.succ.castSucc := by
  rw [insertLastEquiv_apply_self, ← Fin.succAbove_castSucc_self k.succ,
    insertLastEquiv_apply_succAbove]
  exact Fin.castSucc_lt_last _

/-- Inserting `Fin.last (n + 1)` at an interior position `k.succ.castSucc` into
`σ : Equiv.Perm (Fin (n + 1))` preserves its descent count if `σ k.succ < σ k.castSucc`,
and increases it by one otherwise. -/
theorem descentCount_insertLastEquiv_mid {n : ℕ} (k : Fin n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (insertLastEquiv (n + 1) (k.succ.castSucc, σ)).descentCount =
      if σ k.succ < σ k.castSucc then σ.descentCount else σ.descentCount + 1 := by
  let f : Fin (n + 1) → ℕ := fun i =>
    if insertLastEquiv (n + 1) (k.succ.castSucc, σ) i.succ <
        insertLastEquiv (n + 1) (k.succ.castSucc, σ) i.castSucc then 1 else 0
  let g : Fin n → ℕ := fun j => if σ j.succ < σ j.castSucc then 1 else 0
  have hf_cast : f k.castSucc = 0 := ite_eq_right (not_insertLastEquiv_mid_succ_lt k σ)
  have hf_succ : f k.succ = 1 := ite_eq_left (insertLastEquiv_mid_succ_succ_lt k σ)
  have hf_sum : (insertLastEquiv (n + 1) (k.succ.castSucc, σ)).descentCount =
      f k.castSucc + f k.succ + ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ, f i := by
    have hmem2 : k.castSucc ∈ Finset.univ.erase k.succ :=
      Finset.mem_erase.2 ⟨Fin.castSucc_lt_succ.ne, Finset.mem_univ _⟩
    rw [descentCount_succ, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k.succ),
      ← Finset.add_sum_erase (Finset.univ.erase k.succ) f hmem2, Finset.erase_right_comm]
    ring
  have hg_sum : σ.descentCount = g k + ∑ j ∈ Finset.univ.erase k, g j := by
    rw [descentCount_succ, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)]
  rw [hf_sum, hf_cast, hf_succ]
  dsimp only [f]
  rw [← insertLastEquiv_mid_sum_erase k σ, hg_sum]
  dsimp only [g]
  split_ifs <;> omega

end Equiv.Perm

namespace TauCeti

/-- The Eulerian number `A(n, q)`, counting permutations of `Fin n` with exactly `q` descents. -/
def eulerianNumber (n q : ℕ) : ℕ :=
  #{σ : Equiv.Perm (Fin n) | σ.descentCount = q}

/-- Defining equation for `TauCeti.eulerianNumber`. -/
theorem eulerianNumber_def (n q : ℕ) :
    eulerianNumber n q = #{σ : Equiv.Perm (Fin n) | σ.descentCount = q} := (rfl)

/-- The Eulerian number `A(n, q)` vanishes whenever `n - 1 < q`. -/
theorem eulerianNumber_eq_zero_of_sub_one_lt {n q : ℕ} (hq : n - 1 < q) :
    eulerianNumber n q = 0 := by
  rw [eulerianNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hσ
  exact absurd (hσ ▸ σ.descentCount_le) hq.not_ge

/-- For `n ≥ 1`, `A(n, q) = 0` whenever `q ≥ n`. -/
theorem eulerianNumber_eq_zero_of_le {n q : ℕ} (hn : 0 < n) (hq : n ≤ q) :
    eulerianNumber n q = 0 :=
  eulerianNumber_eq_zero_of_sub_one_lt (by omega)

/-- `A(n, 0) = 1`: the identity is the only permutation of `Fin n` without descents. -/
@[simp]
theorem eulerianNumber_zero_right (n : ℕ) : eulerianNumber n 0 = 1 := by
  simp [eulerianNumber_def, Equiv.Perm.descentCount_eq_zero_iff, Finset.filter_eq']

/-- The row sum of the Eulerian numbers equals `n!`. -/
theorem sum_range_eulerianNumber (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), eulerianNumber n q = Nat.factorial n := by
  simpa [eulerianNumber_def, Fintype.card_perm] using
    (Finset.card_eq_sum_card_fiberwise (f := Equiv.Perm.descentCount) (s := Finset.univ)
      (t := Finset.range (n + 1)) fun σ _ =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (σ.descentCount_le.trans (Nat.sub_le n 1)))).symm

/-- For `n ≥ 1`, summing `eulerianNumber n q` over `q < n` gives `n!`. -/
theorem sum_range_eulerianNumber_of_pos {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ Finset.range n, eulerianNumber n q = Nat.factorial n := by
  have h := sum_range_eulerianNumber n
  rw [Finset.sum_range_succ, eulerianNumber_eq_zero_of_le hn le_rfl, add_zero] at h
  exact h

/-- The number of permutations of `Fin n` with `q` ascents equals `eulerianNumber n q`. -/
@[simp]
theorem card_ascentCount_eq_eulerianNumber (n q : ℕ) :
    #{σ : Equiv.Perm (Fin n) | σ.ascentCount = q} = eulerianNumber n q := by
  rw [eulerianNumber_def]
  exact Finset.card_equiv (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin n))) fun σ => by simp

/-- Row symmetry of the Eulerian numbers: `A(n, n - 1 - q) = A(n, q)` for `q < n`. -/
theorem eulerianNumber_symm {n q : ℕ} (hq : q < n) :
    eulerianNumber n (n - 1 - q) = eulerianNumber n q := by
  simp only [eulerianNumber_def]
  refine Finset.card_equiv (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n))) fun σ => ?_
  have hle := σ.descentCount_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
    Equiv.Perm.descentCount_mul_revPerm_eq_sub]
  omega

section Recurrence

private theorem descentCount_insertLastEquiv_eq_ite {n : ℕ} (p : Fin (n + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount =
      if p = Fin.last (n + 1) ∨ ∃ k : Fin n, p = k.succ.castSucc ∧ σ k.succ < σ k.castSucc
      then σ.descentCount else σ.descentCount + 1 := by
  induction p using Fin.cases with
  | zero =>
    rw [Equiv.Perm.descentCount_insertLastEquiv_zero]
    split_ifs with h
    · exfalso
      rcases h with h | ⟨k, hk, _⟩
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact absurd (congrArg Fin.val hk) (by simp)
    · rfl
  | succ q =>
    induction q using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Equiv.Perm.descentCount_insertLastEquiv_last]
      split_ifs with h
      · rfl
      · exact absurd (Or.inl rfl) h
    | cast k =>
      rw [← Fin.castSucc_succ, Equiv.Perm.descentCount_insertLastEquiv_mid]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (Or.inr ⟨k, rfl, h1⟩) h2
      · exfalso
        rcases h3 with h | ⟨k', hk', hd'⟩
        · exact absurd (congrArg Fin.val h) (by have := k.isLt; simp; omega)
        · obtain rfl : k = k' := Fin.ext (by simpa [Fin.ext_iff] using hk')
          exact h1 hd'
      · rfl

private theorem descentCount_insertLastEquiv_or {n : ℕ} (p : Fin (n + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = σ.descentCount ∨
      (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = σ.descentCount + 1 := by
  rw [descentCount_insertLastEquiv_eq_ite]
  split_ifs <;> simp

private theorem card_insertLastEquiv_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    #{p : Fin (n + 2) | (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount =
        σ.descentCount} =
      σ.descentCount + 1 := by
  have h1 : ∀ p : Fin (n + 2),
      ((Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = σ.descentCount) ↔
        (p = Fin.last (n + 1) ∨ ∃ k : Fin n, p = k.succ.castSucc ∧ σ k.succ < σ k.castSucc) := by
    intro p
    rw [descentCount_insertLastEquiv_eq_ite]
    split_ifs with hp
    · exact iff_of_true rfl hp
    · exact iff_of_false (by omega) hp
  let emb : Fin n ↪ Fin (n + 2) := (Fin.succEmb n).trans Fin.castSuccEmb
  have hset : Finset.univ.filter (fun p : Fin (n + 2) =>
        (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = σ.descentCount) =
      insert (Fin.last (n + 1))
        ((Finset.univ.filter fun k : Fin n => σ k.succ < σ k.castSucc).map emb) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1 p, Finset.mem_insert,
      Finset.mem_map, emb, Function.Embedding.trans_apply, Fin.coe_succEmb,
      Fin.castSuccEmb_apply]
    exact ⟨fun h => h.imp id fun ⟨k, hk, hd⟩ => ⟨k, hd, hk.symm⟩,
      fun h => h.imp id fun ⟨k, hd, hk⟩ => ⟨k, hk.symm, hd⟩⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_map, Equiv.Perm.descentCount_succ,
    Nat.add_comm]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
    Function.Embedding.trans_apply, Fin.coe_succEmb, Fin.castSuccEmb_apply, Fin.ext_iff,
    not_exists, not_and]
  intro k _ hk
  have hlt : k.succ.castSucc.val < n + 1 := by simp
  rw [Fin.val_last] at hk
  exact hlt.ne (by simpa using hk)

private theorem card_insertLastEquiv_eq_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    #{p : Fin (n + 2) | (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount =
        σ.descentCount + 1} =
      n + 1 - σ.descentCount := by
  have hpart : Finset.univ.filter (fun p : Fin (n + 2) =>
        (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = σ.descentCount + 1) =
      (Finset.univ.filter fun p : Fin (n + 2) =>
        (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = σ.descentCount)ᶜ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rcases descentCount_insertLastEquiv_or p σ with h | h <;> simp [h]
  rw [hpart, Finset.card_compl, Fintype.card_fin, card_insertLastEquiv_eq]
  omega

private theorem card_insertLastEquiv_fiber {n q : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    #{p : Fin (n + 2) | (Equiv.Perm.insertLastEquiv (n + 1) (p, σ)).descentCount = q + 1} =
      (if σ.descentCount = q + 1 then q + 2 else 0) +
        (if σ.descentCount = q then n + 1 - q else 0) := by
  by_cases h1 : σ.descentCount = q + 1
  · simp only [h1, ↓reduceIte, Nat.add_eq_left, Nat.add_one_ne_zero]
    simpa [h1] using card_insertLastEquiv_eq σ
  · by_cases h2 : σ.descentCount = q
    · simp only [h2, ↓reduceIte]
      simpa [h2] using card_insertLastEquiv_eq_succ σ
    · simp only [h1, ↓reduceIte, h2, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      rcases descentCount_insertLastEquiv_or p σ with h | h <;> omega

end Recurrence

/-- Recurrence for the Eulerian numbers:
`A(n + 1, q + 1) = (q + 2) * A(n, q + 1) + (n - q) * A(n, q)`. -/
theorem eulerianNumber_succ_succ (n q : ℕ) :
    eulerianNumber (n + 1) (q + 1) =
      (q + 2) * eulerianNumber n (q + 1) + (n - q) * eulerianNumber n q := by
  cases n with
  | zero =>
    have h0 : eulerianNumber 0 (q + 1) = 0 := eulerianNumber_eq_zero_of_sub_one_lt (by omega)
    have h1 : eulerianNumber 1 (q + 1) = 0 := eulerianNumber_eq_zero_of_le Nat.one_pos (by omega)
    simp [h0, h1]
  | succ m =>
    rw [eulerianNumber_def]
    have hbij : #{τ : Equiv.Perm (Fin (m + 2)) | τ.descentCount = q + 1} =
        #{x : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) |
          (Equiv.Perm.insertLastEquiv (m + 1) x).descentCount = q + 1} :=
      (Finset.card_equiv (Equiv.Perm.insertLastEquiv (m + 1)) fun x => by simp).symm
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [← Finset.card_filter, card_insertLastEquiv_fiber, Finset.sum_add_distrib]
    have hsum_ite (k c : ℕ) :
        ∑ x : Equiv.Perm (Fin (m + 1)), (if x.descentCount = k then c else 0) =
          c * eulerianNumber (m + 1) k := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, eulerianNumber_def]
    rw [hsum_ite (q + 1) (q + 2), hsum_ite q (m + 1 - q)]

/-- The row `[A(n, 0), A(n, 1), …, A(n, n - 1)]` of Eulerian numbers (`[1]` for `n = 0`), computed
by the recurrence `A(n + 1, q + 1) = (q + 2) A(n, q + 1) + (n - q) A(n, q)`; see
`TauCeti.getD_eulerianRow`. The body is exposed so that `norm_num` or `simp` can unfold it to
evaluate `A(n, q)` for explicit small `n`. -/
@[expose] def eulerianRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (List.range (n + 1)).map fun q =>
      match q with
      | 0 => 1
      | q + 1 => (q + 2) * (eulerianRow n).getD (q + 1) 0 + (n - q) * (eulerianRow n).getD q 0

/-- Reading `TauCeti.eulerianRow n` at position `q`, with default `0`, gives `A(n, q)`; past the end
of the list this is the vanishing `A(n, q) = 0`. -/
theorem getD_eulerianRow (n q : ℕ) : (eulerianRow n).getD q 0 = eulerianNumber n q := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [eulerianRow]
    | succ q => simp [eulerianRow, eulerianNumber_eq_zero_of_sub_one_lt]
  | succ n ih =>
    rw [eulerianRow, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases lt_or_ge q (n + 1) with hq | hq
    · rw [List.getElem?_range hq]
      cases q with
      | zero => simp
      | succ q => simp [-List.getD_eq_getElem?_getD, ih, eulerianNumber_succ_succ]
    · rw [List.getElem?_eq_none (by simpa using hq),
        eulerianNumber_eq_zero_of_le (Nat.succ_pos n) hq]
      rfl

private theorem worpitzky_step_term (n q j : ℕ) :
    ((j + 1) * Nat.choose (n + 1 + q - j) (n + 1) +
        (n - j) * Nat.choose (n + q - j) (n + 1)) * eulerianNumber n j =
      (q + 1) * (eulerianNumber n j * Nat.choose (n + q - j) n) := by
  by_cases hjn : j ≤ n
  · have h1 : n + 1 + q - j = (n + q - j) + 1 := by omega
    rw [h1, Nat.add_one_mul_choose_succ_add_sub_mul_choose hjn]
    by_cases hjq : j ≤ q
    · have hq : j + 1 + (n + q - j - n) = q + 1 := by omega
      rw [hq]
      ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : n + q - j < n)]
  · simp [eulerianNumber_eq_zero_of_sub_one_lt (by omega : n - 1 < j)]

/-- The terms of the shifted sum in `worpitzky_succ_sum` combine by the Eulerian recurrence. -/
private theorem worpitzky_succ_sum_term (n q k : ℕ) :
    (k + 1 + 1) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1) * eulerianNumber n (k + 1) +
        (n - k) * Nat.choose (n + (q + 1) - k) (n + 1) * eulerianNumber n k =
      eulerianNumber (n + 1) (k + 1) * Nat.choose (n + 1 + (q + 1) - (k + 1)) (n + 1) := by
  have hidx : n + (q + 1) - k = n + 1 + (q + 1) - (k + 1) := by omega
  rw [hidx, eulerianNumber_succ_succ]
  ring

private theorem worpitzky_succ_sum (n q : ℕ) :
    ∑ j ∈ Finset.range (q + 2),
        (q + 2) * (eulerianNumber n j * Nat.choose (n + (q + 1) - j) n) =
      ∑ j ∈ Finset.range (q + 2),
        eulerianNumber (n + 1) j * Nat.choose (n + 1 + (q + 1) - j) (n + 1) := by
  have hstep : ∑ j ∈ Finset.range (q + 2),
        (q + 2) * (eulerianNumber n j * Nat.choose (n + (q + 1) - j) n) =
      ∑ j ∈ Finset.range (q + 2),
          (j + 1) * Nat.choose (n + 1 + (q + 1) - j) (n + 1) * eulerianNumber n j +
        ∑ j ∈ Finset.range (q + 2),
          (n - j) * Nat.choose (n + (q + 1) - j) (n + 1) * eulerianNumber n j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.add_mul]
    exact (worpitzky_step_term n (q + 1) j).symm
  rw [hstep, Finset.sum_range_succ' (fun j =>
      (j + 1) * Nat.choose (n + 1 + (q + 1) - j) (n + 1) * eulerianNumber n j),
    Finset.sum_range_succ (fun j =>
      (n - j) * Nat.choose (n + (q + 1) - j) (n + 1) * eulerianNumber n j)]
  have hterm : Nat.choose (n + (q + 1) - (q + 1)) (n + 1) = 0 := by
    rw [Nat.add_sub_cancel, Nat.choose_succ_self]
  rw [hterm, mul_zero, zero_mul, add_zero]
  have hrhs0 : (0 + 1) * Nat.choose (n + 1 + (q + 1) - 0) (n + 1) * eulerianNumber n 0 =
      eulerianNumber (n + 1) 0 * Nat.choose (n + 1 + (q + 1) - 0) (n + 1) := by simp
  rw [hrhs0, add_right_comm, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ => worpitzky_succ_sum_term n q k,
    ← Finset.sum_range_succ' (fun j =>
      eulerianNumber (n + 1) j * Nat.choose (n + 1 + (q + 1) - j) (n + 1))]

/-- Worpitzky's identity:
`(q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), A(n, j) * Nat.choose (n + q - j) n`. -/
theorem add_one_pow_eq_sum_eulerianNumber_mul_choose (n q : ℕ) :
    (q + 1) ^ n = ∑ j ∈ Finset.range (q + 1), eulerianNumber n j * Nat.choose (n + q - j) n := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.sum_range_succ']
    simp [eulerianNumber_eq_zero_of_sub_one_lt]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    cases q with
    | zero => simp
    | succ q => exact worpitzky_succ_sum n q

/-- Closed form for `A(n, 1) = 2 ^ n - n - 1`. -/
theorem eulerianNumber_one_right (n : ℕ) : eulerianNumber n 1 = 2 ^ n - n - 1 := by
  have hw := add_one_pow_eq_sum_eulerianNumber_mul_choose n 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hw
  simp only [Nat.sub_zero, Nat.add_sub_cancel, eulerianNumber_zero_right, Nat.one_mul,
    Nat.choose_succ_self_right, Nat.choose_self, Nat.mul_one] at hw
  have h1 : eulerianNumber n 1 = 2 ^ n - (n + 1) := Nat.eq_sub_of_add_eq' hw.symm
  rw [h1, Nat.sub_sub]

/-- The closed form of `A(n, 1)` without truncated subtraction: `A(n, 1) + n + 1 = 2 ^ n`. -/
theorem eulerianNumber_one_right_add_add_one (n : ℕ) : eulerianNumber n 1 + n + 1 = 2 ^ n := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  rw [eulerianNumber_one_right]
  omega

/-- The alternating sums of the explicit formula satisfy the Eulerian recurrence; this is the
inductive step of `TauCeti.cast_eulerianNumber_eq_sum`. -/
private lemma sum_neg_one_pow_mul_choose_mul_pow_succ (n m : ℕ) :
    ∑ j ∈ range (m + 1), (-1) ^ j * ((n + 1 + 1).choose j : ℤ) * ((m : ℤ) + 1 - j) ^ (n + 1) =
      (m + 1) * ∑ j ∈ range (m + 1), (-1) ^ j * ((n + 1).choose j : ℤ) * ((m : ℤ) + 1 - j) ^ n +
      ((n : ℤ) + 1 - m) * ∑ j ∈ range m, (-1) ^ j * ((n + 1).choose j : ℤ) * ((m : ℤ) - j) ^ n := by
  rw [sum_range_succ', sum_range_succ', mul_add, mul_sum, mul_sum]
  -- After splitting off `j = 0`, the identity holds term by term, by Pascal's rule and
  -- `(i + 1) * C(n + 1, i + 1) = (n + 1 - i) * C(n + 1, i)`.
  have key : ∀ i ∈ range m,
      (-1) ^ (i + 1) * ((n + 1 + 1).choose (i + 1) : ℤ) * ((m : ℤ) + 1 - (i + 1 : ℕ)) ^ (n + 1) =
        (m + 1) * ((-1) ^ (i + 1) * ((n + 1).choose (i + 1) : ℤ) *
          ((m : ℤ) + 1 - (i + 1 : ℕ)) ^ n) +
        ((n : ℤ) + 1 - m) * ((-1) ^ i * ((n + 1).choose i : ℤ) * ((m : ℤ) - i) ^ n) := by
    intro i _
    have hpascal : ((n + 1 + 1).choose (i + 1) : ℤ) =
        (n + 1).choose i + (n + 1).choose (i + 1) := by
      exact_mod_cast Nat.choose_succ_succ (n + 1) i
    have hmul : ((n + 1).choose (i + 1) : ℤ) * (i + 1) = (n + 1).choose i * ((n : ℤ) + 1 - i) := by
      have := Nat.cast_choose_mul_sub (R := ℤ) (n + 1) i
      push_cast at this
      linear_combination -this
    rw [hpascal]
    push_cast
    linear_combination (-1) ^ i * ((m : ℤ) - i) ^ n * hmul
  rw [sum_congr rfl key, sum_add_distrib]
  push_cast [Nat.choose_zero_right]
  ring

/-- The alternating-sum formula for the Eulerian numbers:
`A(n, q) = ∑ j ∈ Finset.range (q + 1), (-1) ^ j * Nat.choose (n + 1) j * (q + 1 - j) ^ n`,
computed in `ℤ`. -/
theorem cast_eulerianNumber_eq_sum (n q : ℕ) :
    (eulerianNumber n q : ℤ) =
      ∑ j ∈ range (q + 1), (-1) ^ j * ((n + 1).choose j : ℤ) * ((q : ℤ) + 1 - j) ^ n := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp
    | succ q =>
      rw [eulerianNumber_eq_zero_of_sub_one_lt (by omega), sum_range_succ', sum_range_succ']
      simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases q with
    | zero => simp
    | succ k =>
      have hrec : (eulerianNumber (n + 1) (k + 1) : ℤ) =
          (k + 2) * eulerianNumber n (k + 1) + ((n : ℤ) - k) * eulerianNumber n k := by
        rw [eulerianNumber_succ_succ]
        rcases le_or_gt k n with h | h
        · push_cast [Nat.cast_sub h]
          ring
        · rw [eulerianNumber_eq_zero_of_sub_one_lt (q := k) (by omega)]
          simp
      have hsum := sum_neg_one_pow_mul_choose_mul_pow_succ n (k + 1)
      push_cast at hsum
      rw [hrec, ih, ih]
      push_cast
      linear_combination -hsum

/-- `8 (n + 1) ≤ 2ⁿ` for `n ≥ 6`. -/
private theorem eight_mul_add_one_le_two_pow {n : ℕ} (hn : 6 ≤ n) : 8 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

/-- `7 · 2ⁿ ≤ 8 A(n, 1)` for `n ≥ 6`: `A(n, 1)` is at least `7 / 8` of `2ⁿ`. -/
theorem seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right {n : ℕ} (hn : 6 ≤ n) :
    7 * 2 ^ n ≤ 8 * eulerianNumber n 1 := by
  have h8 := eight_mul_add_one_le_two_pow hn
  rw [eulerianNumber_one_right]
  omega

/-- An Eulerian number `A(n, q)` is positive if and only if `q ≤ n - 1`. -/
@[simp]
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
@[simp]
theorem eulerianNumber_eq_zero_iff {n q : ℕ} : eulerianNumber n q = 0 ↔ n - 1 < q := by
  have h := @eulerianNumber_pos_iff n q
  omega

/-- For `q < n`, the Eulerian number `A(n, q)` is positive. -/
theorem eulerianNumber_pos_of_lt {n q : ℕ} (hq : q < n) : 0 < eulerianNumber n q :=
  eulerianNumber_pos_iff.2 (by omega)

/-- For `1 ≤ q ≤ n - 2`, the Eulerian number `A(n, q)` is at least `2`. -/
theorem two_le_eulerianNumber {n q : ℕ} (hq : 1 ≤ q) (hqn : q + 2 ≤ n) :
    2 ≤ eulerianNumber n q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [eulerianNumber_succ_succ]
  -- The first term of the recurrence is `(p + 2) A(m, p + 1)` with `A(m, p + 1) ≥ 1`.
  calc 2 = 2 * 1 := rfl
    _ ≤ (p + 2) * eulerianNumber m (p + 1) :=
        Nat.mul_le_mul (by omega) (eulerianNumber_pos_of_lt (by omega))
    _ ≤ _ := Nat.le_add_right _ _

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
        rw [eulerianNumber_zero_right]
        exact eulerianNumber_pos_of_lt (by omega)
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
    rcases eq_or_ne j 0 with rfl | hj0
    · obtain rfl : n = 0 := by omega
      obtain rfl : i = 0 := by omega
      exact le_rfl
    · rw [eulerianNumber_eq_zero_of_sub_one_lt (by omega)]
      exact Nat.zero_le _

/-- Exponential upper bound `A(n, q) ≤ (q + 1) ^ n`. -/
theorem eulerianNumber_le_add_one_pow (n q : ℕ) : eulerianNumber n q ≤ (q + 1) ^ n := by
  rw [add_one_pow_eq_sum_eulerianNumber_mul_choose n q]
  have hmem : q ∈ Finset.range (q + 1) := Finset.mem_range.2 (Nat.lt_succ_self q)
  have hle := Finset.single_le_sum
    (f := fun j => eulerianNumber n j * Nat.choose (n + q - j) n)
    (fun _ _ => Nat.zero_le _) hmem
  simpa using hle

/-- Factorial upper bound `A(n, q) ≤ n!`. -/
theorem eulerianNumber_le_factorial (n q : ℕ) : eulerianNumber n q ≤ Nat.factorial n := by
  rw [eulerianNumber_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (by simp [Fintype.card_perm])

/-- Natural-number lower bound `(q + 1) ^ n ≤ (n + 1) * q ^ n + A(n, q)`. -/
theorem add_one_pow_le_add_eulerianNumber (n q : ℕ) :
    (q + 1) ^ n ≤ (n + 1) * q ^ n + eulerianNumber n q := by
  cases q with
  | zero =>
    simp only [zero_add, one_pow, eulerianNumber_zero_right]
    omega
  | succ q =>
    rw [add_one_pow_eq_sum_eulerianNumber_mul_choose n (q + 1), Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.choose_self, Nat.mul_one]
    refine Nat.add_le_add_right ?_ _
    calc
      ∑ j ∈ Finset.range (q + 1), eulerianNumber n j * Nat.choose (n + (q + 1) - j) n
          ≤ ∑ j ∈ Finset.range (q + 1),
              eulerianNumber n j * ((n + 1) * Nat.choose (n + q - j) n) := by
        refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
        have hjq : j < q + 1 := Finset.mem_range.1 hj
        have hm : n + (q + 1) - j = (n + q - j) + 1 := by omega
        rw [hm]
        exact Nat.choose_succ_le_succ_mul (by omega)
      _ = (n + 1) * ∑ j ∈ Finset.range (q + 1),
            eulerianNumber n j * Nat.choose (n + q - j) n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = (n + 1) * (q + 1) ^ n := by rw [← add_one_pow_eq_sum_eulerianNumber_mul_choose n q]

/-- Integer lower bound `(q + 1) ^ n - (n + 1) * q ^ n ≤ A(n, q)`. -/
theorem sub_le_eulerianNumber (n q : ℕ) :
    ((q + 1 : ℤ) ^ n - (n + 1 : ℤ) * (q : ℤ) ^ n) ≤ (eulerianNumber n q : ℤ) := by
  have h : ((q + 1 : ℕ) ^ n : ℤ) ≤ (((n + 1) * q ^ n + eulerianNumber n q : ℕ) : ℤ) :=
    Int.ofNat_le.2 (add_one_pow_le_add_eulerianNumber n q)
  push_cast at h
  linarith

/-- The coefficients of the Eulerian polynomials satisfy the Eulerian recurrence:
`[X ^ (k + 1)] A_{n + 1} = (k + 2) [X ^ (k + 1)] A_n + (n - k) [X ^ k] A_n`. -/
private theorem coeff_eulerianPolynomial_succ_succ (n k : ℕ) :
    (eulerianPolynomial (n + 1)).coeff (k + 1) =
      (k + 2 : ℤ) * (eulerianPolynomial n).coeff (k + 1) +
        ((n : ℤ) - k) * (eulerianPolynomial n).coeff k := by
  have hring : Polynomial.X * (1 - Polynomial.X) * (eulerianPolynomial n).derivative =
      Polynomial.X * (eulerianPolynomial n).derivative -
        Polynomial.X * (Polynomial.X * (eulerianPolynomial n).derivative) := by ring
  rw [eulerianPolynomial_succ, hring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, one_add_mul, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_X_mul_derivative]
  ring

/-- The `q`-th coefficient of `TauCeti.eulerianPolynomial n` is `eulerianNumber n q`. -/
@[simp]
theorem coeff_eulerianPolynomial (n q : ℕ) :
    (eulerianPolynomial n).coeff q = (eulerianNumber n q : ℤ) := by
  induction n generalizing q with
  | zero =>
    rw [eulerianPolynomial_zero, Polynomial.coeff_one]
    cases q <;> simp [eulerianNumber_eq_zero_of_sub_one_lt]
  | succ n ih =>
    cases q with
    | zero =>
      rw [eulerianPolynomial_succ, eulerianNumber_zero_right]
      simp [ih 0]
    | succ k =>
      rw [coeff_eulerianPolynomial_succ_succ, eulerianNumber_succ_succ, ih (k + 1), ih k]
      by_cases hkn : k ≤ n
      · have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Int.ofNat_sub hkn
        push_cast
        rw [hsub]
      · have hzero : eulerianNumber n k = 0 := eulerianNumber_eq_zero_of_sub_one_lt (by omega)
        have hnk : n - k = 0 := by omega
        simp [hzero, hnk]

/-- Expansion of `TauCeti.eulerianPolynomial n` in terms of `eulerianNumber n q`. -/
theorem eulerianPolynomial_eq_sum (n : ℕ) :
    eulerianPolynomial n =
      ∑ q ∈ Finset.range (n + 1), Polynomial.C (eulerianNumber n q : ℤ) * Polynomial.X ^ q := by
  have hdeg : (eulerianPolynomial n).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
      rw [coeff_eulerianPolynomial, eulerianNumber_eq_zero_of_sub_one_lt (by omega), Nat.cast_zero]
  simpa [coeff_eulerianPolynomial] using
    (eulerianPolynomial n).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)

/-- The Eulerian polynomial `TauCeti.eulerianPolynomial n` has degree `n - 1`. -/
@[simp]
theorem natDegree_eulerianPolynomial (n : ℕ) : (eulerianPolynomial n).natDegree = n - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun q hq => by
      rw [coeff_eulerianPolynomial, eulerianNumber_eq_zero_of_sub_one_lt hq, Nat.cast_zero]
  · rw [coeff_eulerianPolynomial]
    exact_mod_cast (eulerianNumber_pos_iff.2 le_rfl).ne'

/-- The Eulerian polynomial `TauCeti.eulerianPolynomial n` is monic: its top coefficient is
`A(n, n - 1) = 1`. -/
theorem monic_eulerianPolynomial (n : ℕ) : (eulerianPolynomial n).Monic := by
  have h : eulerianNumber n (n - 1) = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact eulerianNumber_zero_right 0
    · simpa [eulerianNumber_zero_right] using eulerianNumber_symm hn
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_eulerianPolynomial,
    coeff_eulerianPolynomial, h, Nat.cast_one]

section Checks

example : eulerianNumber 2 0 = 1 := by simp
example : eulerianNumber 2 1 = 1 := by simp [eulerianNumber_one_right]
example : eulerianNumber 3 1 = 4 := by simp [eulerianNumber_one_right]
example : eulerianNumber 4 1 = 11 := by simp [eulerianNumber_one_right]
example : eulerianNumber 4 2 = 11 := by
  have := eulerianNumber_symm (n := 4) (q := 1) (by omega)
  simpa [eulerianNumber_one_right] using this
example : eulerianNumber 5 1 = 26 := by simp [eulerianNumber_one_right]
example : eulerianNumber 5 2 = 66 := by
  rw [eulerianNumber_succ_succ 4 1]
  have h42 : eulerianNumber 4 2 = 11 := by
    have := eulerianNumber_symm (n := 4) (q := 1) (by omega)
    simpa [eulerianNumber_one_right] using this
  simp [eulerianNumber_one_right, h42]

end Checks

end TauCeti
