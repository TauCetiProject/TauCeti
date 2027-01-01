/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Basic
public import TauCeti.LinearAlgebra.Matrix.PathWeight

/-!
# Max-plus matrix powers are heaviest walks

A square matrix `A` with entries in `WithBot R` is the weighted digraph with an arc `i → j` of
weight `A i j` for every finite entry. A walk of length `k` is a word `w : Fin (k + 1) → n`, of
weight `A.walkWeight w = ∑ t, A (w t) (w (t + 1))`; it is `⊥` exactly when the walk uses an
entry `⊥`. The entry `(i, j)` of the `k`-th max-plus power `mpPow A k` is the largest weight of a
walk of length `k` from `i` to `j`, and `⊥` when there is no walk of finite weight
(`Matrix.mpPow_apply`).

The path comparison lemmas connect max-plus powers to additive weights on an arbitrary quiver
whose arrows include all finite matrix entries.

Consequently `mpPow A k` is finite exactly at the positive entries of the ordinary `k`-th power of
the real `0/1` pattern matrix `Matrix.mpPattern A` (`1` at the finite entries of `A` and `0` at the
entries `⊥`). This is how Mathlib's irreducibility and primitivity of nonnegative real matrices
apply to max-plus matrices.

## Main definitions

* `Matrix.mpPattern A`: the real `0/1` matrix of the finite entries of `A`.

## Main results

* `Matrix.mpPow_apply`: `mpPow A k i j` is the supremum of `A.walkWeight w` over the walks `w`
  of length `k` from `i` to `j`.
* `Matrix.mpPow_ne_bot_iff_exists_walk`: `mpPow A k i j` is finite if and only if some walk of
  length `k` from `i` to `j` uses only finite entries of `A`.
* `Matrix.mpPow_ne_bot_iff_pow_mpPattern_pos`: `mpPow A k i j` is finite if and only if
  `0 < (mpPattern A ^ k) i j`.
* `Matrix.isIrreducible_mpPattern_iff`: `mpPattern A` is irreducible if and only if every index
  reaches every index by a walk of positive length along finite entries.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, §2.3.1–2.3.2 (where the arc of the entry
  `A i j` is drawn from `j` to `i`).
-/

public section

open Finset

namespace Matrix

variable {n R : Type*}

section Walk

variable [Fintype n] [DecidableEq n] [AddCommMonoid R] [LinearOrder R]

omit [Fintype n] [DecidableEq n] [LinearOrder R] in
/-- The weight of a walk is finite if and only if every arc of the walk has finite weight. -/
theorem walkWeight_ne_bot_iff (A : Matrix n n (WithBot R)) {k : ℕ} (w : Fin (k + 1) → n) :
    A.walkWeight w ≠ ⊥ ↔ ∀ t : Fin k, A (w t.castSucc) (w t.succ) ≠ ⊥ := by
  simp [walkWeight_def, WithBot.sum_eq_bot_iff]

variable [IsOrderedAddMonoid R]

/-- The entry `(i, j)` of the `k`-th max-plus power is the largest weight of a walk of length `k`
from `i` to `j`, the supremum of the empty family being `⊥`. -/
theorem mpPow_apply (A : Matrix n n (WithBot R)) (k : ℕ) (i j : n) :
    mpPow A k i j =
      (univ.filter fun w : Fin (k + 1) → n ↦ w 0 = i ∧ w (Fin.last k) = j).sup A.walkWeight := by
  induction k generalizing j with
  | zero =>
    rcases eq_or_ne i j with rfl | hij
    · refine le_antisymm ?_ (Finset.sup_le fun w _ ↦ by simp)
      rw [mpPow_zero, mpOne_apply_self]
      exact le_sup_of_le (b := fun _ ↦ i) (by simp) (by simp)
    · rw [mpPow_zero, mpOne_apply_of_ne hij, eq_comm, Finset.sup_eq_bot_iff]
      simp only [mem_filter, mem_univ, true_and, Fin.last_zero, and_imp]
      exact fun w hi hj ↦ absurd (hi.symm.trans hj) hij
  | succ k ih =>
    rw [mpPow_succ, mpMul_apply]
    simp_rw [ih, WithBot.finset_sup_add]
    refine le_antisymm (Finset.sup_le fun l _ ↦ Finset.sup_le fun w hw ↦ ?_)
      (Finset.sup_le fun w hw ↦ ?_)
    · -- extend a walk to `l` by the arc `l → j`
      rw [mem_filter] at hw
      refine le_sup_of_le (b := Fin.snoc w j) (mem_filter.2 ⟨mem_univ _, ?_, Fin.snoc_last _ _⟩) ?_
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hw.2.1]
      · rw [walkWeight_snoc, hw.2.2]
    · -- split off the last arc of a walk to `j`
      rw [mem_filter] at hw
      refine le_sup_of_le (b := Fin.init w (Fin.last k)) (mem_univ _) ?_
      refine le_sup_of_le (b := Fin.init w) (mem_filter.2 ⟨mem_univ _, ?_, rfl⟩) ?_
      · simpa [Fin.init] using hw.2.1
      · rw [← hw.2.2, ← walkWeight_snoc, Fin.snoc_init_self]

/-- The entry `(i, j)` of the `k`-th max-plus power is finite if and only if some walk of length
`k` from `i` to `j` uses only finite entries. -/
theorem mpPow_ne_bot_iff_exists_walk (A : Matrix n n (WithBot R)) (k : ℕ) (i j : n) :
    mpPow A k i j ≠ ⊥ ↔ ∃ w : Fin (k + 1) → n, w 0 = i ∧ w (Fin.last k) = j ∧
      ∀ t : Fin k, A (w t.castSucc) (w t.succ) ≠ ⊥ := by
  simp [mpPow_apply, Finset.sup_eq_bot_iff, ← walkWeight_ne_bot_iff]

/-- Each entry of a positive max-plus power is attained by a walk of that length, including
when its weight is `⊥`. -/
theorem exists_walkWeight_eq_mpPow_succ (A : Matrix n n (WithBot R)) (k : ℕ) (i j : n) :
    ∃ w : Fin (k + 2) → n, w 0 = i ∧ w (Fin.last (k + 1)) = j ∧
      A.walkWeight w = A.mpPow (k + 1) i j := by
  obtain ⟨w, hw, hweight⟩ := (univ.filter fun w : Fin (k + 2) → n ↦
    w 0 = i ∧ w (Fin.last (k + 1)) = j).exists_mem_eq_sup
      ⟨Fin.cons i (fun _ ↦ j), by simp⟩ A.walkWeight
  obtain ⟨-, hfirst, hlast⟩ := mem_filter.mp hw
  exact ⟨w, hfirst, hlast, hweight.symm.trans (A.mpPow_apply (k + 1) i j).symm⟩

/-- A closed walk weighs at most the diagonal entry, at its first vertex, of the max-plus power
of its length. -/
theorem cycleWeight_le_mpPow_apply_self (A : Matrix n n (WithBot R)) {k : ℕ}
    (c : Fin (k + 1) → n) : A.cycleWeight c ≤ A.mpPow (k + 1) (c 0) (c 0) := by
  rw [cycleWeight_eq_walkWeight, mpPow_apply]
  exact Finset.le_sup (by
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.snoc_apply_zero (α := fun _ ↦ n),
      Fin.snoc_last, and_self])

/-- Each diagonal entry of a positive max-plus power is the weight of a closed walk of that
length through the index. -/
theorem exists_cycleWeight_eq_mpPow_apply_self (A : Matrix n n (WithBot R)) (k : ℕ) (i : n) :
    ∃ c : Fin (k + 1) → n, c 0 = i ∧ A.cycleWeight c = A.mpPow (k + 1) i i := by
  obtain ⟨w, hfirst, hlast, hweight⟩ := A.exists_walkWeight_eq_mpPow_succ k i i
  refine ⟨Fin.init w, by simpa [Fin.init] using hfirst, ?_⟩
  rw [A.cycleWeight_init w (hlast.trans hfirst.symm), hweight]

section Quiver

variable [Quiver n]

/-- The additive weight of a quiver path is bounded by the corresponding max-plus power,
when each arrow is weighted by its matrix entry. -/
theorem addWeight_le_mpPow (A : Matrix n n (WithBot R))
    {i j : n} (p : Quiver.Path i j) :
    p.addWeight (fun {i j} _ ↦ A i j) ≤ mpPow A p.length i j := by
  induction p with
  | nil => simp [Quiver.Path.addWeight_nil]
  | @cons j l p e ih =>
    rw [Quiver.Path.addWeight_cons, Quiver.Path.length_cons, mpPow_succ, mpMul_apply]
    exact (add_le_add ih le_rfl).trans
      (le_sup (f := fun k ↦ mpPow A p.length i k + A k l) (mem_univ j))

omit [IsOrderedAddMonoid R] in
/-- A finite entry of a max-plus power is attained by a path of that length in any quiver
containing the finite entries of the matrix as arrows. -/
theorem exists_path_length_eq_addWeight_eq_mpPow (A : Matrix n n (WithBot R))
    (hA : ∀ i j, A i j ≠ ⊥ → Nonempty (i ⟶ j))
    {k : ℕ} {i j : n} (h : mpPow A k i j ≠ ⊥) :
    ∃ p : Quiver.Path i j, p.length = k ∧ p.addWeight (fun {i j} _ ↦ A i j) = mpPow A k i j := by
  classical
  induction k generalizing j with
  | zero =>
    have hij : i = j := by simpa [mpOne_apply] using h
    subst j
    exact ⟨.nil, rfl, by simp [Quiver.Path.addWeight_nil]⟩
  | succ k ih =>
    have : Nonempty n := ⟨i⟩
    obtain ⟨l, _, hl⟩ := univ.exists_mem_eq_sup univ_nonempty
      (fun l ↦ mpPow A k i l + A l j)
    have heq : mpPow A (k + 1) i j = mpPow A k i l + A l j := by
      simpa [mpPow_succ, mpMul_apply] using hl
    have hfin : mpPow A k i l ≠ ⊥ ∧ A l j ≠ ⊥ := by
      simpa [heq, WithBot.add_eq_bot] using h
    obtain ⟨p, hp, hw⟩ := ih hfin.1
    obtain ⟨e⟩ := hA l j hfin.2
    exact ⟨p.cons e, by simp [hp], by simp [Quiver.Path.addWeight_cons, hw, heq]⟩

end Quiver

end Walk

section Pattern

variable [LinearOrder R]

/-- The real `0/1` pattern of a max-plus matrix: `1` at the finite entries of `A` and `0` at the
entries `⊥`. Its ordinary powers record which entries of the max-plus powers of `A` are finite
(`Matrix.mpPow_ne_bot_iff_pow_mpPattern_pos`). -/
def mpPattern (A : Matrix n n (WithBot R)) : Matrix n n ℝ :=
  of fun i j ↦ if A i j = ⊥ then 0 else 1

theorem mpPattern_apply (A : Matrix n n (WithBot R)) (i j : n) :
    mpPattern A i j = if A i j = ⊥ then 0 else 1 :=
  (rfl)

@[simp]
theorem mpPattern_apply_of_eq_bot {A : Matrix n n (WithBot R)} {i j : n} (h : A i j = ⊥) :
    mpPattern A i j = 0 := by
  simp [mpPattern_apply, h]

@[simp]
theorem mpPattern_apply_of_ne_bot {A : Matrix n n (WithBot R)} {i j : n} (h : A i j ≠ ⊥) :
    mpPattern A i j = 1 := by
  simp [mpPattern_apply, h]

theorem mpPattern_apply_nonneg (A : Matrix n n (WithBot R)) (i j : n) : 0 ≤ mpPattern A i j := by
  rw [mpPattern_apply]
  split_ifs <;> norm_num

theorem mpPattern_apply_pos_iff (A : Matrix n n (WithBot R)) (i j : n) :
    0 < mpPattern A i j ↔ A i j ≠ ⊥ := by
  rw [mpPattern_apply]
  split_ifs with h <;> simp [h]

/-- Adding a finite constant to every entry keeps the pattern. -/
@[simp]
theorem mpPattern_map_add [Add R] (A : Matrix n n (WithBot R)) (a : R) :
    mpPattern (A.map (· + (a : WithBot R))) = mpPattern A := by
  ext i j
  simp [mpPattern_apply]

/-- The pattern of finite entries of the max-plus identity matrix is the identity matrix. -/
@[simp]
theorem mpPattern_mpOne [DecidableEq n] [Zero R] :
    mpPattern (mpOne : Matrix n n (WithBot R)) = 1 := by
  ext i j
  simp [mpPattern_apply, mpOne_apply, Matrix.one_apply]

variable [Fintype n] [DecidableEq n] [Add R] [Zero R]

/-- The entry `(i, j)` of the `k`-th max-plus power is finite if and only if the entry `(i, j)` of
the `k`-th power of the pattern matrix is positive: both say that some walk of length `k` from `i`
to `j` uses only finite entries. -/
theorem mpPow_ne_bot_iff_pow_mpPattern_pos (A : Matrix n n (WithBot R)) (k : ℕ) (i j : n) :
    mpPow A k i j ≠ ⊥ ↔ 0 < (mpPattern A ^ k) i j := by
  induction k generalizing j with
  | zero =>
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, one_apply_ne hij]
  | succ k ih =>
    have hnonneg := pow_apply_nonneg (mpPattern_apply_nonneg A) k
    rw [mpPow_succ, mpMul_apply, pow_succ, Matrix.mul_apply, Ne, Finset.sup_eq_bot_iff,
      sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg (hnonneg i l) (mpPattern_apply_nonneg A l j)]
    simp only [mem_univ, true_implies, not_forall, WithBot.add_eq_bot, not_or, true_and]
    refine exists_congr fun l ↦ ?_
    rw [← Ne, ← Ne, ih, ← mpPattern_apply_pos_iff A l j]
    exact ⟨fun h ↦ mul_pos h.1 h.2, fun h ↦ (pos_and_pos_or_neg_and_neg_of_mul_pos h).resolve_right
      fun h' ↦ (hnonneg i l).not_gt h'.1⟩

/-- The pattern of a max-plus matrix is irreducible if and only if every index, itself included,
reaches every index by a walk of positive length along finite entries. -/
theorem isIrreducible_mpPattern_iff (A : Matrix n n (WithBot R)) :
    (mpPattern A).IsIrreducible ↔ ∀ i j, ∃ k, 0 < k ∧ mpPow A k i j ≠ ⊥ := by
  simp only [isIrreducible_iff_exists_pow_pos (mpPattern_apply_nonneg A),
    mpPow_ne_bot_iff_pow_mpPattern_pos, gt_iff_lt]

end Pattern

/-- A finite max-plus power entry is attained by a path of the same length in the quiver
of the matrix's finite entries. -/
theorem exists_mpPattern_path_length_eq_addWeight_eq_mpPow
    [Fintype n] [DecidableEq n] [AddCommMonoid R] [LinearOrder R]
    (A : Matrix n n (WithBot R)) {k : ℕ} {i j : n} (h : A.mpPow k i j ≠ ⊥) :
    let := toQuiver A.mpPattern
    ∃ p : Quiver.Path i j, p.length = k ∧ p.addWeight (fun {i j} _ ↦ A i j) = A.mpPow k i j := by
  let := toQuiver A.mpPattern
  exact A.exists_path_length_eq_addWeight_eq_mpPow
    (fun x y hxy ↦ ⟨PLift.up ((A.mpPattern_apply_pos_iff x y).mpr hxy)⟩) h

end Matrix
