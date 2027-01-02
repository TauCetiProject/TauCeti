/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel

/-!
# Reversal on `Fin`

On `Fin 2` the reversal `Fin.rev` exchanges the two elements, so every index is either a given
index or its reverse: `Fin.fin_two_eq_or_eq_rev`. This is how the two branches of an edge of a
graph, indexed by `Fin 2`, are told apart.

On `Fin (n + 1)` the reversal is `j ↦ n - j`, so a condition on the indices `j` and `n - j` can be
restated over the natural numbers `m ≤ n` with `m = n - j`: `Fin.forall_imp_sub_iff_forall_le`.

Cast into an additive commutative group with one, the reversal of `i : Fin n` is `n - 1 - i`:
`Fin.natCast_val_rev`. In the cyclic group `Fin n` itself, the reversal of `j` is `-j - 1`:
`Fin.neg_sub_one`.

The transposition of an index `a` and its reverse commutes with the reversal:
`Fin.rev_swap_rev_apply`. In general a permutation `σ` commutes with the reversal if and only if
`σ i.rev = (σ i).rev` for all `i`: `Fin.commute_revPerm_iff`.

The reversal of `Fin (p + q)` exchanges its two blocks, each reversed:
`Fin.rev_castAdd_eq_cast_natAdd`, `Fin.rev_natAdd_eq_cast_castAdd`. On values, `rev k` is at least
`q` exactly when `k` is less than `p` (`Fin.le_val_rev_iff`), and less than `q` exactly when `k` is
at least `p` (`Fin.val_rev_lt_iff`).

`Fin.neg_one_pow_rev_add_rev_add_one` shows that reversing both indices preserves the sign
`(-1) ^ (i + j + 1)`. This is the parity identity used by signed graph automorphisms.
`Fin.neg_one_pow_val_rev_mul` compares the signs `(-1) ^ j` and `(-1) ^ (n - j)` with the
reversal signs `(-1) ^ n.choose 2` and `(-1) ^ (n + 1).choose 2`, as needed to commute a
reversal of vertices with a simplicial differential.

`Fin.eq_of_eq_rev_of_eq_rev` records that `Fin.rev` has at most one fixed point in `Fin n`,
`Fin.ne_rev_of_even` rules out fixed points in `Fin n` when `n` is even, and
`Fin.rev_mid` and `Fin.rev_eq_self_iff_eq_mid` characterize the unique fixed point in
`Fin (2 * ϱ + 1)`. Every index of `Fin l` is one of the first `l / 2`, the reversal of one of
them, or fixed by reversal: `Fin.exists_castLE_eq_or_rev_castLE_eq_or_rev_eq`.

Reading a tuple reversed, through a map `f`, turns the update of an entry `k` into the update of
the entry `rev k`: `Fin.comp_update_comp_rev`.
-/

public section

namespace Fin

/-- An index of `Fin 2` is either a given index or its reverse. -/
theorem fin_two_eq_or_eq_rev (i j : Fin 2) : j = i ∨ j = i.rev := by
  revert i j
  decide

/-- Reindex a condition on the indices `j : Fin (n + 1)` and their reversals `n - j` by the
natural numbers `m = n - j ≤ n`. -/
theorem forall_imp_sub_iff_forall_le {n : ℕ} {p q : ℕ → Prop} :
    (∀ j : Fin (n + 1), p j → q (n - j)) ↔ ∀ m ≤ n, p (n - m) → q m := by
  refine ⟨fun h m hm hp ↦ ?_, fun h j hp ↦ h _ (Nat.sub_le n j) ?_⟩
  · simpa [Nat.sub_sub_self hm] using h ⟨n - m, by omega⟩ hp
  · rwa [Nat.sub_sub_self (Nat.lt_succ_iff.1 j.isLt)]

/-- Cast to an additive commutative group with one, the reversal of `i : Fin n` is `n - 1 - i`,
without the truncated subtraction of `Fin.val_rev`. -/
theorem natCast_val_rev {R : Type*} [AddCommGroupWithOne R] {n : ℕ} (i : Fin n) :
    ((i.rev : ℕ) : R) = n - 1 - i := by
  rw [Fin.val_rev, Nat.cast_sub i.isLt]
  push_cast
  abel

/-- In the cyclic group `Fin n`, the reversal of `j` is `-j - 1`. -/
theorem neg_sub_one {n : ℕ} [NeZero n] (j : Fin n) : -j - 1 = j.rev := by
  obtain _ | n := n
  · exact j.elim0
  · rw [← last_sub, ← neg_neg (last n), neg_last]
    abel

/-- An index is at most its reversal exactly when it lies in the first `(n + 1) / 2` indices,
including the middle index when `n` is odd. -/
theorem le_rev_iff_val_lt {n : ℕ} (i : Fin n) : i ≤ i.rev ↔ (i : ℕ) < (n + 1) / 2 := by
  simp only [le_iff_val_le_val, val_rev]
  omega

/-- A permutation of `Fin n` commutes with the reversal if and only if it maps the reverse of each
index to the reverse of its image. -/
theorem commute_revPerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    Commute σ revPerm ↔ ∀ i, σ i.rev = (σ i).rev := by
  simp [commute_iff_eq, Equiv.ext_iff]

/-- The transposition of `a` and `rev a` commutes with `rev`. -/
theorem rev_swap_rev_apply {n : ℕ} (a i : Fin n) :
    (Equiv.swap a a.rev i).rev = Equiv.swap a a.rev i.rev := by
  rw [rev_injective.map_swap, rev_rev, Equiv.swap_comm]

/-- Reversing both indices of a pair in `Fin n` preserves the parity of their sum, so the sign
`(-1) ^ (i + j + 1)` attached to a root `ε_i - ε_j` is unchanged by the reversal. -/
theorem neg_one_pow_rev_add_rev_add_one {M : Type*} [Monoid M] [HasDistribNeg M] {n : ℕ}
    (i j : Fin n) :
    (-1 : M) ^ ((j.rev : ℕ) + (i.rev : ℕ) + 1) = (-1) ^ ((i : ℕ) + (j : ℕ) + 1) :=
  neg_one_pow_congr (by simp only [Nat.even_iff, Fin.val_rev]; omega)

/-- The sign `(-1) ^ j` of the coface `j` of `n + 1` vertices, times the sign of the reversal of
`n + 1` vertices, is the sign of the coface `rev j` times the sign of the reversal of `n`
vertices. -/
theorem neg_one_pow_val_rev_mul {M : Type*} [Monoid M] [HasDistribNeg M] {n : ℕ}
    (j : Fin (n + 1)) :
    (-1 : M) ^ (j.rev : ℕ) * (-1) ^ n.choose 2 = (-1) ^ (n + 1).choose 2 * (-1) ^ (j : ℕ) := by
  rw [← pow_add, ← pow_add, Nat.choose_succ_succ', Nat.choose_one_right]
  exact neg_one_pow_congr (by
    have := j.isLt
    simp only [Nat.reduceAdd, Nat.even_iff, Fin.val_rev]
    omega)

/-- Reversed, the first `p` indices of `Fin (p + q)` are the last `p` indices of `Fin (q + p)`,
each reversed. -/
theorem rev_castAdd_eq_cast_natAdd {p q : ℕ} (i : Fin p) :
    (castAdd q i).rev = Fin.cast (Nat.add_comm q p) (natAdd q i.rev) := by
  ext
  simp only [val_rev, val_castAdd, val_cast, val_natAdd]
  omega

/-- Reversed, the last `q` indices of `Fin (p + q)` are the first `q` indices of `Fin (q + p)`,
each reversed. -/
theorem rev_natAdd_eq_cast_castAdd {p q : ℕ} (j : Fin q) :
    (natAdd p j).rev = Fin.cast (Nat.add_comm q p) (castAdd p j.rev) := by
  ext
  simp only [val_rev, val_natAdd, val_cast, val_castAdd]
  omega

/-- Reversal sends the first `p` indices of `Fin (p + q)` to its last `p` indices: `rev k` is at
least `q` exactly when `k` is less than `p`. -/
theorem le_val_rev_iff {p q : ℕ} (k : Fin (p + q)) : q ≤ (k.rev : ℕ) ↔ (k : ℕ) < p := by
  rw [val_rev]
  omega

/-- Reversal sends the last `q` indices of `Fin (p + q)` to its first `q` indices: `rev k` is less
than `q` exactly when `k` is at least `p`. -/
theorem val_rev_lt_iff {p q : ℕ} (k : Fin (p + q)) : (k.rev : ℕ) < q ↔ p ≤ (k : ℕ) := by
  rw [val_rev]
  omega

/-- At most one index in `Fin n` is fixed by `Fin.rev`. -/
theorem eq_of_eq_rev_of_eq_rev {n : ℕ} {a b : Fin n} (ha : a = a.rev) (hb : b = b.rev) :
    a = b :=
  Fin.ext (by grind)

/-- On an even-sized index set, reversal exchanges even and odd indices. -/
theorem even_val_rev_iff_of_even {n : ℕ} (i : Fin n) (hn : Even n) :
    Even i.rev.val ↔ ¬ Even i.val := by
  have hi := i.isLt
  simp only [Nat.even_iff, val_rev] at hn ⊢
  omega

/-- When `n` is even, reversal fixes no index of `Fin n`. -/
theorem ne_rev_of_even {n : ℕ} (p : Fin n) (hn : Even n) : p ≠ p.rev := by
  intro heq
  have hval : p.val = n - (p.val + 1) := (congrArg Fin.val heq).trans (Fin.val_rev p)
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  omega

/-- An index is one of the first `l / 2`, a mirror image of one of them, or fixed by
reversal. -/
theorem exists_castLE_eq_or_rev_castLE_eq_or_rev_eq {l : ℕ} (i : Fin l) :
    (∃ k, castLE (Nat.div_le_self l 2) k = i) ∨
      (∃ k, (castLE (Nat.div_le_self l 2) k).rev = i) ∨ i.rev = i := by
  have h := val_rev i
  by_cases h1 : (i : ℕ) < l / 2
  · exact .inl ⟨⟨i, h1⟩, Fin.ext rfl⟩
  by_cases h2 : (i.rev : ℕ) < l / 2
  · exact .inr (.inl ⟨⟨i.rev, h2⟩, rev_eq_iff.mpr (Fin.ext rfl)⟩)
  · exact .inr (.inr (Fin.ext (by omega)))

/-- Reading a tuple reversed through a map `f` turns the update of the entry `k` into the update of
the entry `rev k`. -/
theorem comp_update_comp_rev {α β : Sort*} {n : ℕ} [DecidableEq (Fin n)] (f : α → β)
    (c : Fin n → α) (k : Fin n) (z : α) :
    (fun l => f (Function.update c k z l.rev)) =
      Function.update (fun l => f (c l.rev)) k.rev (f z) := by
  funext l
  simp only [Function.update_apply, rev_eq_iff, apply_ite f]

/-- The middle index `ϱ` of `Fin (2 * ϱ + 1)` is fixed by reversal. -/
@[simp] theorem rev_mid {ϱ : ℕ} : (⟨ϱ, by omega⟩ : Fin (2 * ϱ + 1)).rev = ⟨ϱ, by omega⟩ :=
  Fin.ext (by simp [Fin.val_rev]; omega)

/-- On an odd-sized index set `Fin (2 * ϱ + 1)`, reversal fixes an index if and only if it is
the middle index `ϱ`. -/
theorem rev_eq_self_iff_eq_mid {ϱ : ℕ} (b : Fin (2 * ϱ + 1)) :
    b.rev = b ↔ b = ⟨ϱ, by omega⟩ :=
  ⟨fun h ↦ eq_of_eq_rev_of_eq_rev h.symm rev_mid.symm, fun h ↦ by rw [h, rev_mid]⟩

end Fin
