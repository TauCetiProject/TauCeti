/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Chains with simple or double edges

The diagrams that the classification of finite-type Cartan matrices has to weigh are built out of
**chains**. This file isolates the entry functions for a simply-laced chain and for a chain whose
last edge may be double, together with the summation identities used by weighting arguments.

The diagrams that carry the length constraints of the classification - the stars of
`TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Basic`, the double-edge chains of
`TauCeti.LinearAlgebra.RootSystem.FiniteType.DoubleEdge.Basic`, and the forked double-edge
diagrams of `TauCeti.LinearAlgebra.RootSystem.FiniteType.ForkedDoubleEdge` - are all assembled from
chains and are all excluded by a vector that is linear along each chain they contain. The
simply-laced entry function and row sum are the special case `L = 0` of their type-`B`
counterparts.

## Main definitions

* `TauCeti.chainEntry`: the Cartan-matrix entry of a chain between two positions along it.
* `TauCeti.chainBEntry`: the Cartan-matrix entry of a chain whose last edge may be double.

## Main results

* `TauCeti.chainEntry_eq_cartanMatrix_A`: on `n` positions a chain is Mathlib's
  `CartanMatrix.A n`, the Cartan matrix of type `Aₙ`.
* `TauCeti.chainBEntry_eq_cartanMatrix_B`: on `n` positions, with the short end at the last one, a
  chain of type `B` is Mathlib's `CartanMatrix.B n`.
* `TauCeti.sum_range_chainEntry_mul`: the row of a chain at a position, evaluated at a weight `g`.
  Away from the two ends it is the second difference `2 g (m + 1) - g m - g (m + 2)`, so a weight
  that is linear in the position is annihilated there.
* `TauCeti.sum_range_chainEntry_mul_affine`: the resulting formula for an affine weight.
* `TauCeti.sum_range_chainBEntry_mul`: the corresponding row sum with a double last edge.
* `TauCeti.mulVec_apply_of_eq_chainBEntry`: the same row sum for a matrix indexed by `Fin n`, one
  of whose rows is that of a chain.
* `TauCeti.cartanMatrix_D_apply`: the entries of Mathlib's `CartanMatrix.D n` in terms of the values
  of the indices.
* `TauCeti.cartanMatrix_D_mulVec_of_lt_two`, `TauCeti.cartanMatrix_D_mulVec_two` and
  `TauCeti.cartanMatrix_D_mulVec_add_three`: the rows of Mathlib's `CartanMatrix.D n`, evaluated at
  a vector. The diagram is a chain with a fork at its head, and its nodes from `3` on have the rows
  of a chain.

## References

The chain weighting is the calculation of J. E. Humphreys, *Introduction to Lie Algebras and
Representation Theory*, §11.4, and Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §4.
-/

public section

namespace TauCeti

open Matrix

/-- The Cartan-matrix entry of a **chain of type `B`** between the positions `s` and `t`, the last
position being `L`: `2` on the diagonal, `-1` between consecutive positions, and `-2` from the
position before `L` to `L` itself, whose root is the short one.

A value of `L` outside the range of positions describes a simply-laced chain, of type `A`; `L = 0`
is the convenient such value, since no position is the successor of `0`. -/
def chainBEntry (L s t : ℕ) : ℤ :=
  if s = t then 2 else if s + 1 = t then (if t = L then -2 else -1)
  else if t + 1 = s then -1 else 0

-- `(rfl)`, not `rfl`: the body of `TauCeti.chainBEntry` is deliberately left unexposed, and the
-- parenthesised form keeps this equation out of the exported definitional-equality check.
/-- The entries of a chain of type `B`, spelled out: this is how a file that has to case on all of
them at once reaches the definition, whose body is not exposed. -/
lemma chainBEntry_def (L s t : ℕ) :
    chainBEntry L s t = if s = t then 2 else if s + 1 = t then (if t = L then -2 else -1)
      else if t + 1 = s then -1 else 0 := (rfl)

@[simp] lemma chainBEntry_self (L s : ℕ) : chainBEntry L s s = 2 := by
  unfold chainBEntry; split_ifs <;> omega

/-- Stepping forwards along the chain crosses a double edge exactly at the short end. -/
@[simp] lemma chainBEntry_succ_right (L s : ℕ) :
    chainBEntry L s (s + 1) = if s + 1 = L then -2 else -1 := by
  unfold chainBEntry; split_ifs <;> omega

/-- Stepping backwards along the chain always crosses a single edge: the short root is the target
of the double edge, not its source. -/
@[simp] lemma chainBEntry_succ_left (L s : ℕ) : chainBEntry L (s + 1) s = -1 := by
  unfold chainBEntry; split_ifs <;> omega

/-- Away from the diagonal and its two neighbours a chain has no entry. -/
@[simp] lemma chainBEntry_eq_zero {L s t : ℕ} (h1 : s ≠ t) (h2 : s + 1 ≠ t)
    (h3 : t + 1 ≠ s) :
    chainBEntry L s t = 0 := by
  unfold chainBEntry; split_ifs <;> omega

/-- A chain of type `B` is Mathlib's Cartan matrix of type `B`: on `n` positions the two entry
rules agree. -/
lemma chainBEntry_eq_cartanMatrix_B {n : ℕ} (i j : Fin n) :
    chainBEntry (n - 1) i j = CartanMatrix.B n i j := by
  simp only [CartanMatrix.B, chainBEntry_def, Matrix.of_apply, Fin.ext_iff]

/-- **A single entry of a chain of type `B`, against a weight, split into its three positions.**
The entry at `(a, s)` contributes only when `s` is `a`, its predecessor, or its successor, and the
successor contribution is doubled at the short end. -/
private theorem chainBEntry_mul_eq_add_add {R : Type*} [NonAssocRing R] (L a s : ℕ) (g : ℕ → R) :
    (chainBEntry L a s : R) * g s
      = (if s = a then 2 * g a else 0) + (if s + 1 = a then -g s else 0)
        + (if s = a + 1 then -((if a + 1 = L then 2 else 1) * g (a + 1)) else 0) := by
  rw [chainBEntry_def]
  split_ifs <;> subst_vars <;> first | omega | simp

/-- **A row of a chain of type `B`, against an arbitrary weighting of its positions.** The row `a`
collects `2 g a`, the weight of the position before it - absent at the head of the chain - and the
weight of the position after it, doubled when that position is the short end and absent when the row
is the last of the `m` positions. -/
theorem sum_range_chainBEntry_mul {R : Type*} [NonAssocRing R] {L m a : ℕ} (ha : a < m)
    (g : ℕ → R) :
    ∑ s ∈ Finset.range m, (chainBEntry L a s : R) * g s
      = 2 * g a - (if a = 0 then 0 else g (a - 1))
        - (if a + 1 = m then 0 else (if a + 1 = L then 2 else 1) * g (a + 1)) := by
  have h : ∑ s ∈ Finset.range m, (if s + 1 = a then -g s else 0)
      = -(if a = 0 then 0 else g (a - 1)) := by
    rcases a with _ | a
    · simp
    · simp [Finset.sum_ite_eq', show a < m by omega]
  simp only [chainBEntry_mul_eq_add_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range, ha, ite_true, h]
  split_ifs <;> first | omega | noncomm_ring

/-- **A row of a matrix that is a row of a chain of type `B`, evaluated at a vector.** This is
`TauCeti.sum_range_chainBEntry_mul` for a matrix indexed by `Fin n`. Only the row `i` has to be that
of a chain. -/
theorem mulVec_apply_of_eq_chainBEntry {R : Type*} [NonAssocRing R] {n L : ℕ}
    {M : Matrix (Fin n) (Fin n) R} {i : Fin n} (hM : ∀ s : Fin n, M i s = chainBEntry L i s)
    (x : Fin n → R) :
    (M *ᵥ x) i = 2 * x i - (if (i : ℕ) = 0 then 0 else x ⟨i - 1, by omega⟩)
      - (if h : (i : ℕ) + 1 < n then (if (i : ℕ) + 1 = L then 2 else 1) * x ⟨i + 1, h⟩ else 0) := by
  -- Every vector is the restriction of a function on `ℕ`.
  obtain ⟨g, rfl⟩ := Fin.val_injective.surjective_comp_right x
  simp only [mulVec, dotProduct, hM, Function.comp_apply,
    Fin.sum_univ_eq_sum_range (fun s ↦ (chainBEntry L i s : R) * g s),
    sum_range_chainBEntry_mul i.isLt, dite_eq_ite]
  grind

/-- The Cartan-matrix entry of a **chain** between the positions `s` and `t` along it: `2` on the
diagonal, `-1` between consecutive positions, and `0` otherwise. A chain is simply laced, so this
single function describes all of its edges. -/
def chainEntry (s t : ℕ) : ℤ :=
  chainBEntry 0 s t

/-- The entries of a chain, spelled out: this is how a file that has to case on all of them at
once reaches the definition, whose body is not exposed. -/
lemma chainEntry_def (s t : ℕ) :
    chainEntry s t =
      if s = t then 2 else if s = t + 1 then -1 else if t = s + 1 then -1 else 0 := by
  rw [chainEntry, chainBEntry_def]
  split_ifs <;> omega

@[simp] lemma chainEntry_self (s : ℕ) : chainEntry s s = 2 := chainBEntry_self 0 s

@[simp] lemma chainEntry_succ_left (s : ℕ) : chainEntry (s + 1) s = -1 :=
  chainBEntry_succ_left 0 s

@[simp] lemma chainEntry_succ_right (s : ℕ) : chainEntry s (s + 1) = -1 := by
  simp [chainEntry]

/-- Away from the diagonal and its two neighbours a chain has no entry. -/
@[simp] lemma chainEntry_eq_zero {s t : ℕ} (h1 : s ≠ t) (h2 : s ≠ t + 1) (h3 : t ≠ s + 1) :
    chainEntry s t = 0 :=
  chainBEntry_eq_zero h1 h3.symm h2.symm

/-- Shifting both positions of a chain by one leaves the entry unchanged: only the difference of
the positions matters. This is not a `simp` lemma: it would rewrite the right-hand sides of the
entry lemmas for `TauCeti.starCartanMatrix`, whose arm positions are shifted by one against the
centre, out of the form those lemmas state. -/
lemma chainEntry_succ_succ (s t : ℕ) : chainEntry (s + 1) (t + 1) = chainEntry s t := by
  rw [chainEntry_def, chainEntry_def]
  split_ifs <;> omega

/-- A chain is symmetric: the entry depends on the unordered pair of positions. -/
lemma chainEntry_comm (s t : ℕ) : chainEntry s t = chainEntry t s := by
  rw [chainEntry_def, chainEntry_def]
  split_ifs <;> omega

/-- A chain is Mathlib's Cartan matrix of type `A`: on `n` positions the two entry rules agree. -/
lemma chainEntry_eq_cartanMatrix_A {n : ℕ} (i j : Fin n) :
    chainEntry i j = CartanMatrix.A n i j := by
  rw [chainEntry_def]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- **The row of a chain, evaluated at a weight.** On a chain of `n` positions `0, …, n - 1`, the
position `s` carrying the weight `g (s + 1)`, the row `m` collects `2 g (m + 1) - g m - g (m + 2)`,
the term `g m` being absent at the head `m = 0` and the term `g (m + 2)` at the far end
`m + 1 = n`. A weight that is linear in the position is therefore annihilated away from the two
ends.

The offset by one in the argument of `g` leaves room for a further vertex at the position `0`, to
which the chain is attached in the diagrams assembled from it. -/
theorem sum_range_chainEntry_mul {R : Type*} [NonAssocRing R] {n m : ℕ} (hm : m < n) (g : ℕ → R) :
    ∑ s ∈ Finset.range n, (chainEntry m s : R) * g (s + 1)
      = 2 * g (m + 1) - (if m = 0 then 0 else g m)
        - (if m + 1 = n then 0 else g (m + 2)) := by
  have := sum_range_chainBEntry_mul (L := 0) hm (fun s ↦ g (s + 1))
  rcases m with _ | m <;> simpa [chainEntry] using this

/-- **A row of a chain evaluated at an affine weight.** Interior rows vanish; the first row leaves
`b - a`, the last row leaves `a * n + b`, and the unique row of a one-vertex chain leaves `2 * b`.
-/
theorem sum_range_chainEntry_mul_affine {R : Type*} [NonAssocRing R] {n m : ℕ} (hm : m < n)
    (a b : R) :
    ∑ s ∈ Finset.range n, (chainEntry m s : R) * (a * (s : R) + b) =
      if m = 0 then (if m + 1 = n then 2 * b else b - a)
      else if m + 1 = n then a * (n : R) + b else 0 := by
  simp only [chainEntry, sum_range_chainBEntry_mul hm]
  rcases m with _ | m <;> split_ifs <;> subst_vars <;>
    first | contradiction | omega | (push_cast; noncomm_ring)

/-! ### The rows of the Cartan matrix of type `D` -/

/-- An entry of `CartanMatrix.D n` is `2` on the diagonal, `-1` at the edges of the diagram and `0`
otherwise, with the edge condition written as a single disjunction. -/
theorem cartanMatrix_D_apply {n : ℕ} (i j : Fin n) :
    CartanMatrix.D n i j = if i = j then 2 else
      if ¬ n ≤ 2 ∧ ((i.val = 2 ∧ j.val < 2) ∨ (j.val = 2 ∧ i.val < 2) ∨
        (i.val + 1 = j.val ∧ 2 ≤ i.val) ∨ (j.val + 1 = i.val ∧ 2 ≤ j.val)) then -1 else 0 := by
  simp only [CartanMatrix.D, of_apply]
  split_ifs <;> omega

/-- The rows of the Cartan matrix of type `D` at the two fork nodes `0` and `1`, which are joined
only to the branch node `2`. -/
theorem cartanMatrix_D_mulVec_of_lt_two {n : ℕ} (x : Fin n → ℤ) {i : Fin n} (hi : (i : ℕ) < 2)
    (hn : 2 < n) : (CartanMatrix.D n *ᵥ x) i = 2 * x i - x ⟨2, hn⟩ := by
  have hne : i ≠ ⟨2, hn⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
  rw [mulVec, dotProduct, Fintype.sum_eq_add i ⟨2, hn⟩ hne fun j hj ↦ ?_]
  · simp only [CartanMatrix.D, of_apply, hne, hn.not_ge, hi, ite_true, ite_false, and_true,
      show ¬((i : ℕ) = 2) by omega, false_and]
    ring
  · have : CartanMatrix.D n i j = 0 := by
      simp only [ne_eq, Fin.ext_iff] at hj
      rw [cartanMatrix_D_apply]
      split_ifs <;> omega
    rw [this, zero_mul]

/-- The row of the Cartan matrix of type `D` at the branch node `2`, which is joined to the fork
nodes `0` and `1` and to the node `3`. -/
theorem cartanMatrix_D_mulVec_two {n : ℕ} (x : Fin n → ℤ) (hn : 3 < n) :
    (CartanMatrix.D n *ᵥ x) ⟨2, by omega⟩ =
      2 * x ⟨2, by omega⟩ - x ⟨0, by omega⟩ - x ⟨1, by omega⟩ - x ⟨3, hn⟩ := by
  have h0 : 0 < n := by omega
  have h2 : 2 < n := by omega
  -- The row is that of a chain, except for the entry at the node `0`.
  have hrow (s : Fin n) : CartanMatrix.D n ⟨2, h2⟩ s =
      chainBEntry 0 2 s - if s = ⟨0, h0⟩ then 1 else 0 := by
    simp only [CartanMatrix.D, chainBEntry_def, of_apply, Fin.ext_iff, true_and]
    split_ifs <;> omega
  have hchain := mulVec_apply_of_eq_chainBEntry (L := 0) (i := ⟨2, h2⟩)
    (M := of fun i s : Fin n ↦ chainBEntry 0 i s) (fun _ ↦ rfl) x
  have hsum : ∑ s, (if s = ⟨0, h0⟩ then 1 else 0) * x s = x ⟨0, h0⟩ := by simp
  simp only [mulVec, dotProduct, of_apply] at hchain
  simp only [mulVec, dotProduct, hrow, sub_mul, Finset.sum_sub_distrib, hchain, hsum]
  grind

/-- The rows of the Cartan matrix of type `D` at the nodes from `3` on, which form a chain. -/
theorem cartanMatrix_D_mulVec_add_three {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (hk : k + 3 < n) :
    (CartanMatrix.D n *ᵥ x) ⟨k + 3, hk⟩ = 2 * x ⟨k + 3, hk⟩ - x ⟨k + 2, by omega⟩
      - (if h : k + 4 < n then x ⟨k + 4, h⟩ else 0) := by
  rw [mulVec_apply_of_eq_chainBEntry (L := 0) fun s ↦ by
    simp only [CartanMatrix.D, chainBEntry_def, of_apply, Fin.ext_iff, Int.cast_id]
    split_ifs <;> omega]
  simp

end TauCeti
