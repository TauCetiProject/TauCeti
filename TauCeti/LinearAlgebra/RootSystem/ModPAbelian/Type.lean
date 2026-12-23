/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.Matrix.Cartan.Chain

/-!
# Mod-`p` abelian types and their test weights

A Hodge cocharacter of a classical group is minuscule, and only some of the minuscule coweights
occur: in type `D` either the coweight `ϖ₁^∨` of the quadric (`D^ℝ`), or the two coweights
`ϖₙ₋₁^∨` and `ϖₙ^∨` of the spinor varieties (`D^ℍ`). Restriction of scalars along a ramified
extension adds such coweights up, so the special fibre of a local model of abelian type is an
affine Schubert variety for a *sum* of them. Kisin, Pappas and Zhou call these sums the dominant
coweights *of mod `p` abelian type*.

This file introduces the five families `A`, `B`, `C`, `D^ℝ`, `D^ℍ`. Each comes with the set of nodes
whose fundamental coweights may be added up, and with a set of **test nodes**. The fundamental
weights at the test nodes suffice to decide the coroot order below a coweight of the family. In
coordinates this is the statement `TauCeti.ModPAbelianType.nonneg_of_forall_mem_testNodes` about
the standard Cartan matrices: if `x` lists the coefficients of `μ - ν` in the simple coroots, where
`μ` belongs to the family and `ν` is dominant, then `⟨αᵢ, μ - ν⟩ ≤ 0` at every node `i` that is not
a node of the family, and `x` is nonnegative as soon as it is nonnegative at the test nodes.

| type | nodes of the family | test nodes |
| --- | --- | --- |
| `Aₙ` | all | all |
| `Bₙ` | `1` | `n` |
| `Cₙ` | `n` | `1` |
| `Dₙ^ℝ` | `1` | `n - 1`, `n` |
| `Dₙ^ℍ` | `n - 1`, `n` | `1`, `n - 1`, `n` |

The table uses Bourbaki's labels. In Lean the nodes are those of
`TauCeti.DynkinType.cartanMatrix`: Bourbaki's node `i` has index `i - 1` in types `A`, `B` and `C`,
and index `n - i` in type `D`.

## Main definitions

* `TauCeti.ModPAbelianType`: the families `A n`, `B n`, `C n`, `DR n` and `DH n`.
* `TauCeti.ModPAbelianType.cocharacterNodes`: the nodes whose fundamental coweights generate the
  family.
* `TauCeti.ModPAbelianType.testNodes`: the nodes whose fundamental weights test dominance.

## Main results

* `TauCeti.ModPAbelianType.nonneg_of_forall_mem_testNodes`: the test nodes detect nonnegativity.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Definition 4.1.2 and §4.2.15.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, plates I--IV.
-/

public section

namespace TauCeti

open Matrix

/-- The families of coweights **of mod `p` abelian type** in the classical root systems: one family
in each of the types `A`, `B` and `C`, and two in type `D`, according to whether the coweights come
from quadrics (`D^ℝ`) or from quaternionic groups (`D^ℍ`).

As for `TauCeti.DynkinType`, the constructors accept every rank. For small `n` the diagram of `Dₙ`
is one of type `A`, possibly disconnected, and the nodes attached to the family below are nodes of
that diagram. -/
inductive ModPAbelianType where
  /-- Type `Aₙ`, where every dominant coweight of the adjoint group is allowed. -/
  | A (n : ℕ)
  /-- Type `Bₙ`, where the multiples of the minuscule coweight `ϖ₁^∨` are allowed. -/
  | B (n : ℕ)
  /-- Type `Cₙ`, where the multiples of the minuscule coweight `ϖₙ^∨` are allowed. -/
  | C (n : ℕ)
  /-- Type `Dₙ^ℝ`, where the multiples of `ϖ₁^∨` are allowed. -/
  | DR (n : ℕ)
  /-- Type `Dₙ^ℍ`, where the natural combinations of `ϖₙ₋₁^∨` and `ϖₙ^∨` are allowed. -/
  | DH (n : ℕ)
  deriving DecidableEq

namespace ModPAbelianType

/-- The Dynkin type underlying a mod-`p` abelian type; it forgets the distinction between `D^ℝ` and
`D^ℍ`. It is exposed because it occurs in the type `Fin t.dynkinType.rank` of the nodes. -/
@[expose] def dynkinType : ModPAbelianType → DynkinType
  | .A n => .A n
  | .B n => .B n
  | .C n => .C n
  | .DR n | .DH n => .D n

@[simp] lemma dynkinType_A (n : ℕ) : (A n).dynkinType = .A n := rfl
@[simp] lemma dynkinType_B (n : ℕ) : (B n).dynkinType = .B n := rfl
@[simp] lemma dynkinType_C (n : ℕ) : (C n).dynkinType = .C n := rfl
@[simp] lemma dynkinType_DR (n : ℕ) : (DR n).dynkinType = .D n := rfl
@[simp] lemma dynkinType_DH (n : ℕ) : (DH n).dynkinType = .D n := rfl

/-- The nodes whose fundamental coweights may be added up in a mod-`p` abelian type: all nodes in
type `A`, and in Bourbaki's labels `1` in type `Bₙ`, `n` in type `Cₙ`, `1` in type `Dₙ^ℝ`, and
`n - 1`, `n` in type `Dₙ^ℍ`. The indices are those of `TauCeti.DynkinType.cartanMatrix`, which
reverses Bourbaki's labels in type `D`. -/
def cocharacterNodes : (t : ModPAbelianType) → Finset (Fin t.dynkinType.rank)
  | .A _ => Finset.univ
  | .B n => {i : Fin n | (i : ℕ) = 0}
  | .C n => {i : Fin n | (i : ℕ) + 1 = n}
  | .DR n => {i : Fin n | (i : ℕ) + 1 = n}
  | .DH n => {i : Fin n | (i : ℕ) < 2}

/-- The nodes whose fundamental weights test dominance below the coweights of a mod-`p` abelian
type: all nodes in type `A`, and in Bourbaki's labels `n` in type `Bₙ`, `1` in type `Cₙ`, `n - 1`
and `n` in type `Dₙ^ℝ`, and `1`, `n - 1`, `n` in type `Dₙ^ℍ`. The indices are those of
`TauCeti.DynkinType.cartanMatrix`, which reverses Bourbaki's labels in type `D`. -/
def testNodes : (t : ModPAbelianType) → Finset (Fin t.dynkinType.rank)
  | .A _ => Finset.univ
  | .B n => {i : Fin n | (i : ℕ) + 1 = n}
  | .C n => {i : Fin n | (i : ℕ) = 0}
  | .DR n => {i : Fin n | (i : ℕ) < 2}
  | .DH n => {i : Fin n | (i : ℕ) < 2 ∨ (i : ℕ) + 1 = n}

section Mem

variable {n : ℕ}

@[simp] lemma mem_cocharacterNodes_A {i : Fin (A n).dynkinType.rank} :
    i ∈ (A n).cocharacterNodes := Finset.mem_univ i

@[simp] lemma mem_cocharacterNodes_B {i : Fin (B n).dynkinType.rank} :
    i ∈ (B n).cocharacterNodes ↔ (i : ℕ) = 0 :=
  Finset.mem_filter_univ i

@[simp] lemma mem_cocharacterNodes_C {i : Fin (C n).dynkinType.rank} :
    i ∈ (C n).cocharacterNodes ↔ (i : ℕ) + 1 = n :=
  Finset.mem_filter_univ i

@[simp] lemma mem_cocharacterNodes_DR {i : Fin (DR n).dynkinType.rank} :
    i ∈ (DR n).cocharacterNodes ↔ (i : ℕ) + 1 = n :=
  Finset.mem_filter_univ i

@[simp] lemma mem_cocharacterNodes_DH {i : Fin (DH n).dynkinType.rank} :
    i ∈ (DH n).cocharacterNodes ↔ (i : ℕ) < 2 :=
  Finset.mem_filter_univ i

@[simp] lemma mem_testNodes_A {i : Fin (A n).dynkinType.rank} :
    i ∈ (A n).testNodes := Finset.mem_univ i

@[simp] lemma mem_testNodes_B {i : Fin (B n).dynkinType.rank} :
    i ∈ (B n).testNodes ↔ (i : ℕ) + 1 = n :=
  Finset.mem_filter_univ i

@[simp] lemma mem_testNodes_C {i : Fin (C n).dynkinType.rank} :
    i ∈ (C n).testNodes ↔ (i : ℕ) = 0 :=
  Finset.mem_filter_univ i

@[simp] lemma mem_testNodes_DR {i : Fin (DR n).dynkinType.rank} :
    i ∈ (DR n).testNodes ↔ (i : ℕ) < 2 :=
  Finset.mem_filter_univ i

@[simp] lemma mem_testNodes_DH {i : Fin (DH n).dynkinType.rank} :
    i ∈ (DH n).testNodes ↔ (i : ℕ) < 2 ∨ (i : ℕ) + 1 = n :=
  Finset.mem_filter_univ i

end Mem

/-! ### The test on the standard Cartan matrices -/

/-- A sequence on `0, …, N` that is convex and does not decrease in its first step is nonnegative
as soon as its first term is. -/
private lemma nonneg_of_two_mul_le_add {N : ℕ} {y : ℕ → ℤ} (h0 : 0 ≤ y 0)
    (h1 : 1 ≤ N → y 0 ≤ y 1) (h : ∀ k, k + 2 ≤ N → 2 * y (k + 1) ≤ y k + y (k + 2)) :
    ∀ k ≤ N, 0 ≤ y k := by
  have key : ∀ k, k + 1 ≤ N → 0 ≤ y k ∧ y k ≤ y (k + 1) := fun k ↦ by
    induction k with
    | zero => exact fun hk ↦ ⟨h0, h1 hk⟩
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h3 := h k hk
      exact ⟨h2.1.trans h2.2, by linarith⟩
  rintro (_ | k) hk
  · exact h0
  · exact (key k hk).1.trans (key k hk).2

/-- The extension by zero to `ℕ` of a vector indexed by `Fin n`. -/
private def extendZero {n : ℕ} (x : Fin n → ℤ) (k : ℕ) : ℤ := if h : k < n then x ⟨k, h⟩ else 0

private lemma extendZero_val {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : extendZero x i = x i := by
  simp [extendZero]

/-- A row of a matrix with the entries of a chain, evaluated at a vector. -/
private lemma mulVec_eq_of_chainBEntry {n L : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (i : Fin n)
    (hM : ∀ s : Fin n, M i s = chainBEntry L i s) (x : Fin n → ℤ) :
    (M *ᵥ x) i = 2 * extendZero x i - (if (i : ℕ) = 0 then 0 else extendZero x (i - 1))
      - (if (i : ℕ) + 1 = n then 0 else
          (if (i : ℕ) + 1 = L then 2 else 1) * extendZero x (i + 1)) := by
  have h := sum_range_chainBEntry_mul (L := L) i.isLt (extendZero x)
  simp only [Int.cast_id] at h
  rw [← Fin.sum_univ_eq_sum_range (fun s ↦ chainBEntry L i s * extendZero x s)] at h
  simpa only [mulVec, dotProduct, hM, extendZero_val] using h

private lemma nonneg_B {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, (i : ℕ) ≠ 0 → (CartanMatrix.B n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  by_cases hi : (i : ℕ) + 1 = n
  · exact htest i hi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have row (a : ℕ) (ha : a < m + 1) : 2 * extendZero x (a + 1) - extendZero x a -
      (if a = m then 0 else (if a + 1 = m then 2 else 1) * extendZero x (a + 2)) ≤ 0 := by
    have h := (mulVec_eq_of_chainBEntry (L := m + 1) ⟨a + 1, by omega⟩
      (fun s ↦ (chainBEntry_eq_cartanMatrix_B _ s).symm) x).symm.trans_le (hx _ (by simp))
    simpa using h
  have hm : 0 ≤ extendZero x (m + 1) := by
    simpa only [← extendZero_val] using htest ⟨m + 1, by omega⟩ rfl
  -- Read the coefficients from the last node but one back to the first node.
  have h0 := row m (by omega)
  simp only [ite_true] at h0
  have := nonneg_of_two_mul_le_add (N := m) (y := fun k ↦ extendZero x (m - k)) ?_ ?_ ?_
    (m - i) (by omega)
  · rwa [Nat.sub_sub_self (by omega), extendZero_val] at this
  · rw [Nat.sub_zero]; linarith
  · intro h
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    have := row l (by omega)
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.left_eq_add, one_ne_zero, ite_false,
      ite_true] at this ⊢
    linarith
  · intro k hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + (k + 2) := ⟨m - (k + 2), by omega⟩
    have := row l (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
    simp only [show l + (k + 2) - (k + 1) = l + 1 by omega,
      show l + (k + 2) - k = l + 2 by omega, Nat.add_sub_cancel]
    linarith

private lemma nonneg_C {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, (i : ℕ) + 1 ≠ n → (CartanMatrix.C n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) = 0 → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  have row (a : ℕ) (ha : a + 1 < n) : 2 * extendZero x a -
      (if a = 0 then 0 else extendZero x (a - 1)) - extendZero x (a + 1) ≤ 0 := by
    have h := (mulVec_eq_of_chainBEntry (L := 0) ⟨a, by omega⟩ (fun s ↦ by
      simp only [CartanMatrix.C, chainBEntry_def, of_apply, Fin.ext_iff]
      split_ifs <;> omega) x).symm.trans_le (hx _ (by simpa using ha.ne))
    simpa [ha.ne] using h
  have h0 : 0 ≤ extendZero x 0 := by
    simpa only [← extendZero_val] using htest ⟨0, i.pos⟩ rfl
  rw [← extendZero_val x i]
  refine nonneg_of_two_mul_le_add (N := n - 1) h0 (fun h ↦ ?_) (fun k hk ↦ ?_) i (by omega)
  · have := row 0 (by omega)
    simp only [ite_true, zero_add] at this
    linarith
  · have := row (k + 1) (by omega)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel] at this
    linarith

/-- The rows of the Cartan matrix of type `D` along the chain, from the index `3` on. -/
private lemma mulVec_D_of_three_le {n : ℕ} (x : Fin n → ℤ) (k : ℕ) (hk : k + 3 < n) :
    (CartanMatrix.D n *ᵥ x) ⟨k + 3, hk⟩ = 2 * extendZero x (k + 3) - extendZero x (k + 2)
      - (if k + 4 = n then 0 else extendZero x (k + 4)) := by
  rw [mulVec_eq_of_chainBEntry (L := 0) ⟨k + 3, hk⟩ fun s ↦ by
    simp only [CartanMatrix.D, chainBEntry_def, of_apply, Fin.ext_iff]
    split_ifs <;> omega]
  simp

/-- The rows of the Cartan matrix of type `D` at the two fork nodes. -/
private lemma mulVec_D_of_lt_two {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (hi : (i : ℕ) < 2)
    (hn : 2 < n) : (CartanMatrix.D n *ᵥ x) i = 2 * x i - extendZero x 2 := by
  have hne : i ≠ ⟨2, hn⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
  rw [mulVec, dotProduct, Fintype.sum_eq_add i ⟨2, hn⟩ hne fun j hj ↦ ?_]
  · rw [← extendZero_val x ⟨2, hn⟩]
    simp only [CartanMatrix.D, of_apply, hne, hn.not_ge, hi, ite_true, ite_false, and_true,
      show ¬((i : ℕ) = 2) by omega, false_and]
    ring
  · have : CartanMatrix.D n i j = 0 := by
      simp only [ne_eq, Fin.ext_iff] at hj
      simp only [CartanMatrix.D, of_apply, Fin.ext_iff]
      split_ifs <;> omega
    rw [this, zero_mul]

/-- The row of the Cartan matrix of type `D` at the branch node. -/
private lemma mulVec_D_two {n : ℕ} (x : Fin n → ℤ) (hn : 3 < n) :
    (CartanMatrix.D n *ᵥ x) ⟨2, by omega⟩ =
      2 * extendZero x 2 - extendZero x 0 - extendZero x 1 - extendZero x 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, ← extendZero_val x, CartanMatrix.D, of_apply,
    Fin.ext_iff, Fin.val_succ, Fin.val_zero]
  simp
  ring

/-- The coefficients along the chain of a diagram of type `D`, read away from the branch node. -/
private lemma nonneg_DR {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, (i : ℕ) + 1 ≠ n → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) < 2 → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  by_cases hi : (i : ℕ) < 2
  · exact htest i hi
  have hn : 2 < n := by omega
  have h0 := mulVec_D_of_lt_two x ⟨0, by omega⟩ (by simp) hn ▸ hx _ (by simp; omega)
  have h1 := mulVec_D_of_lt_two x ⟨1, by omega⟩ (by simp) hn ▸ hx _ (by simp; omega)
  have t0 := htest ⟨0, by omega⟩ (by simp)
  have t1 := htest ⟨1, by omega⟩ (by simp)
  simp only [← extendZero_val x] at h0 h1 t0 t1
  have := nonneg_of_two_mul_le_add (N := n - 3) (y := fun k ↦ extendZero x (k + 2))
    (by linarith) (fun h ↦ ?_) (fun k hk ↦ ?_) (i - 2) (by omega)
  · rwa [Nat.sub_add_cancel (by omega), extendZero_val] at this
  · have := mulVec_D_two x (by omega) ▸ hx ⟨2, hn⟩ (by simp; omega)
    simp only [zero_add, Nat.reduceAdd]
    linarith
  · have := mulVec_D_of_three_le x k (by omega) ▸ hx _ (by simp; omega)
    rw [ite_eq_right (by omega)] at this
    simp only [add_assoc, Nat.reduceAdd]
    linarith

/-- The coefficients along the chain of a diagram of type `D`, read towards the branch node. -/
private lemma nonneg_DH {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, ¬(i : ℕ) < 2 → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) < 2 ∨ (i : ℕ) + 1 = n → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  by_cases hi : (i : ℕ) < 2
  · exact htest i (.inl hi)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have row (k : ℕ) (hk : k < m) := mulVec_D_of_three_le x k (by omega) ▸ hx _ (by simp)
  have hm : 0 ≤ extendZero x (m + 2) := by
    simpa only [← extendZero_val] using htest ⟨m + 2, by omega⟩ (.inr rfl)
  have := nonneg_of_two_mul_le_add (N := m) (y := fun k ↦ extendZero x (m - k + 2))
    hm (fun h ↦ ?_) (fun k hk ↦ ?_) (m + 2 - i) (by omega)
  · rwa [show m - (m + 2 - i) + 2 = i by omega, extendZero_val] at this
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    have := row l (by omega)
    simp only [ite_true, sub_zero, Nat.add_sub_cancel, Nat.sub_zero, add_assoc, Nat.reduceAdd]
      at this hm ⊢
    linarith
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + (k + 2) := ⟨m - (k + 2), by omega⟩
    have := row l (by omega)
    rw [ite_eq_right (by omega)] at this
    simp only [show l + (k + 2) - (k + 1) + 2 = l + 3 by omega,
      show l + (k + 2) - k + 2 = l + 4 by omega, Nat.add_sub_cancel]
    linarith

/-- **The test nodes detect nonnegativity.** Let `t` be a mod-`p` abelian type with standard Cartan
matrix `A`, and let `x` be an integral vector such that `(A x)ᵢ ≤ 0` at every node `i` outside
`t.cocharacterNodes`. If `x` is nonnegative at the test nodes, then it is nonnegative.

If `x` lists the coefficients of `μ - ν` in the simple coroots, then `(A x)ᵢ = ⟨αᵢ, μ - ν⟩`. The
hypothesis holds when `ν` is dominant and `μ` is a combination of the fundamental coweights at
`t.cocharacterNodes`, and `xᵢ` is the pairing of `μ - ν` with the `i`-th fundamental weight. -/
theorem nonneg_of_forall_mem_testNodes (t : ModPAbelianType) {x : Fin t.dynkinType.rank → ℤ}
    (hx : ∀ i ∉ t.cocharacterNodes, (t.dynkinType.cartanMatrix *ᵥ x) i ≤ 0)
    (htest : ∀ i ∈ t.testNodes, 0 ≤ x i) (i : Fin t.dynkinType.rank) : 0 ≤ x i := by
  cases t with
  | A n => exact htest i mem_testNodes_A
  | B n =>
    exact nonneg_B (fun j hj ↦ by simpa using hx j (mem_cocharacterNodes_B.not.mpr hj))
      (fun j hj ↦ htest j (mem_testNodes_B.mpr hj)) i
  | C n =>
    exact nonneg_C (fun j hj ↦ by simpa using hx j (mem_cocharacterNodes_C.not.mpr hj))
      (fun j hj ↦ htest j (mem_testNodes_C.mpr hj)) i
  | DR n =>
    exact nonneg_DR (fun j hj ↦ by simpa using hx j (mem_cocharacterNodes_DR.not.mpr hj))
      (fun j hj ↦ htest j (mem_testNodes_DR.mpr hj)) i
  | DH n =>
    exact nonneg_DH (fun j hj ↦ by simpa using hx j (mem_cocharacterNodes_DH.not.mpr hj))
      (fun j hj ↦ htest j (mem_testNodes_DH.mpr hj)) i

end ModPAbelianType

end TauCeti
