/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.Algebra.Order.BigOperators.WeightedGrowth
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

/-! ### The test on the standard Cartan matrices

In each type the coefficients along the chain of the diagram form a convex sequence. The rows at one
end of the chain, together with the test nodes, show that the sequence increases away from that end
and that its value there is nonnegative. -/

private lemma nonneg_B {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, (i : ℕ) ≠ 0 → (CartanMatrix.B n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  by_cases hi : (i : ℕ) + 1 = n
  · exact htest i hi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨y, rfl⟩ := Fin.val_injective.surjective_comp_right x
  have row (a : ℕ) (ha : a < m + 1) : 2 * y (a + 1) - y a -
      (if a < m then (if a + 1 = m then 2 else 1) * y (a + 2) else 0) ≤ 0 := by
    have h := (mulVec_apply_of_eq_chainBEntry (L := m + 1) (i := ⟨a + 1, by omega⟩)
      (fun s ↦ (chainBEntry_eq_cartanMatrix_B _ s).symm) _).symm.trans_le (hx _ (by simp))
    simpa using h
  have hm : 0 ≤ y (m + 1) := htest ⟨m + 1, by omega⟩ rfl
  -- The last row says that `2 y (m + 1) ≤ y m`, and the chain is read up to the node `m`.
  have hlast := row m (by omega)
  simp only [lt_irrefl, ite_false] at hlast
  have hanti : AntitoneOn y (Set.Iic m) := by
    refine antitoneOn_Iic_of_two_mul_le_add (fun j hj ↦ ?_) fun j hj ↦ ?_
    · have := row j (by omega)
      subst hj
      simp only [lt_add_one, ite_true] at this
      linarith
    · have := row j (by omega)
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this
      linarith
  have := hanti (Set.mem_Iic.mpr (by omega : (i : ℕ) ≤ m)) Set.self_mem_Iic (by omega)
  simp only [Function.comp_apply]
  linarith

private lemma nonneg_C {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, (i : ℕ) + 1 ≠ n → (CartanMatrix.C n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) = 0 → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  obtain ⟨y, rfl⟩ := Fin.val_injective.surjective_comp_right x
  have row (a : ℕ) (ha : a + 1 < n) :
      2 * y a - (if a = 0 then 0 else y (a - 1)) - y (a + 1) ≤ 0 := by
    have h := (mulVec_apply_of_eq_chainBEntry (L := 0) (i := ⟨a, by omega⟩) (fun s ↦ by
      simp only [CartanMatrix.C, chainBEntry_def, of_apply, Fin.ext_iff, Int.cast_id]
      split_ifs <;> omega) _).symm.trans_le (hx _ (by simpa using ha.ne))
    simpa [ha] using h
  have h0 : 0 ≤ y 0 := htest ⟨0, i.pos⟩ rfl
  have hmono : MonotoneOn y (Set.Iic (n - 1)) := by
    refine monotoneOn_Iic_of_two_mul_le_add (fun h ↦ ?_) fun j hj ↦ ?_
    · have := row 0 (by omega)
      simp only [ite_true, zero_add] at this
      linarith
    · have := row (j + 1) (by omega)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel] at this
      linarith
  exact h0.trans <|
    hmono (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le _)

/-- The coefficients along the chain of a diagram of type `D`, read away from the branch node. -/
private lemma nonneg_DR {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, (i : ℕ) + 1 ≠ n → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) < 2 → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  by_cases hi : (i : ℕ) < 2
  · exact htest i hi
  have hn : 2 < n := by omega
  obtain ⟨y, rfl⟩ := Fin.val_injective.surjective_comp_right x
  have h0 := cartanMatrix_D_mulVec_of_lt_two (i := ⟨0, by omega⟩) _ (by simp) hn ▸
    hx _ (by simp; omega)
  have h1 := cartanMatrix_D_mulVec_of_lt_two (i := ⟨1, by omega⟩) _ (by simp) hn ▸
    hx _ (by simp; omega)
  have t0 := htest ⟨0, by omega⟩ (by simp)
  have t1 := htest ⟨1, by omega⟩ (by simp)
  simp only [Function.comp_apply] at h0 h1 t0 t1
  have hmono : MonotoneOn (fun k ↦ y (k + 2)) (Set.Iic (n - 3)) := by
    refine monotoneOn_Iic_of_two_mul_le_add (fun h ↦ ?_) fun k hk ↦ ?_
    · have := cartanMatrix_D_mulVec_two (n := n) _ (by omega) ▸ hx ⟨2, hn⟩ (by simp; omega)
      simp only [Function.comp_apply, zero_add, Nat.reduceAdd] at this ⊢
      linarith
    · have hk' : k + 3 < n := by omega
      have := cartanMatrix_D_mulVec_add_three _ hk' ▸ hx ⟨k + 3, hk'⟩ (by simp; omega)
      rw [dite_eq_left (by omega)] at this
      simp only [Function.comp_apply, add_assoc, Nat.reduceAdd] at this ⊢
      linarith
  have := hmono (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by omega : (i : ℕ) - 2 ≤ _))
    (Nat.zero_le _)
  simp only [zero_add, Nat.sub_add_cancel (not_lt.mp hi)] at this
  simp only [Function.comp_apply]
  linarith

/-- The coefficients along the chain of a diagram of type `D`, read towards the branch node. -/
private lemma nonneg_DH {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, ¬(i : ℕ) < 2 → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (htest : ∀ i : Fin n, (i : ℕ) < 2 ∨ (i : ℕ) + 1 = n → 0 ≤ x i) (i : Fin n) : 0 ≤ x i := by
  by_cases hi : (i : ℕ) < 2
  · exact htest i (.inl hi)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨y, rfl⟩ := Fin.val_injective.surjective_comp_right x
  have row (k : ℕ) (hk : k < m) :
      2 * y (k + 3) - y (k + 2) - (if k + 4 < m + 3 then y (k + 4) else 0) ≤ 0 := by
    have hk' : k + 3 < m + 3 := by omega
    have h := cartanMatrix_D_mulVec_add_three _ hk' ▸ hx ⟨k + 3, hk'⟩ (by simp)
    simpa using h
  have hm : 0 ≤ y (m + 2) := htest ⟨m + 2, by omega⟩ (.inr rfl)
  have hanti : AntitoneOn (fun k ↦ y (k + 2)) (Set.Iic m) := by
    refine antitoneOn_Iic_of_two_mul_le_add (fun j hj ↦ ?_) fun j hj ↦ ?_
    · have := row j (by omega)
      subst hj
      simp only [lt_irrefl, ite_false, add_assoc, Nat.reduceAdd] at this hm ⊢
      linarith
    · have := row j (by omega)
      rw [ite_eq_left (by omega)] at this
      simp only [add_assoc, Nat.reduceAdd]
      linarith
  have := hanti (Set.mem_Iic.mpr (by omega : (i : ℕ) - 2 ≤ m)) Set.self_mem_Iic (by omega)
  simp only [Nat.sub_add_cancel (not_lt.mp hi)] at this
  exact hm.trans this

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
