/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-!
# Bonds of the Dynkin diagram of a Dynkin type

Two distinct nodes `i` and `j` of the Dynkin diagram of a Dynkin type `t` are joined by a simple
bond when the entries `t.cartanMatrix i j` and `t.cartanMatrix j i` of the Cartan matrix are both
`-1`, by a double bond when they are `-1` and `-2`, and by a triple bond when they are `-1` and
`-3`. This file records how the nodes of a diagram of rank at least two are joined: apart from the
two-node diagrams `B₂` and `G₂`, which consist of a double and a triple bond, every node is the
end of a simple bond or is joined by a double bond to the end of one. This is the case analysis
behind arguments that propagate a property of simple root subgroups along the diagram.

## Main results

* `TauCeti.DynkinType.exists_cartanMatrix_eq_neg_one`: in a valid type of rank at least two other
  than `B₂` and `G₂`, every node is joined by a simple bond to another node, or by a double bond
  to a node that is.
* `TauCeti.DynkinType.exists_cartanMatrix_B_two`: the two nodes of `B₂` are joined by a double
  bond.
* `TauCeti.DynkinType.exists_cartanMatrix_G2`: the two nodes of `G₂` are joined by a triple bond.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VI, §4, no. 2, Théorème 3, and Planches
  I--IX.
-/

public section

namespace TauCeti.DynkinType

/-- Every node of `Aₙ`, `n ≥ 2`, is joined to another node by a simple bond. -/
private theorem exists_cartanMatrix_A_eq_neg_one (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∃ j, CartanMatrix.A n i j = -1 ∧ CartanMatrix.A n j i = -1 := by
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · refine ⟨⟨i.val + 1, h⟩, ?_⟩
    simp [CartanMatrix.A, Fin.ext_iff]
  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- Every node of `Dₙ`, `n ≥ 4`, is joined to another node by a simple bond. -/
private theorem exists_cartanMatrix_D_eq_neg_one (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    ∃ j, CartanMatrix.D n i j = -1 ∧ CartanMatrix.D n j i = -1 := by
  have hi := i.isLt
  by_cases h : i.val < 2
  · refine ⟨⟨(2 : ℕ), by omega⟩, ?_⟩
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  · by_cases h' : i.val = 2
    · refine ⟨⟨(0 : ℕ), by omega⟩, ?_⟩
      simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- Every node of `Bₙ`, `n ≥ 3`, is joined to another node by a simple bond, except the last one,
a short root joined by a double bond to a node that is. -/
private theorem exists_cartanMatrix_B_eq_neg_one (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (∃ j, CartanMatrix.B n i j = -1 ∧ CartanMatrix.B n j i = -1) ∨
      ∃ j k, (CartanMatrix.B n i j = -1 ∧ CartanMatrix.B n j i = -2) ∧
        CartanMatrix.B n j k = -1 ∧ CartanMatrix.B n k j = -1 := by
  have hi := i.isLt
  by_cases h : i.val + 2 < n
  · refine Or.inl ⟨⟨i.val + 1, by omega⟩, ?_⟩
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · by_cases h' : i.val + 2 = n
    · refine Or.inl ⟨⟨i.val - 1, by omega⟩, ?_⟩
      simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    · refine Or.inr ⟨⟨i.val - 1, by omega⟩, ⟨i.val - 2, by omega⟩, ?_⟩
      simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- Every node of `Cₙ`, `n ≥ 3`, is joined to another node by a simple bond, except the last one,
a long root joined by a double bond to a node that is. -/
private theorem exists_cartanMatrix_C_eq_neg_one (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (∃ j, CartanMatrix.C n i j = -1 ∧ CartanMatrix.C n j i = -1) ∨
      ∃ j k, (CartanMatrix.C n i j = -2 ∧ CartanMatrix.C n j i = -1) ∧
        CartanMatrix.C n j k = -1 ∧ CartanMatrix.C n k j = -1 := by
  have hi := i.isLt
  by_cases h : i.val + 2 < n
  · refine Or.inl ⟨⟨i.val + 1, by omega⟩, ?_⟩
    simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · by_cases h' : i.val + 2 = n
    · refine Or.inl ⟨⟨i.val - 1, by omega⟩, ?_⟩
      simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    · refine Or.inr ⟨⟨i.val - 1, by omega⟩, ⟨i.val - 2, by omega⟩, ?_⟩
      simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- Every node of `E₆`, `E₇`, `E₈` and `F₄` is joined to another node by a simple bond. -/
private theorem exists_cartanMatrix_exceptional_eq_neg_one :
    (∀ i : Fin 6, ∃ j, CartanMatrix.E 6 i j = -1 ∧ CartanMatrix.E 6 j i = -1) ∧
      (∀ i : Fin 7, ∃ j, CartanMatrix.E 7 i j = -1 ∧ CartanMatrix.E 7 j i = -1) ∧
      (∀ i : Fin 8, ∃ j, CartanMatrix.E 8 i j = -1 ∧ CartanMatrix.E 8 j i = -1) ∧
      ∀ i : Fin 4, ∃ j, CartanMatrix.F₄ i j = -1 ∧ CartanMatrix.F₄ j i = -1 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> decide

/-- In a valid Dynkin type of rank at least two other than `B₂` and `G₂`, every node is joined by
a simple bond to another node, or by a double bond to a node that is. -/
theorem exists_cartanMatrix_eq_neg_one {t : DynkinType} (ht : t.Valid) (hr : 2 ≤ t.rank)
    (hB : t ≠ B 2) (hG : t ≠ G2) (i : Fin t.rank) :
    (∃ j, t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -1) ∨
      ∃ j k, (t.cartanMatrix i j = -2 ∧ t.cartanMatrix j i = -1 ∨
          t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -2) ∧
        t.cartanMatrix j k = -1 ∧ t.cartanMatrix k j = -1 := by
  cases t with
  | A n =>
    rw [cartanMatrix_A]
    exact Or.inl (exists_cartanMatrix_A_eq_neg_one n hr i)
  | B n =>
    have hn : 3 ≤ n := by
      have h2 : 2 ≤ n := valid_B.mp ht
      have hne : n ≠ 2 := fun h => hB (h ▸ rfl)
      omega
    rw [cartanMatrix_B]
    exact (exists_cartanMatrix_B_eq_neg_one n hn i).imp_right
      fun ⟨j, k, h, h'⟩ => ⟨j, k, Or.inr h, h'⟩
  | C n =>
    rw [cartanMatrix_C]
    exact (exists_cartanMatrix_C_eq_neg_one n (valid_C.mp ht) i).imp_right
      fun ⟨j, k, h, h'⟩ => ⟨j, k, Or.inl h, h'⟩
  | D n =>
    rw [cartanMatrix_D]
    exact Or.inl (exists_cartanMatrix_D_eq_neg_one n (valid_D.mp ht) i)
  | E6 =>
    rw [cartanMatrix_E6]
    exact Or.inl (exists_cartanMatrix_exceptional_eq_neg_one.1 i)
  | E7 =>
    rw [cartanMatrix_E7]
    exact Or.inl (exists_cartanMatrix_exceptional_eq_neg_one.2.1 i)
  | E8 =>
    rw [cartanMatrix_E8]
    exact Or.inl (exists_cartanMatrix_exceptional_eq_neg_one.2.2.1 i)
  | F4 =>
    rw [cartanMatrix_F4]
    exact Or.inl (exists_cartanMatrix_exceptional_eq_neg_one.2.2.2 i)
  | G2 => exact absurd rfl hG

/-- The two nodes of `B₂` are joined by a double bond. -/
theorem exists_cartanMatrix_B_two (i : Fin (B 2).rank) :
    ∃ j, (B 2).cartanMatrix i j = -2 ∧ (B 2).cartanMatrix j i = -1 ∨
      (B 2).cartanMatrix i j = -1 ∧ (B 2).cartanMatrix j i = -2 := by
  rw [cartanMatrix_B]
  exact (fun i : Fin 2 => (by fin_cases i <;> decide : ∃ j,
    CartanMatrix.B 2 i j = -2 ∧ CartanMatrix.B 2 j i = -1 ∨
      CartanMatrix.B 2 i j = -1 ∧ CartanMatrix.B 2 j i = -2)) i

/-- The two nodes of `G₂` are joined by a triple bond. -/
theorem exists_cartanMatrix_G2 (i : Fin G2.rank) :
    ∃ j, G2.cartanMatrix i j = -1 ∧ G2.cartanMatrix j i = -3 ∨
      G2.cartanMatrix i j = -3 ∧ G2.cartanMatrix j i = -1 := by
  rw [cartanMatrix_G2]
  exact (fun i : Fin 2 => (by fin_cases i <;> decide : ∃ j,
    CartanMatrix.G₂.transpose i j = -1 ∧ CartanMatrix.G₂.transpose j i = -3 ∨
      CartanMatrix.G₂.transpose i j = -3 ∧ CartanMatrix.G₂.transpose j i = -1)) i

end TauCeti.DynkinType
