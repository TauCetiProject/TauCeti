/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Filtrations with shifted matrix entries

Assign a filtration level to each row and column of a matrix. In a product the levels
at the middle indices cancel if the column levels of the first factor agree with the row
levels of the second. For a cofactor, omit the levels of the deleted row and column.
Applied to Gauss filtrations, these rules track the weights in products of polynomial
matrices and in their cofactor matrices without enumerating the monomials of the product.

## Main results

* `Matrix.entryFiltration`: the matrices whose `(i, j)` entry lies in level `t + u i - v j`.
* `Matrix.antitone_entryFiltration`: it is antitone in `t` when the scalar filtration is.
* `Matrix.transpose_mem_entryFiltration_iff`: transposing swaps and negates the levels.
* `Matrix.mul_mem_entryFiltration`, `Matrix.list_prod_ofFn_mem_entryFiltration`: levels add
  in products whose middle shifts agree.
* `Matrix.det_mem_of_mem_entryFiltration`, `Matrix.adjugate_mem_entryFiltration`:
  the levels of the determinant and of the adjugate.

## Provenance

Adapted from `New.reverse_prod_map_range_mem` (ordered products), `New.adjugate_transpose_mem`
(cofactors) and the weight telescoping in `New.FrobeniusCycle.abs_defect_sub_copyWeight_le` of
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean)
(Apache 2.0). The Lean code is adapted from Tau Ceti pull request #50842 by sqrt-of-2 (its
matrix half).
-/

public section

open SetLike

namespace Matrix

variable {D m n p : Type*}

section AddGroup

variable [AddGroup D]

/-- The entry filtration with row levels `u` and column levels `v`: the entry at `(i, j)`
must lie in level `t + u i - v j` of the scalar filtration. -/
def entryFiltration {R : Type*} [AddGroup R] (F : D → AddSubgroup R)
    (u : m → D) (v : n → D) (t : D) : AddSubgroup (Matrix m n R) :=
  (AddSubgroup.pi Set.univ fun i ↦ AddSubgroup.pi Set.univ fun j ↦ F (t + u i - v j)).comap
    ofAddEquiv.symm.toAddMonoidHom

/-- Entrywise membership in the shifted matrix filtration. -/
@[simp] theorem mem_entryFiltration_iff {R : Type*} [AddGroup R] {F : D → AddSubgroup R}
    {u : m → D} {v : n → D} {t : D} {A : Matrix m n R} :
    A ∈ entryFiltration F u v t ↔ ∀ i j, A i j ∈ F (t + u i - v j) := by
  simp [entryFiltration, AddSubgroup.mem_pi]

/-- Raising the base level shrinks the entry filtration when the scalar filtration is
antitone. -/
theorem antitone_entryFiltration [Preorder D] [AddRightMono D] {R : Type*} [AddGroup R]
    {F : D → AddSubgroup R} (hF : Antitone F) (u : m → D) (v : n → D) :
    Antitone (entryFiltration F u v) := fun s t hst A hA ↦ by
  rw [mem_entryFiltration_iff] at hA ⊢
  exact fun i j ↦ hF (show s + u i - v j ≤ t + u i - v j by gcongr) (hA i j)

/-- The identity matrix is at level zero when the row and column shifts agree. -/
theorem one_mem_entryFiltration {R : Type*} [AddGroup R] [One R] {F : D → AddSubgroup R}
    [GradedOne F] [DecidableEq n] (u : n → D) :
    (1 : Matrix n n R) ∈ entryFiltration F u u 0 := by
  rw [mem_entryFiltration_iff]
  intro i j
  by_cases h : i = j
  · subst j
    simpa using one_mem_graded F
  · simp [one_apply_ne h]

end AddGroup

variable [AddCommGroup D]

/-- Transposing swaps the row and column levels and negates them. -/
theorem transpose_mem_entryFiltration_iff {R : Type*} [AddGroup R]
    {F : D → AddSubgroup R} {u : m → D} {v : n → D} {t : D} {A : Matrix m n R} :
    Aᵀ ∈ entryFiltration F (-v) (-u) t ↔ A ∈ entryFiltration F u v t := by
  rw [mem_entryFiltration_iff, mem_entryFiltration_iff]
  refine (forall_comm (α := n) (β := m)).trans (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
  rw [transpose_apply, Pi.neg_apply, Pi.neg_apply, show t + -v j - -u i = t + u i - v j by abel]

/-- When the middle shifts agree, the levels of two matrices add under multiplication. -/
theorem mul_mem_entryFiltration {R : Type*} [AddCommGroup R] [Mul R] {F : D → AddSubgroup R}
    [GradedMul F] [Fintype n] {u : m → D} {v : n → D} {w : p → D} {s t : D}
    {A : Matrix m n R} {B : Matrix n p R}
    (hA : A ∈ entryFiltration F u v s) (hB : B ∈ entryFiltration F v w t) :
    A * B ∈ entryFiltration F u w (s + t) := by
  rw [mem_entryFiltration_iff] at hA hB ⊢
  intro i j
  rw [Matrix.mul_apply]
  refine sum_mem fun k _ ↦ ?_
  convert mul_mem_graded (hA i k) (hB k j) using 2
  abel

/-- In a product in list order, all the intermediate shifts cancel, leaving the shifts of
the two endpoints and the sum of the factor levels. The empty chain gives the identity. -/
theorem list_prod_ofFn_mem_entryFiltration {R : Type*} [AddCommGroup R] [Mul R] [One R]
    {F : D → AddSubgroup R} [GradedOne F] [GradedMul F] [Fintype n] [DecidableEq n] {k : ℕ}
    (u : Fin (k + 1) → n → D) (t : Fin k → D) (A : Fin k → Matrix n n R)
    (hA : ∀ j, A j ∈ entryFiltration F (u j.castSucc) (u j.succ) (t j)) :
    (List.ofFn A).prod ∈ entryFiltration F (u 0) (u (Fin.last k)) (∑ j, t j) := by
  induction k with
  | zero =>
    simpa using (one_mem_entryFiltration (F := F) (u 0))
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact mul_mem_entryFiltration (hA 0)
      (ih (u ∘ Fin.succ) (t ∘ Fin.succ) (A ∘ Fin.succ) fun j ↦ hA j.succ)

section CommRing

variable {R : Type*} [CommRing R] {F : D → AddSubgroup R} [GradedMonoid F]
variable [Fintype n] [DecidableEq n] {u v : n → D} {t : D} {A : Matrix n n R}

/-- The determinant lies in level `card n • t + ∑ i, u i - ∑ j, v j`. -/
theorem det_mem_of_mem_entryFiltration (hA : A ∈ entryFiltration F u v t) :
    A.det ∈ F (Fintype.card n • t + (∑ i, u i) - ∑ j, v j) := by
  rw [mem_entryFiltration_iff] at hA
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  -- `(F := Finset.univ)` names the index finset of `prod_mem_graded`, not the filtration.
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ u] using
    prod_mem_graded F (fun j ↦ t + u (σ j) - v j) (fun j ↦ A (σ j) j)
      (F := Finset.univ) fun j _ ↦ hA (σ j) j

/-- Entry `(j, i)` of the adjugate, the `(i, j)` cofactor, lies at the determinant level minus
the level `t + u i - v j` of the deleted entry. With the shifts swapped, it composes with `A`
under `mul_mem_entryFiltration`. -/
theorem adjugate_mem_entryFiltration (hA : A ∈ entryFiltration F u v t) :
    A.adjugate ∈ entryFiltration F v u ((Fintype.card n - 1) • t + (∑ i, u i) - ∑ j, v j) := by
  rw [mem_entryFiltration_iff] at hA ⊢
  intro j i
  rw [adjugate_apply]
  -- Replace the deleted row by a coordinate vector, whose only nonzero entry is at level zero.
  let u' := Function.update u i (v j - t)
  have hrow : A.updateRow i (Pi.single j 1) ∈ entryFiltration F u' v t := by
    rw [mem_entryFiltration_iff]
    intro b c
    by_cases hb : b = i
    · subst b
      by_cases hc : c = j
      · subst c
        simpa [u'] using one_mem_graded F
      · simp [hc, Pi.single_eq_of_ne]
    · simpa [u', hb] using hA b c
  have hsum : (∑ b, u' b) = (∑ b, u b) - u i + (v j - t) := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    abel
  have h := det_mem_of_mem_entryFiltration hrow
  rw [hsum] at h
  convert h using 1
  have ht : Fintype.card n • t = (Fintype.card n - 1) • t + t := by
    rw [← succ_nsmul, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)]
  rw [ht]
  abel_nf

end CommRing
end Matrix
