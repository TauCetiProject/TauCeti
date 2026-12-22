/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Basic

/-!
# Matrices commuting with every permutation matrix

A square matrix `M` indexed by a type `α` commutes with the permutation matrix of `σ` exactly when
relabelling its rows and columns by `σ` leaves it unchanged (`Matrix.commute_permMatrix_iff`). If
this holds for every permutation, the entry `M i j` depends only on whether `i = j`, because a
permutation carries any pair of distinct indices to any other
(`Matrix.forall_submatrix_perm_eq_iff`). Over a ring these matrices are the combinations
`a • 1 + b • 𝟙𝟙ᵀ` of the identity and the all-ones matrix
(`Matrix.forall_commute_permMatrix_iff`).

Read on vectors `x : α → R`, a matrix commutes with the permutation matrix of `σ` exactly when
`x ↦ M *ᵥ x` turns relabelling the input by `σ` into relabelling the output by `σ`
(`Matrix.forall_mulVec_comp_perm_iff`). After a coordinatewise injective map `f`, the layer
`x ↦ f ∘ (M *ᵥ x)` of a neural network is equivariant in the same sense exactly when `M` is
(`Matrix.forall_comp_mulVec_comp_perm_iff`). Without injectivity "only if" fails: for a constant
`f` the layer is equivariant for every `M`.

## Main results

* `Matrix.commute_permMatrix_iff`: `M` commutes with `σ.permMatrix R` if and only if
  `M.submatrix σ σ = M`.
* `Matrix.forall_submatrix_perm_eq_iff`: `M.submatrix σ σ = M` for every `σ` if and only if `M`
  has a constant diagonal and constant off-diagonal entries.
* `Matrix.forall_commute_permMatrix_iff`: over a ring, the matrices commuting with every
  permutation matrix are the `a • 1 + b • 𝟙𝟙ᵀ`.
* `Matrix.forall_comp_mulVec_comp_perm_iff`: for an injective `f`, the layer `x ↦ f ∘ (M *ᵥ x)`
  is permutation-equivariant if and only if `M` commutes with every permutation matrix.

## References

* M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Póczos, R. Salakhutdinov, A. Smola, *Deep sets*,
  NIPS 2017, arXiv:1703.06114v3, Lemma 3 (p. 2).
-/

public section

open Equiv

namespace Matrix

variable {α R : Type*}

section Submatrix

/-- In a matrix unchanged by relabelling its rows and columns by any one permutation, two entries
agree when their positions have the same equality pattern. -/
private theorem apply_eq_apply_of_forall_submatrix_perm_eq {M : Matrix α α R}
    (hM : ∀ σ : Perm α, M.submatrix σ σ = M) {i j i' j' : α} (h : i = j ↔ i' = j') :
    M i j = M i' j' := by
  obtain ⟨σ, -, hσ⟩ := TauCeti.exists_perm_apply_eq_of_eq_iff (fun _ : α ↦ ())
    (a := ![i, j]) (b := ![i', j']) (fun k l ↦ by
      fin_cases k <;> fin_cases l <;> simp [h, eq_comm]) fun _ ↦ rfl
  have hi : σ i = i' := by simpa using hσ 0
  have hj : σ j = j' := by simpa using hσ 1
  rw [← hi, ← hj]
  exact (congrFun (congrFun (hM σ) i) j).symm

/-- A matrix is unchanged by relabelling its rows and columns by any one permutation exactly when
it has a single entry `c` on the diagonal and a single entry `d` off it. -/
theorem forall_submatrix_perm_eq_iff [DecidableEq α] [Nonempty R] (M : Matrix α α R) :
    (∀ σ : Perm α, M.submatrix σ σ = M) ↔
      ∃ c d : R, M = of fun i j ↦ if i = j then c else d := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · classical
    -- Read `c` off any diagonal entry and `d` off any off-diagonal entry, if there are any.
    refine ⟨if h : Nonempty α then M h.some h.some else Classical.arbitrary R,
      if h : ∃ p : α × α, p.1 ≠ p.2 then M h.choose.1 h.choose.2 else Classical.arbitrary R, ?_⟩
    ext i j
    rw [of_apply]
    split_ifs with hij hα hα
    · exact apply_eq_apply_of_forall_submatrix_perm_eq hM (by simp [hij])
    · exact (hα ⟨i⟩).elim
    · exact apply_eq_apply_of_forall_submatrix_perm_eq hM (by simp [hij, hα.choose_spec])
    · exact (hα ⟨(i, j), hij⟩).elim
  · rintro ⟨c, d, rfl⟩ σ
    ext i j
    simp [σ.injective.eq_iff]

end Submatrix

section Commute

variable [Fintype α] [DecidableEq α]

/-- A matrix commutes with the permutation matrix of `σ` exactly when relabelling its rows and
columns by `σ` leaves it unchanged. -/
theorem commute_permMatrix_iff [NonAssocSemiring R] (σ : Perm α) (M : Matrix α α R) :
    Commute (σ.permMatrix R) M ↔ M.submatrix σ σ = M := by
  rw [Commute, SemiconjBy, Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  constructor <;> intro h <;> ext i j
  · simpa using congrFun (congrFun h i) (σ j)
  · simpa using congrFun (congrFun h i) (σ.symm j)

/-- **Permutation-equivariant matrices** (Zaheer et al., Lemma 3). Over a ring, the matrices that
commute with every permutation matrix are the combinations `a • 1 + b • 𝟙𝟙ᵀ` of the identity and
the all-ones matrix. -/
theorem forall_commute_permMatrix_iff [Ring R] (M : Matrix α α R) :
    (∀ σ : Perm α, Commute (σ.permMatrix R) M) ↔
      ∃ a b : R, M = a • 1 + b • of fun _ _ ↦ 1 := by
  simp_rw [commute_permMatrix_iff, forall_submatrix_perm_eq_iff]
  constructor
  · rintro ⟨c, d, rfl⟩
    refine ⟨c - d, d, ?_⟩
    ext i j
    by_cases h : i = j <;> simp [h]
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + b, b, ?_⟩
    ext i j
    by_cases h : i = j <;> simp [h]

variable [NonAssocSemiring R]

/-- The map `x ↦ M *ᵥ x` turns relabelling the input by `σ` into relabelling the output by `σ`
exactly when `M` commutes with the permutation matrix of `σ`. -/
theorem forall_mulVec_comp_perm_iff (σ : Perm α) (M : Matrix α α R) :
    (∀ x : α → R, M *ᵥ (x ∘ σ) = (M *ᵥ x) ∘ σ) ↔ Commute (σ.permMatrix R) M := by
  rw [commute_permMatrix_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · ext i j
    have := congrFun (h (Pi.single (σ j) 1)) i
    rw [Function.comp_apply, Pi.single_comp_equiv, mulVec_single_one, mulVec_single_one,
      col_apply, col_apply] at this
    simpa [eq_comm] using this
  · ext i
    conv_lhs => rw [← h]
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp σ fun k ↦ M (σ i) k * x k

/-- **Deep Sets layers** (Zaheer et al., Lemma 3). For an injective `f : R → S` applied
coordinatewise, the layer `x ↦ f ∘ (M *ᵥ x)` turns every relabelling of its input into the same
relabelling of its output exactly when `M` commutes with every permutation matrix. -/
theorem forall_comp_mulVec_comp_perm_iff {S : Type*} {f : R → S} (hf : Function.Injective f)
    (M : Matrix α α R) :
    (∀ (σ : Perm α) (x : α → R), f ∘ (M *ᵥ (x ∘ σ)) = f ∘ (M *ᵥ x) ∘ σ) ↔
      ∀ σ : Perm α, Commute (σ.permMatrix R) M := by
  simp_rw [← forall_mulVec_comp_perm_iff, hf.comp_left.eq_iff]

end Commute

end Matrix
