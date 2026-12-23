/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.Algebra.Lie.Matrix.NegConjTranspose
public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary

/-!
# The embedding of `𝔲(p, q)` in `𝔰𝔭(p, q)`

The block matrix `diag(A, -Aᵀ)` is in `𝔰𝔭(p, q)` exactly when `A` is in `𝔲(p, q)`. The resulting
embedding of real Lie algebras commutes with the involutions `X ↦ -Xᴴ`.

## Main definitions

* `TauCeti.indefiniteUnitaryToQuaternionicUnitary`: the embedding of `𝔲(p, q)` in `𝔰𝔭(p, q)`.

## Main results

* `TauCeti.fromBlocks_mem_quaternionicUnitaryLieAlgebra_iff`: `diag(A, -Aᵀ)` is in `𝔰𝔭(p, q)`
  exactly when `A` is in `𝔲(p, q)`.
* `TauCeti.indefiniteUnitaryToQuaternionicUnitary_restrictNegConjTranspose`: the embedding commutes
  with `X ↦ -Xᴴ`.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- `diag(A, -Aᵀ)` is in `𝔰𝔭(p, q)` exactly when `A` is in `𝔲(p, q)`. -/
theorem fromBlocks_mem_quaternionicUnitaryLieAlgebra_iff {A : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    fromBlocks A 0 0 (-Aᵀ) ∈ quaternionicUnitaryLieAlgebra p q ↔
      A ∈ indefiniteUnitaryLieAlgebra p q := by
  have hl (a : p ⊕ q) : quaternionicUnitaryWeight (.inl a) = indefiniteDiagonal p q ℂ a a := by
    cases a <;> simp [indefiniteDiagonal]
  have hr (a : p ⊕ q) : quaternionicUnitaryWeight (.inr a) = indefiniteDiagonal p q ℂ a a := by
    cases a <;> simp [indefiniteDiagonal]
  rw [mem_quaternionicUnitaryLieAlgebra_iff_forall, mem_indefiniteUnitaryLieAlgebra_iff_forall]
  refine ⟨fun h a b ↦ by simpa [hl] using h.2.2.2 (.inl b) (.inl a), fun h ↦
    ⟨by simp, by simp, by simp, fun α β ↦ ?_⟩⟩
  rcases α with a | a <;> rcases β with b | b
  · simpa [hl] using h b a
  · simp
  · simp
  · simp only [hr, fromBlocks_apply₂₂, Matrix.neg_apply, transpose_apply, star_neg]
    have := h a b
    rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (R := ℂ) a with ha | ha <;>
      rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (R := ℂ) b with hb | hb <;>
      rw [ha, hb] at this ⊢ <;>
      first | linear_combination this | linear_combination -this

variable (p q) in
/-- The embedding `A ↦ diag(A, -Aᵀ)` of `𝔲(p, q)` in `𝔰𝔭(p, q)`. -/
noncomputable def indefiniteUnitaryToQuaternionicUnitary :
    indefiniteUnitaryLieAlgebra p q →ₗ⁅ℝ⁆ quaternionicUnitaryLieAlgebra p q where
  toFun A := ⟨fromBlocks A.val 0 0 (-A.valᵀ),
    fromBlocks_mem_quaternionicUnitaryLieAlgebra_iff.mpr A.property⟩
  map_add' A B := Subtype.ext <| by simp [fromBlocks_add, add_comm]
  map_smul' c A := Subtype.ext <| by simp [fromBlocks_smul]
  map_lie' {A B} := Subtype.ext <| by
    simp [Ring.lie_def, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      add_comm]

/-- `indefiniteUnitaryToQuaternionicUnitary` sends `A` to `diag(A, -Aᵀ)`. -/
@[simp]
theorem coe_indefiniteUnitaryToQuaternionicUnitary_apply (A : indefiniteUnitaryLieAlgebra p q) :
    (indefiniteUnitaryToQuaternionicUnitary p q A :
        Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) =
      fromBlocks A.val 0 0 (-A.valᵀ) :=
  (rfl)

/-- `𝔲(p, q) → 𝔰𝔭(p, q)` is injective. -/
theorem indefiniteUnitaryToQuaternionicUnitary_injective :
    Function.Injective (indefiniteUnitaryToQuaternionicUnitary p q) := fun _ _ h ↦
  Subtype.ext (fromBlocks_inj.mp (congrArg Subtype.val h)).1

/-- `𝔲(p, q) → 𝔰𝔭(p, q)` commutes with `X ↦ -Xᴴ`. -/
theorem indefiniteUnitaryToQuaternionicUnitary_restrictNegConjTranspose
    (A : indefiniteUnitaryLieAlgebra p q) :
    indefiniteUnitaryToQuaternionicUnitary p q
        ((indefiniteUnitaryLieAlgebra p q).restrictNegConjTranspose
          (fun _ ↦ conjTranspose_mem_indefiniteUnitaryLieAlgebra) A) =
      (quaternionicUnitaryLieAlgebra p q).restrictNegConjTranspose
        (fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra)
        (indefiniteUnitaryToQuaternionicUnitary p q A) :=
  Subtype.ext <| by ext (a | a) (b | b) <;> simp

end TauCeti
