/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.Algebra.Lie.Matrix.NegConjTranspose

/-!
# The embedding of `𝔰𝔬(p, q)` in `𝔰𝔲(p, q)`

A real matrix is in `𝔰𝔬(p, q)` exactly when it is in `𝔰𝔲(p, q)` as a complex matrix. The resulting
embedding of real Lie algebras intertwines the involutions `X ↦ -Xᵀ` and `X ↦ -Xᴴ`.

## Main definitions

* `TauCeti.so'ToSpecialIndefiniteUnitary`: the embedding of `𝔰𝔬(p, q)` in `𝔰𝔲(p, q)`.

## Main results

* `TauCeti.map_ofReal_mem_specialIndefiniteUnitaryLieAlgebra_iff`: a real matrix is in `𝔰𝔬(p, q)`
  exactly when it is in `𝔰𝔲(p, q)` as a complex matrix.
* `TauCeti.so'ToSpecialIndefiniteUnitary_restrictNegConjTranspose`: the embedding intertwines
  `X ↦ -Xᵀ` with `X ↦ -Xᴴ`.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- A real matrix is in `𝔰𝔬(p, q)` exactly when it is in `𝔲(p, q)` as a complex matrix. -/
theorem map_ofReal_mem_indefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℝ} :
    X.map Complex.ofReal ∈ indefiniteUnitaryLieAlgebra p q ↔ X ∈ so' p q ℝ := by
  rw [mem_indefiniteUnitaryLieAlgebra_iff_forall, mem_so'_iff_forall]
  refine forall₂_congr fun a b ↦ ?_
  have hJ (c : p ⊕ q) :
      indefiniteDiagonal p q ℂ c c = ((indefiniteDiagonal p q ℝ c c : ℝ) : ℂ) := by
    cases c <;> simp [indefiniteDiagonal]
  rw [map_apply, map_apply, hJ, hJ, Complex.star_def, Complex.conj_ofReal]
  norm_cast

/-- A real matrix is in `𝔰𝔬(p, q)` exactly when it is in `𝔰𝔲(p, q)` as a complex matrix. -/
theorem map_ofReal_mem_specialIndefiniteUnitaryLieAlgebra_iff
    {X : Matrix (p ⊕ q) (p ⊕ q) ℝ} :
    X.map Complex.ofReal ∈ specialIndefiniteUnitaryLieAlgebra p q ↔ X ∈ so' p q ℝ := by
  rw [mem_specialIndefiniteUnitaryLieAlgebra_iff, map_ofReal_mem_indefiniteUnitaryLieAlgebra_iff,
    and_iff_left_iff_imp]
  intro hX
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [diag_apply, map_apply, apply_self_of_mem_so' hX (.of_ne_zero two_ne_zero),
    Complex.ofReal_zero]

variable (p q) in
/-- The embedding of `𝔰𝔬(p, q)` in `𝔰𝔲(p, q)`, viewing a real matrix as a complex matrix. -/
noncomputable def so'ToSpecialIndefiniteUnitary :
    so' p q ℝ →ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra p q where
  toFun X := ⟨(Complex.ofRealAm.mapMatrix (m := p ⊕ q)).toLieHom X.val,
    map_ofReal_mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr X.property⟩
  map_add' X Y := Subtype.ext <| map_add _ X.val Y.val
  map_smul' c X := Subtype.ext <| map_smul _ c X.val
  map_lie' {X Y} := Subtype.ext <| LieHom.map_lie _ X.val Y.val

/-- `so'ToSpecialIndefiniteUnitary` views a real matrix as a complex matrix. -/
@[simp]
theorem coe_so'ToSpecialIndefiniteUnitary_apply (X : so' p q ℝ) :
    (so'ToSpecialIndefiniteUnitary p q X : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      (X : Matrix (p ⊕ q) (p ⊕ q) ℝ).map Complex.ofReal := by
  simp [so'ToSpecialIndefiniteUnitary, AlgHom.mapMatrix_apply]

/-- `𝔰𝔬(p, q) → 𝔰𝔲(p, q)` is injective. -/
theorem so'ToSpecialIndefiniteUnitary_injective :
    Function.Injective (so'ToSpecialIndefiniteUnitary p q) := fun _ _ h ↦
  Subtype.ext <| Matrix.map_injective Complex.ofReal_injective (congrArg Subtype.val h)

/-- `𝔰𝔬(p, q) → 𝔰𝔲(p, q)` intertwines `X ↦ -Xᵀ` with `X ↦ -Xᴴ`. -/
theorem so'ToSpecialIndefiniteUnitary_restrictNegConjTranspose (X : so' p q ℝ) :
    so'ToSpecialIndefiniteUnitary p q
        ((so' p q ℝ).restrictNegConjTranspose (fun _ ↦ conjTranspose_mem_so') X) =
      (specialIndefiniteUnitaryLieAlgebra p q).restrictNegConjTranspose
        (fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra)
        (so'ToSpecialIndefiniteUnitary p q X) :=
  Subtype.ext <| Matrix.ext fun _ _ ↦ by simp

end TauCeti
