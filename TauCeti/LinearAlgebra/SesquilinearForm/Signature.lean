/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Form
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Sesquilinear forms of signature `(r, s)`

A sesquilinear form `B` on a vector space over a field with involution has signature `(r, s)` when
some basis has Gram matrix `diag(1, …, 1, -1, …, -1)`, with `r` entries `1` and `s` entries `-1`.
Such a basis is called orthonormal for the form, and its coordinates are an isometry with the
standard form `TauCeti.Matrix.indefiniteForm (Fin r) (Fin s) K`. So the form is nondegenerate and
symmetric for the involution. Over `ℝ` and `ℂ` these are the nondegenerate
symmetric, respectively hermitian, forms with `r` positive and `s` negative directions.

This is a property rather than a function of `B`: over a general field a form may have several
signatures, or none.

## Main definitions

* `LinearMap.HasSignature`: the form has signature `(r, s)`.

## Main results

* `LinearMap.HasSignature.finrank_eq`: the dimension is `r + s`.
* `LinearMap.HasSignature.congr`: an isometric form has the same signature.
* `LinearMap.hasSignature_iff_exists_linearEquiv`: the forms of signature `(r, s)` are the forms
  isometric to the standard one.
* `LinearMap.HasSignature.isSymm` and `LinearMap.HasSignature.nondegenerate`: a form of signature
  `(r, s)` is symmetric for the involution, and nondegenerate.
* `Matrix.hasSignature_indefiniteDiagonal`: the form of the matrix
  `LieAlgebra.Orthogonal.indefiniteDiagonal (Fin r) (Fin s) K` has signature `(r, s)`.
-/

public section

open LieAlgebra.Orthogonal Module

namespace LinearMap

variable {K M M' : Type*} [Field K] [StarRing K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] {B : M →ₛₗ[starRingEnd K] M →ₗ[K] K} {B' : M' →ₛₗ[starRingEnd K] M' →ₗ[K] K}
  {r s : ℕ}

/-- A sesquilinear form has **signature `(r, s)`** if its Gram matrix in some basis is
`diag(1, …, 1, -1, …, -1)`, with `r` entries `1` and `s` entries `-1`. -/
def HasSignature (B : M →ₛₗ[starRingEnd K] M →ₗ[K] K) (r s : ℕ) : Prop :=
  ∃ b : Basis (Fin r ⊕ Fin s) K M,
    ∀ i j, B (b i) (b j) = indefiniteDiagonal (Fin r) (Fin s) K i j

/-- A form has signature `(r, s)` exactly when it has an orthonormal basis with `r` vectors of
value `1` and `s` vectors of value `-1`. -/
theorem hasSignature_iff :
    B.HasSignature r s ↔ ∃ b : Basis (Fin r ⊕ Fin s) K M,
      ∀ i j, B (b i) (b j) = indefiniteDiagonal (Fin r) (Fin s) K i j :=
  Iff.rfl

/-- The dimension of a space with a form of signature `(r, s)` is `r + s`. -/
theorem HasSignature.finrank_eq (h : B.HasSignature r s) : finrank K M = r + s := by
  obtain ⟨b, -⟩ := h
  simpa using finrank_eq_card_basis b

/-- The signature is invariant under isometries. -/
theorem HasSignature.congr (h : B.HasSignature r s) (e : M ≃ₗ[K] M')
    (he : ∀ x y, B' (e x) (e y) = B x y) : B'.HasSignature r s := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.map e, fun i j ↦ by rw [b.map_apply, b.map_apply, he, hb]⟩

end LinearMap

/-- The form `⟨z, w⟩ = ∑ i, star (z i) * w i - ∑ j, star (z j) * w j` on `K^(r + s)` has signature
`(r, s)`. -/
theorem Matrix.hasSignature_indefiniteDiagonal (K : Type*) [Field K] [StarRing K] (r s : ℕ) :
    (Matrix.toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)
      (indefiniteDiagonal (Fin r) (Fin s) K)).HasSignature r s :=
  LinearMap.hasSignature_iff.2 ⟨Pi.basisFun K _, fun i j ↦ by simp⟩

namespace LinearMap

open TauCeti.Matrix

variable {K M : Type*} [Field K] [StarRing K] [AddCommGroup M] [Module K M]
  {B : M →ₛₗ[starRingEnd K] M →ₗ[K] K} {r s : ℕ}

/-- **The forms of signature `(r, s)` are the forms isometric to the standard one**
`⟨z, w⟩ = ∑ i, star (z i) * w i - ∑ j, star (z j) * w j` on `K^(r + s)`. -/
theorem hasSignature_iff_exists_linearEquiv :
    B.HasSignature r s ↔ ∃ e : (Fin r ⊕ Fin s → K) ≃ₗ[K] M,
      ∀ x y, B (e x) (e y) = indefiniteForm (Fin r) (Fin s) K x y := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ (Matrix.hasSignature_indefiniteDiagonal K r s).congr e he⟩
  obtain ⟨b, hb⟩ := hasSignature_iff.1 h
  refine ⟨b.equivFun.symm, fun x y ↦ ?_⟩
  -- Both sides are sesquilinear in `x` and `y`, so it suffices to compare them on basis vectors.
  have h : (B.comp b.equivFun.symm.toLinearMap).compl₂ b.equivFun.symm.toLinearMap =
      indefiniteForm (Fin r) (Fin s) K :=
    ext_basis (Pi.basisFun K _) (Pi.basisFun K _) fun i j ↦ by simp [hb]
  simpa using LinearMap.congr_fun₂ h x y

/-- A form of signature `(r, s)` is symmetric for the involution: `star (B x y) = B y x`. -/
theorem HasSignature.isSymm (h : B.HasSignature r s) : B.IsSymm := by
  obtain ⟨e, he⟩ := hasSignature_iff_exists_linearEquiv.1 h
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [he, he, ← indefiniteHermitianSpace_form, (indefiniteHermitianSpace _ _ K).form_swap x y,
    one_smul]

/-- A form of signature `(r, s)` is nondegenerate. -/
theorem HasSignature.nondegenerate (h : B.HasSignature r s) : B.Nondegenerate := by
  obtain ⟨e, he⟩ := hasSignature_iff_exists_linearEquiv.1 h
  have hl : B.SeparatingLeft := fun x hx ↦ by
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [(indefiniteHermitianSpace (Fin r) (Fin s) K).separatingLeft x fun y ↦ ?_, map_zero]
    rw [indefiniteHermitianSpace_form, ← he, hx]
  exact ⟨hl, fun y hy ↦ hl y fun x ↦ by rw [← h.isSymm.eq x y, hy, map_zero]⟩

end LinearMap
