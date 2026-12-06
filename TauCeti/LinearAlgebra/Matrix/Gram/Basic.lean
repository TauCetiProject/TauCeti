/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.IsSymm` occurs in the statements below.
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# Gram forms, matrix reflection and Gram determinants

This file records the basic symmetry and quadratic-form preservation identities for the bilinear
and quadratic forms attached to a symmetric matrix, and the basic facts about the Gram
determinant `det (A * Aᵀ)` of the rows of a matrix `A`.

## Main results

* `TauCeti.vecMul_dotProduct_comm`: the bilinear form `(v, w) ↦ (v ᵥ* M) ⬝ᵥ w` of a symmetric matrix
  `M` is symmetric.
* `TauCeti.reflect_vecMul_dotProduct_self`: reflection in a vector of norm two preserves the value
  `(v ᵥ* M) ⬝ᵥ v` of the form at every vector.
* `TauCeti.reflect_dotProduct_self`: reflection in a vector of norm two preserves the squared
  length `v ⬝ᵥ v` for the standard dot product.
* `Matrix.det_mul_transpose_mul_left`: the Gram determinant of `B * A` is `det B ^ 2` times that
  of `A`.
* `Matrix.det_mul_transpose_ne_zero_iff`: over a linearly ordered commutative ring, the Gram
  determinant `det (A * Aᵀ)` is nonzero exactly when the rows of `A` are linearly independent.
* `Matrix.transpose_mul_self_eq_card_smul_one_of_isEmpty`: with no rows or no columns,
  `Aᵀ * A = (card m) • 1`.
* `Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp`: two matrices over a commutative ring are
  equal if their bilinear pairings agree on a family of vectors whose images under an injective
  ring homomorphism span.
-/

public section

namespace TauCeti

open _root_.Matrix

variable {n : Type*} [Fintype n]

/-- The bilinear form carried by a symmetric matrix is symmetric. -/
theorem vecMul_dotProduct_comm {R : Type*} [NonUnitalCommSemiring R] {M : Matrix n n R}
    (hM : M.IsSymm) (v w : n → R) :
    (v ᵥ* M) ⬝ᵥ w = (w ᵥ* M) ⬝ᵥ v := by
  rw [← dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hM.eq]

variable {R : Type*} [CommRing R] {M : Matrix n n R}

/-- **Reflection in a vector of norm two preserves the value of the quadratic form.** For a
symmetric matrix `M` and a vector `u` with `(u ᵥ* M) ⬝ᵥ u = 2`, reflection in `u` preserves the
value `(v ᵥ* M) ⬝ᵥ v` of the form at every vector `v`. This is what makes a family of norm-two
vectors stable under its own reflections once the family exhausts the norm-two vectors. -/
theorem reflect_vecMul_dotProduct_self (hM : M.IsSymm) {u : n → R} (hu : (u ᵥ* M) ⬝ᵥ u = 2)
    (v : n → R) :
    ((v - ((v ᵥ* M) ⬝ᵥ u) • u) ᵥ* M) ⬝ᵥ (v - ((v ᵥ* M) ⬝ᵥ u) • u) = (v ᵥ* M) ⬝ᵥ v := by
  simp only [sub_vecMul, smul_vecMul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hu, vecMul_dotProduct_comm hM u v]
  ring

/-- **Reflection in a vector of norm two preserves the squared length.** For a vector `u` with
`u ⬝ᵥ u = 2`, reflection in `u` preserves the standard dot product `v ⬝ᵥ v` of every vector `v`;
this is `TauCeti.reflect_vecMul_dotProduct_self` for the identity matrix. -/
theorem reflect_dotProduct_self {u : n → R} (hu : u ⬝ᵥ u = 2) (v : n → R) :
    (v - (v ⬝ᵥ u) • u) ⬝ᵥ (v - (v ⬝ᵥ u) • u) = v ⬝ᵥ v := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu,
    dotProduct_comm u v]
  ring

end TauCeti

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The Gram determinant of the rows of `B * A` is `det B ^ 2` times that of `A`. -/
theorem det_mul_transpose_mul_left [CommRing R] (B : Matrix m m R) (A : Matrix m n R) :
    (B * A * (B * A)ᵀ).det = B.det ^ 2 * (A * Aᵀ).det := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, det_mul, det_mul, det_transpose]
  ring

/-- Over a linearly ordered commutative ring, the Gram determinant `det (A * Aᵀ)` of the rows of
`A` is nonzero exactly when the rows are linearly independent. -/
theorem det_mul_transpose_ne_zero_iff [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix m n R} : (A * Aᵀ).det ≠ 0 ↔ LinearIndependent R A.row := by
  have key (v : m → R) : v ᵥ* (A * Aᵀ) = 0 ↔ v ᵥ* A = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← vecMul_vecMul, h, zero_vecMul]⟩
    have := congr($h ⬝ᵥ v)
    rw [← vecMul_vecMul, ← dotProduct_mulVec, mulVec_transpose] at this
    simpa using this
  rw [← vecMul_injective_iff, Ne, ← exists_vecMul_eq_zero_iff, ← coe_vecMulLinear,
    injective_iff_map_eq_zero]
  simp only [key, vecMulLinear_apply]
  grind

omit [DecidableEq m] [Fintype n] in
/-- With no rows or no columns, the Gram matrix `Aᵀ * A` of the columns of `A` is
`(card m) • 1`. If `m` is empty, both sides are `0`; if `n` is empty, all `n × n` matrices are
equal. -/
theorem transpose_mul_self_eq_card_smul_one_of_isEmpty [Semiring R] [DecidableEq n]
    (A : Matrix m n R) (h : IsEmpty m ∨ IsEmpty n) : Aᵀ * A = (Fintype.card m : R) • 1 := by
  rcases h with h | h
  · ext i j
    simp [Matrix.mul_apply]
  · exact Subsingleton.elim _ _

omit [DecidableEq m] [Fintype n] in
/-- Two square matrices over a commutative ring `R` are equal if their bilinear pairings
`v x ⬝ᵥ (A *ᵥ v y)` agree on a family `v : X → (m → R)` whose images under an injective ring
homomorphism `φ : R →+* K` span `m → K`. -/
theorem eq_of_dotProduct_mulVec_eq_of_span_range_comp {K X : Type*} [CommRing R] [CommRing K]
    {φ : R →+* K} (hφ : Function.Injective φ) {v : X → m → R}
    (hspan : Submodule.span K (Set.range fun x ↦ φ ∘ v x) = ⊤) {A B : Matrix m m R}
    (h : ∀ x y, v x ⬝ᵥ (A *ᵥ v y) = v x ⬝ᵥ (B *ᵥ v y)) : A = B := by
  classical
  suffices hAB : (A - B).map φ = 0 by
    rw [← sub_eq_zero]
    exact Matrix.map_injective hφ (hAB.trans (Matrix.map_zero φ (map_zero φ)).symm)
  refine (Matrix.toLinearMap₂' K).injective (LinearMap.ext_on_range hspan
    fun x ↦ LinearMap.ext_on_range hspan fun y ↦ ?_)
  have hD : v x ⬝ᵥ ((A - B) *ᵥ v y) = 0 := by
    rw [sub_mulVec, dotProduct_sub, h x y, sub_self]
  have hmap : (A - B).map φ *ᵥ (φ ∘ v y) = φ ∘ ((A - B) *ᵥ v y) :=
    funext fun i ↦ (RingHom.map_mulVec φ _ _ i).symm
  simp only [toLinearMap₂'_apply', map_zero, LinearMap.zero_apply]
  rw [hmap, ← RingHom.map_dotProduct, hD, map_zero]

end Matrix
