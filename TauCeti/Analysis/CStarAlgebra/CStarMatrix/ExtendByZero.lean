/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Data.Matrix.ExtendByZero
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Corner embeddings of C⋆-matrices along an embedding of indices

For an embedding `e : m ↪ n` of finite index types, extending a matrix by zero along `e` in both
its rows and its columns embeds `CStarMatrix m m B` as a corner of `CStarMatrix n n B`
(`CStarMatrix.extendByZeroNonUnitalStarAlgHom`). This is the map `M_m(B) → M_n(B)`,
`x ↦ x ⊕ 0`, through which matrices of different sizes over a C⋆-algebra are compared, and,
for a bijective `e`, the simultaneous permutation of rows and columns.

The entries of the image are those of `x` at `(e i, e j)` and `0` elsewhere
(`CStarMatrix.extendByZeroNonUnitalStarAlgHom_apply_apply`,
`CStarMatrix.extendByZeroNonUnitalStarAlgHom_apply_of_notMem_range_left`,
`CStarMatrix.extendByZeroNonUnitalStarAlgHom_apply_of_notMem_range_right`), and restricting the
image back to the rows and columns of `e` recovers `x`
(`CStarMatrix.submatrix_extendByZeroNonUnitalStarAlgHom`).

The corner embeddings are functorial in `e`: along the identity embedding they are the identity
(`CStarMatrix.extendByZeroNonUnitalStarAlgHom_refl`), and along `m ↪ n ↪ l` they compose
(`CStarMatrix.extendByZeroNonUnitalStarAlgHom_trans`).
-/

public section

open Matrix

namespace CStarMatrix

variable (R B : Type*) {m n : Type*} [Fintype m] [Fintype n] [Monoid R]
  [NonUnitalNonAssocSemiring B] [StarAddMonoid B] [DistribMulAction R B]

/-- The **corner embedding along an embedding of indices** `e : m ↪ n`: extending by zero in
rows and columns, as a non-unital star algebra homomorphism `M_m(B) → M_n(B)`. -/
noncomputable def extendByZeroNonUnitalStarAlgHom (e : m ↪ n) :
    CStarMatrix m m B →⋆ₙₐ[R] CStarMatrix n n B where
  toFun x := ofMatrix ((ofMatrix.symm x).extendByZero e e)
  map_smul' c x := ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_smul, Equiv.symm_apply_apply, extendByZero_smul, MonoidHom.id_apply]
  map_zero' := ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_zero, Equiv.symm_apply_apply, extendByZero_zero]
  map_add' x y := ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_add, Equiv.symm_apply_apply, extendByZero_add]
  map_mul' x y := ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_mul, Equiv.symm_apply_apply, extendByZero_mul _ _ e e e]
  map_star' x := ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_star, Equiv.symm_apply_apply, conjTranspose_extendByZero]

variable {R B}

/-- The corner embedding along `e` extends a matrix by zero along `e`. -/
theorem extendByZeroNonUnitalStarAlgHom_apply (e : m ↪ n) (x : CStarMatrix m m B) :
    extendByZeroNonUnitalStarAlgHom R B e x = ofMatrix ((ofMatrix.symm x).extendByZero e e) :=
  (rfl)

/-- The entry of the corner embedding along `e` at `(e i, e j)` is the entry of `x` at
`(i, j)`. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_apply_apply (e : m ↪ n) (x : CStarMatrix m m B)
    (i j : m) : extendByZeroNonUnitalStarAlgHom R B e x (e i) (e j) = x i j := by
  rw [extendByZeroNonUnitalStarAlgHom_apply, ofMatrix_apply, extendByZero_apply,
    ofMatrix_symm_apply]

/-- The corner embedding along `e` vanishes on the rows outside the range of `e`. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_apply_of_notMem_range_left (e : m ↪ n)
    (x : CStarMatrix m m B) {i : n} (hi : i ∉ Set.range e) (j : n) :
    extendByZeroNonUnitalStarAlgHom R B e x i j = 0 := by
  rw [extendByZeroNonUnitalStarAlgHom_apply, ofMatrix_apply,
    extendByZero_apply_of_notMem_range_left _ _ _ hi]

/-- The corner embedding along `e` vanishes on the columns outside the range of `e`. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_apply_of_notMem_range_right (e : m ↪ n)
    (x : CStarMatrix m m B) (i : n) {j : n} (hj : j ∉ Set.range e) :
    extendByZeroNonUnitalStarAlgHom R B e x i j = 0 := by
  rw [extendByZeroNonUnitalStarAlgHom_apply, ofMatrix_apply,
    extendByZero_apply_of_notMem_range_right _ _ _ _ hj]

/-- Restricting the corner embedding along `e` to the rows and columns in the range of `e`
recovers the matrix. -/
@[simp]
theorem submatrix_extendByZeroNonUnitalStarAlgHom (e : m ↪ n) (x : CStarMatrix m m B) :
    ofMatrix ((ofMatrix.symm (extendByZeroNonUnitalStarAlgHom R B e x)).submatrix e e) = x :=
  ofMatrix.symm.injective <| by
    simp only [extendByZeroNonUnitalStarAlgHom_apply, Equiv.symm_apply_apply,
      submatrix_extendByZero]

/-- The corner embedding along an embedding of indices is injective. -/
theorem extendByZeroNonUnitalStarAlgHom_injective (e : m ↪ n) :
    Function.Injective (extendByZeroNonUnitalStarAlgHom R B e) := fun x y h => by
  rw [← submatrix_extendByZeroNonUnitalStarAlgHom (R := R) e x, h,
    submatrix_extendByZeroNonUnitalStarAlgHom]

/-- The corner embedding along the identity embedding is the identity. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_refl :
    extendByZeroNonUnitalStarAlgHom R B (Function.Embedding.refl m) =
      NonUnitalStarAlgHom.id R (CStarMatrix m m B) := by
  ext1 x
  rw [extendByZeroNonUnitalStarAlgHom_apply, extendByZero_refl, Equiv.apply_symm_apply,
    NonUnitalStarAlgHom.coe_id, id_eq]

/-- The corner embedding along a composite `m ↪ n ↪ l` is the composite of the corner embeddings
`M_m(B) → M_n(B) → M_l(B)`. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_trans {l : Type*} [Fintype l] (e : m ↪ n) (f : n ↪ l) :
    extendByZeroNonUnitalStarAlgHom R B (e.trans f) =
      (extendByZeroNonUnitalStarAlgHom R B f).comp (extendByZeroNonUnitalStarAlgHom R B e) := by
  ext1 x
  simp only [NonUnitalStarAlgHom.comp_apply, extendByZeroNonUnitalStarAlgHom_apply,
    Equiv.symm_apply_apply, extendByZero_extendByZero]

end CStarMatrix
