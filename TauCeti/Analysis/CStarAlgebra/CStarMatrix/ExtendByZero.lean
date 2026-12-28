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
    (i j : m) : extendByZeroNonUnitalStarAlgHom R B e x (e i) (e j) = x i j :=
  extendByZero_apply _ e e i j

/-- The corner embedding along `e` vanishes on the rows outside the range of `e`. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_apply_of_notMem_range_left (e : m ↪ n)
    (x : CStarMatrix m m B) {i : n} (hi : i ∉ Set.range e) (j : n) :
    extendByZeroNonUnitalStarAlgHom R B e x i j = 0 :=
  extendByZero_apply_of_notMem_range_left _ e e hi j

/-- The corner embedding along `e` vanishes on the columns outside the range of `e`. -/
@[simp]
theorem extendByZeroNonUnitalStarAlgHom_apply_of_notMem_range_right (e : m ↪ n)
    (x : CStarMatrix m m B) (i : n) {j : n} (hj : j ∉ Set.range e) :
    extendByZeroNonUnitalStarAlgHom R B e x i j = 0 :=
  extendByZero_apply_of_notMem_range_right _ e e i hj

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

end CStarMatrix
