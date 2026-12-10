/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# Change of coefficients of scalar matrices, matrices over a product, and matrix subrings

This file complements the `RingHom.mapMatrix`, `Matrix.prodEquiv` and `Subring.matrix` API of
`Mathlib.Data.Matrix.Basic`.

## Main results

* `Subring.mem_matrix`: membership in the matrix subring `S.matrix` is entrywise membership.
* `RingHom.mapMatrix_smul_one`: `f.mapMatrix` sends the scalar matrix `a • 1` to `f a • 1`.
* `Matrix.map_sub_smul_one`: the entrywise image of `A - c • 1` under a ring homomorphism `φ` is
  `A.map φ - φ c • 1`.
* `Matrix.map_fst_prodEquiv_symm`, `Matrix.map_snd_prodEquiv_symm`: the components of the matrix
  over `α × β` built from a pair of matrices are the two matrices of the pair.
* `Matrix.mul_eq_of_map_fst_of_map_snd`: a product of matrices over `A × B` is determined by its
  two components.
* `Matrix.mul_eq_of_forall_map_apply`: a product of matrices over `Π j, A j` is determined by its
  components.
* `Matrix.piEquivOfEquiv`: a coefficient equivalence to a product decomposes matrices into
  their component matrices and assembles them in the reverse direction.
* `Matrix.eq_of_forall_map_pi`: the component maps jointly determine the matrix.
-/

public section

namespace RingHom

/-- `f.mapMatrix` sends the scalar matrix `a • 1` to `f a • 1`. -/
theorem mapMatrix_smul_one {m α β : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β) (a : α) :
    f.mapMatrix (a • (1 : Matrix m m α)) = f a • 1 := by
  rw [f.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul f),
    Matrix.map_one _ (map_zero f) (map_one f)]

end RingHom

namespace Subring

/-- A matrix lies in the matrix subring `S.matrix` exactly when all its entries lie in `S`. -/
@[simp]
theorem mem_matrix {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocRing R] {S : Subring R}
    {M : Matrix n n R} : M ∈ S.matrix ↔ ∀ i j, M i j ∈ S :=
  .rfl

end Subring

namespace Matrix

/-- The entrywise image of `A - c • 1` under a ring homomorphism `φ` is `A.map φ - φ c • 1`. -/
@[simp]
theorem map_sub_smul_one {n B C : Type*} [DecidableEq n] [NonAssocRing B] [NonAssocRing C]
    (A : Matrix n n B) (c : B) (φ : B →+* C) :
    (A - c • (1 : Matrix n n B)).map φ = A.map φ - φ c • (1 : Matrix n n C) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-! ### Matrices over a product -/

section Prod

variable {m n : Type*}

-- Not `@[simp]`: `Matrix.prodEquiv_symm_apply` already rewrites the left-hand side.
/-- The first component of the matrix over `α × β` with components `p.1` and `p.2` is `p.1`. -/
theorem map_fst_prodEquiv_symm {α β : Type*} (p : Matrix m n α × Matrix m n β) :
    ((prodEquiv m n α β).symm p).map Prod.fst = p.1 := by
  simpa only [prodEquiv_apply] using congrArg Prod.fst ((prodEquiv m n α β).apply_symm_apply p)

-- Not `@[simp]`: `Matrix.prodEquiv_symm_apply` already rewrites the left-hand side.
/-- The second component of the matrix over `α × β` with components `p.1` and `p.2` is `p.2`. -/
theorem map_snd_prodEquiv_symm {α β : Type*} (p : Matrix m n α × Matrix m n β) :
    ((prodEquiv m n α β).symm p).map Prod.snd = p.2 := by
  simpa only [prodEquiv_apply] using congrArg Prod.snd ((prodEquiv m n α β).apply_symm_apply p)

/-- A product of matrices over `A × B` is determined by its two components: both component maps
are multiplicative. -/
theorem mul_eq_of_map_fst_of_map_snd {A B ν : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Fintype ν] {P : Matrix m ν (A × B)} {Q : Matrix ν n (A × B)}
    {R : Matrix m n (A × B)} (hfst : P.map Prod.fst * Q.map Prod.fst = R.map Prod.fst)
    (hsnd : P.map Prod.snd * Q.map Prod.snd = R.map Prod.snd) : P * Q = R := by
  refine (prodEquiv m n A B).injective (Prod.ext ?_ ?_)
  · simpa only [prodEquiv_apply, ← NonUnitalRingHom.coe_fst, ← Matrix.map_mul] using hfst
  · simpa only [prodEquiv_apply, ← NonUnitalRingHom.coe_snd, ← Matrix.map_mul] using hsnd

end Prod

/-! ### Matrices over a product of a family -/

section Pi

variable {m n : Type*}

/-- A product of matrices over a product `Π j, A j` of semirings is determined by its
components: evaluation at each `j` is multiplicative. -/
theorem mul_eq_of_forall_map_apply {J ν : Type*} {A : J → Type*}
    [∀ j, NonUnitalNonAssocSemiring (A j)] [Fintype ν] {P : Matrix m ν (∀ j, A j)}
    {Q : Matrix ν n (∀ j, A j)} {R : Matrix m n (∀ j, A j)}
    (h : ∀ j, P.map (· j) * Q.map (· j) = R.map (· j)) : P * Q = R := by
  ext a b j
  simpa [Matrix.mul_apply] using congr_fun₂ (h j) a b

variable {R I : Type*} {S : I → Type*}

/-- A coefficient equivalence to a product identifies a matrix with its family of component
matrices. -/
def piEquivOfEquiv (e : R ≃ Π i, S i) : Matrix m n R ≃ Π i, Matrix m n (S i) :=
  e.mapMatrix.trans Matrix.piEquiv

/-- Each component is formed by projecting every entry of the matrix. -/
@[simp]
theorem piEquivOfEquiv_apply (e : R ≃ Π i, S i) (M : Matrix m n R) (i : I) :
    piEquivOfEquiv e M i = M.map (fun x ↦ e x i) := (rfl)

/-- Projecting an assembled matrix recovers the corresponding component. -/
@[simp]
theorem map_piEquivOfEquiv_symm (e : R ≃ Π i, S i) (M : ∀ i, Matrix m n (S i)) (i : I) :
    ((piEquivOfEquiv e).symm M).map (fun x ↦ e x i) = M i := by
  simpa only [piEquivOfEquiv_apply] using congrFun ((piEquivOfEquiv e).apply_symm_apply M) i

/-- Two matrices are equal if their images under all component maps are equal. -/
theorem eq_of_forall_map_pi (e : R ≃ Π i, S i) {M N : Matrix m n R}
    (h : ∀ i, M.map (fun x ↦ e x i) = N.map (fun x ↦ e x i)) : M = N :=
  (piEquivOfEquiv e).injective (funext fun i ↦ by simpa only [piEquivOfEquiv_apply] using h i)

end Pi

end Matrix
