/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Entrywise matrix maps, row-first coordinates and matrix subrings

This file complements the `RingHom.mapMatrix`, `Matrix.prodEquiv`, `Matrix.piEquiv` and
`Subring.matrix` API of `Mathlib.Data.Matrix.Basic`.

Row-first currying identifies functions on pairs with matrices, keeping the row index first
instead of the column-major order of `Matrix.vecLinearEquiv`.

## Main results

* `TauCeti.curryMatrixLinearEquiv`: the linear equivalence `(ι × κ → V) ≃ₗ[S] Matrix ι κ V`.

* `Subring.mem_matrix`: membership in the matrix subring `S.matrix` is entrywise membership.
* `Matrix.map_smul_one`: zero-preserving maps preserve scalar matrices on any index type.
* `RingHom.mapMatrix_smul_one`: `f.mapMatrix` sends the scalar matrix `a • 1` to `f a • 1`.
* `Matrix.map_sub_smul_one`: the entrywise image of `A - c • 1` under a ring homomorphism `φ` is
  `A.map φ - φ c • 1`.
* `Matrix.ext_of_map_injective_family`: two matrices are equal when their entrywise images under
  a jointly injective family of maps agree at every index.
* `Matrix.transpose_of_curry_comp_swap`: the matrix of a function `y ∘ swap` on `k × m` is the
  transpose of the matrix of `y`.
* `Matrix.map_fst_prodEquiv_symm`, `Matrix.map_snd_prodEquiv_symm`: the components of the matrix
  over `α × β` built from a pair of matrices are the two matrices of the pair.
* `Matrix.map_fst_mul_map_prod`, `Matrix.map_snd_mul_map_prod`: the components of
  `P * Q.map (f.prod g)` are `P.map Prod.fst * Q.map f` and `P.map Prod.snd * Q.map g`.
* `Matrix.mul_eq_of_map_fst_of_map_snd`: a product of matrices over `A × B` is determined by its
  two components.
* `Matrix.mul_eq_of_forall_map_apply`: a product of matrices over `Π j, A j` is determined by its
  components.
* `Matrix.piEquivOfEquiv`: a coefficient equivalence to a product decomposes matrices into
  their component matrices and assembles them in the reverse direction.
* `Matrix.map_evalRingHom_piEquiv_symm`: the image in a factor of the matrix over `Π j, A j`
  assembled by `Matrix.piEquiv` is the member of the family.
* `Matrix.map_comm` lifts a commuting square of functions to entrywise maps.
* `Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq` composes solutions of the matrix equations
  `σ(X) A = B X` and `σ(Y) B = C Y` to obtain `σ(Y X) A = C (Y X)`.
-/

public section

/-- A distributive scalar action on the entries acts pointwise on matrices. -/
instance (priority := 100) Matrix.distribSMul {S m n α : Type*}
    [AddZeroClass α] [DistribSMul S α] : DistribSMul S (Matrix m n α) :=
  inferInstanceAs (DistribSMul S (m → n → α))

/-- A zero-preserving map sends a scalar matrix to the scalar matrix of the image,
even on an infinite index type. -/
@[simp] theorem Matrix.map_smul_one {m α β F : Type*} [DecidableEq m]
    [MulZeroOneClass α] [MulZeroOneClass β] [FunLike F α β] [ZeroHomClass F α β]
    (f : F) (a : α) : (a • (1 : Matrix m m α)).map f = f a • (1 : Matrix m m β) := by
  ext i j
  by_cases h : i = j <;> simp [h, smul_eq_mul]

namespace RingHom

/-- `f.mapMatrix` sends the scalar matrix `a • 1` to `f a • 1`. -/
theorem mapMatrix_smul_one {m α β : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β) (a : α) :
    f.mapMatrix (a • (1 : Matrix m m α)) = f a • 1 :=
  Matrix.map_smul_one f a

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
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_smul_one]

/-- Two matrices over `α` are equal when their entrywise images under a jointly injective family of
maps `ψ : ∀ i, α → β i` agree at every index `i`. -/
theorem ext_of_map_injective_family {m n ι α : Type*} {β : ι → Type*} (ψ : ∀ i, α → β i)
    (hψ : Function.Injective fun a i ↦ ψ i a) {M N : Matrix m n α}
    (h : ∀ i, M.map (ψ i) = N.map (ψ i)) : M = N :=
  Matrix.ext fun r c ↦ hψ <| funext fun i ↦ by
    simpa only [map_apply] using congr_fun₂ (h i) r c

/-- The matrix of a function `y ∘ swap` on `k × m` is the transpose of the matrix of `y`. -/
theorem transpose_of_curry_comp_swap {m k α : Type*} (y : m × k → α) :
    (of (Function.curry (y ∘ Prod.swap)))ᵀ = of (Function.curry y) := by
  ext
  simp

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

variable {R A B ν : Type*} [NonAssocSemiring R] [NonAssocSemiring A] [NonAssocSemiring B]
  [Fintype ν] (P : Matrix m ν (A × B)) (f : R →+* A) (g : R →+* B) (Q : Matrix ν n R)

/-- The first component of `P * Q.map (f.prod g)` is `P.map Prod.fst * Q.map f`. -/
theorem map_fst_mul_map_prod : (P * Q.map (f.prod g)).map Prod.fst = P.map Prod.fst * Q.map f := by
  rw [← RingHom.coe_fst, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, RingHom.fst_comp_prod]

/-- The second component of `P * Q.map (f.prod g)` is `P.map Prod.snd * Q.map g`. -/
theorem map_snd_mul_map_prod : (P * Q.map (f.prod g)).map Prod.snd = P.map Prod.snd * Q.map g := by
  rw [← RingHom.coe_snd, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, RingHom.snd_comp_prod]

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

/-- The image in the factor `A j` of the matrix over `Π j, A j` assembled by `Matrix.piEquiv` from
a family of matrices is the member of the family at `j`. -/
@[simp]
theorem map_evalRingHom_piEquiv_symm {J : Type*} {A : J → Type*} [∀ j, NonAssocSemiring (A j)]
    (M : ∀ j, Matrix m n (A j)) (j : J) : (piEquiv.symm M).map (Pi.evalRingHom A j) = M j :=
  -- `piEquiv.symm M` has entries `fun j ↦ M j _ _`, and `Pi.evalRingHom A j` evaluates at `j`
  rfl

end Pi

/-- Entrywise maps preserve a commuting square of functions. -/
theorem map_comm {ι κ R S : Type*} (H : Matrix κ ι R)
    {φ : R → S} {σ : R → R} {τ : S → S} (hc : ∀ x, φ (σ x) = τ (φ x)) :
    (H.map σ).map φ = (H.map φ).map τ :=
  Matrix.ext fun i j ↦ hc (H i j)

/-- Twisted intertwiners for a common coefficient map compose by matrix multiplication. -/
theorem map_mul_mul_eq_mul_mul_of_map_mul_eq {R G ι κ μ : Type*} [Semiring R]
    [FunLike G R R] [RingHomClass G R R]
    [Fintype ι] [Fintype κ] [Fintype μ] (σ : G)
    {A : Matrix ι ι R} {B : Matrix κ κ R} {C : Matrix μ μ R}
    {X : Matrix κ ι R} {Y : Matrix μ κ R}
    (h₁ : X.map σ * A = B * X) (h₂ : Y.map σ * B = C * Y) :
    (Y * X).map σ * A = C * (Y * X) := by
  rw [Matrix.map_mul, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

end Matrix

namespace TauCeti

/-- Flattening equivalence identifying families of rectangular matrices with functions on
`ι × m × n`. -/
def matrixTupleCoords (ι m n R : Type*) :
    (ι → Matrix m n R) ≃ (ι × m × n → R) where
  toFun X p := X p.1 p.2.1 p.2.2
  invFun v k a b := v (k, a, b)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem matrixTupleCoords_apply {ι m n R : Type*} (X : ι → Matrix m n R)
    (p : ι × m × n) : matrixTupleCoords ι m n R X p = X p.1 p.2.1 p.2.2 := (rfl)

@[simp] theorem matrixTupleCoords_symm_apply {ι m n R : Type*} (v : ι × m × n → R)
    (k : ι) (a : m) (b : n) : (matrixTupleCoords ι m n R).symm v k a b = v (k, a, b) := (rfl)

end TauCeti

namespace TauCeti

variable (S : Type*) [Semiring S] {V : Type*} [AddCommMonoid V] [Module S V]
  (ι κ : Type*)

/-- Linear equivalence between arrays indexed by pairs and matrices, with row index first.
The column-major convention is used by `Matrix.vecLinearEquiv`. -/
def curryMatrixLinearEquiv : (ι × κ → V) ≃ₗ[S] Matrix ι κ V :=
  (LinearEquiv.curry S _ _ _).trans (Matrix.ofLinearEquiv S)

/-- The forward map curries the array. -/
@[simp] theorem curryMatrixLinearEquiv_apply (x : ι × κ → V) :
    curryMatrixLinearEquiv S ι κ x = Matrix.of (Function.curry x) := by
  ext i j
  simp [curryMatrixLinearEquiv]

/-- The inverse map uncurries the entries. -/
@[simp] theorem curryMatrixLinearEquiv_symm_apply (X : Matrix ι κ V) :
    (curryMatrixLinearEquiv S ι κ).symm X = Function.uncurry X := by
  funext ⟨i, j⟩
  simp [curryMatrixLinearEquiv, Function.uncurry]

end TauCeti
