/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `matrixEquivTensor` is the whole content of `TauCeti.Algebra.matrixBaseChangeAlgEquiv` below,
-- whose statement also needs `Matrix`, the `⊗[R]` notation and the `S`-algebra structure on
-- `S ⊗[R] Matrix n n R`; this Mathlib file supplies all of them.
public import Mathlib.RingTheory.MatrixAlgebra
-- `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` is one of the four steps of
-- `TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`, and a compiled definition may not refer to a
-- privately imported one, hence the public import. It re-exports
-- `Mathlib.RingTheory.TensorProduct.Maps`, hence `Algebra.TensorProduct.congr`, used in the same
-- body, which is why that is not imported again here.
public import TauCeti.Algebra.TensorProduct.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Finrank
-- `AlgHom.fromBlocks`, the block-diagonal representation, appears in the statement of
-- `TauCeti.Algebra.matrixBaseChangeAlgEquiv_map_fromBlocks`.
public import TauCeti.Data.Matrix.Block
-- `Matrix.BlockTriangular` appears in the statement of
-- `TauCeti.Algebra.blockTriangular_matrixBaseChangeAlgEquiv_map`.
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Base change of a matrix algebra

Extending scalars along an algebra map `R → S` of commutative semirings turns matrices over `R`
into matrices over `S`, entrywise:
`TauCeti.Algebra.matrixBaseChangeAlgEquiv : S ⊗[R] Matrix n n R ≃ₐ[S] Matrix n n S`.

Mathlib's `matrixEquivTensor` is this isomorphism read as an `R`-algebra isomorphism; the content
here is that it is `S`-linear, which is the form base change is used in. Mathlib's Kronecker
version `Matrix.kroneckerTMulAlgEquiv` is the two-sided statement and does not specialize to this
one without reindexing.

Both directions are characterized on generators by the `simp` lemmas
`TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul` and
`TauCeti.Algebra.matrixBaseChangeAlgEquiv_symm_single`, so the definition need never be unfolded.
The isomorphism is natural in `S`: an `R`-algebra map `S → S'` acts on the matrices entrywise
(`TauCeti.Algebra.matrixBaseChangeAlgEquiv_rTensor`). Base change of the block-diagonal
representation `AlgHom.fromBlocks ρ₁ ρ₂` is block diagonal with the base changes of `ρ₁` and `ρ₂`
as blocks (`TauCeti.Algebra.matrixBaseChangeAlgEquiv_map_fromBlocks`), and base change of a
representation with block-triangular image is block triangular
(`TauCeti.Algebra.blockTriangular_matrixBaseChangeAlgEquiv_map`).

The same statement with an arbitrary, possibly noncommutative, coefficient algebra `A` in place of
`R` is `TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`:
`S ⊗[R] Matrix n n A ≃ₐ[S] Matrix n n (S ⊗[R] A)`. It is *not* a generalization of the first
equivalence, whose target `Matrix n n S` is `Matrix n n (S ⊗[R] R)` only up to
`Algebra.TensorProduct.rid`; and it is the first equivalence, applied to the scalar matrices, that
makes the second one go through.

The dimension calculation `TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix` recovers the square
dimension of a `K`-algebra from a matrix presentation after scalar extension. The extension algebra
may be any nontrivial commutative `K`-algebra; it need not be a field.

`AlgEquiv.baseChangeMatrix` extends a chosen matrix splitting along an algebra homomorphism
between coefficient algebras.
-/

public section

namespace TauCeti

open scoped TensorProduct

namespace Algebra

variable (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
  (n : Type*) [Fintype n] [DecidableEq n]

/-- **Extending scalars turns matrices over `R` into matrices over `S`**:
`S ⊗[R] Matrix n n R ≃ₐ[S] Matrix n n S`, entrywise.

Mathlib's `matrixEquivTensor` is this isomorphism read as an `R`-algebra isomorphism; the content
here is that it is `S`-linear. -/
def matrixBaseChangeAlgEquiv : S ⊗[R] Matrix n n R ≃ₐ[S] Matrix n n S :=
  AlgEquiv.ofCommutes (e := (matrixEquivTensor n R S).symm.toRingEquiv) fun s ↦ by
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
      Matrix.map_one]

@[simp]
theorem matrixBaseChangeAlgEquiv_tmul (s : S) (M : Matrix n n R) :
    matrixBaseChangeAlgEquiv R S n (s ⊗ₜ M) = s • M.map (algebraMap R S) := by
  simp [matrixBaseChangeAlgEquiv]

@[simp]
theorem matrixBaseChangeAlgEquiv_symm_single (i j : n) (x : S) :
    (matrixBaseChangeAlgEquiv R S n).symm (Matrix.single i j x) = x ⊗ₜ Matrix.single i j 1 := by
  simp [matrixBaseChangeAlgEquiv]

variable {R S n} in
/-- Extending scalars to matrices is natural in the commutative algebra: for an `R`-algebra map
`φ : S → S'`, applying `φ` to the scalar factor of `S ⊗[R] Matrix n n R` applies it to the
entries of the corresponding matrix over `S`. -/
@[simp]
theorem matrixBaseChangeAlgEquiv_rTensor {S' : Type*} [CommSemiring S'] [Algebra R S']
    (φ : S →ₐ[R] S') (x : S ⊗[R] Matrix n n R) :
    matrixBaseChangeAlgEquiv R S' n (φ.toLinearMap.rTensor _ x) =
      (matrixBaseChangeAlgEquiv R S n x).map φ := by
  induction x using TensorProduct.inductionOn with
  | tmul s M => ext i j; simp
  | add x y hx hy => simp [hx, hy, Matrix.map_add]

variable {R} in
/-- **Scalar extension commutes with block sums**: after extending scalars to `S`, the
block-diagonal representation `AlgHom.fromBlocks ρ₁ ρ₂` is block diagonal, with the scalar
extensions of `ρ₁` and `ρ₂` as its blocks. -/
@[simp]
theorem matrixBaseChangeAlgEquiv_map_fromBlocks {A : Type*} [Semiring A] [Algebra R A]
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (ρ₁ : A →ₐ[R] Matrix n₁ n₁ R) (ρ₂ : A →ₐ[R] Matrix n₂ n₂ R) (x : S ⊗[R] A) :
    matrixBaseChangeAlgEquiv R S (n₁ ⊕ n₂)
        (Algebra.TensorProduct.map (AlgHom.id R S) (ρ₁.fromBlocks ρ₂) x) =
      Matrix.fromBlocks
        (matrixBaseChangeAlgEquiv R S n₁ (Algebra.TensorProduct.map (AlgHom.id R S) ρ₁ x)) 0 0
        (matrixBaseChangeAlgEquiv R S n₂ (Algebra.TensorProduct.map (AlgHom.id R S) ρ₂ x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s r => simp [Matrix.fromBlocks_map, Matrix.fromBlocks_smul]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.fromBlocks_add, add_zero]

variable {R S n} in
/-- **Scalar extension preserves block-triangular image**: if every matrix `ρ a` is block
triangular for `b : n → α`, then so is every matrix of the extension of `ρ` to `S`. Upper
triangular image is the case `b = id`. -/
theorem blockTriangular_matrixBaseChangeAlgEquiv_map {A : Type*} [Semiring A] [Algebra R A]
    {α : Type*} [LT α] {b : n → α} (ρ : A →ₐ[R] Matrix n n R) (hρ : ∀ a, (ρ a).BlockTriangular b)
    (x : S ⊗[R] A) :
    (matrixBaseChangeAlgEquiv R S n
      (Algebra.TensorProduct.map (AlgHom.id R S) ρ x)).BlockTriangular b := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    intro i j hij
    simp [hρ a hij]
  | add x y hx hy => simpa using hx.add hy

variable (A : Type*) [Semiring A] [Algebra R A]

/-- **Base change commutes with forming a matrix algebra**:
`S ⊗[R] Matrix n n A ≃ₐ[S] Matrix n n (S ⊗[R] A)`, entrywise, for an arbitrary and possibly
noncommutative coefficient algebra `A`.

The four steps are Mathlib's `matrixEquivTensor`, splitting off the scalar matrices as
`Matrix n n A ≃ₐ[R] A ⊗[R] Matrix n n R`; the distributivity
`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` of base change over `⊗`;
`TauCeti.Algebra.matrixBaseChangeAlgEquiv` on the scalar factor; and `matrixEquivTensor` again,
backwards, over `S`. -/
def matrixCoeffBaseChangeAlgEquiv : S ⊗[R] Matrix n n A ≃ₐ[S] Matrix n n (S ⊗[R] A) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S)) (matrixEquivTensor n R A)).trans
    ((TensorProduct.baseChangeTensorAlgEquiv R S A (Matrix n n R)).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S ⊗[R] A))
          (matrixBaseChangeAlgEquiv R S n)).trans
        (matrixEquivTensor n S (S ⊗[R] A)).symm))

@[simp]
theorem matrixCoeffBaseChangeAlgEquiv_tmul_apply (s : S) (M : Matrix n n A) (i j : n) :
    matrixCoeffBaseChangeAlgEquiv R S n A (s ⊗ₜ M) i j = s ⊗ₜ[R] M i j := by
  classical
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hM hN => simp [TensorProduct.tmul_add, hM, hN]
  | h_std_basis p q a =>
    simp [matrixCoeffBaseChangeAlgEquiv, Matrix.single_apply, apply_ite (s ⊗ₜ[R] ·)]

@[simp]
theorem matrixCoeffBaseChangeAlgEquiv_symm_single (i j : n) (s : S) (a : A) :
    (matrixCoeffBaseChangeAlgEquiv R S n A).symm (Matrix.single i j (s ⊗ₜ a)) =
      s ⊗ₜ Matrix.single i j a :=
  (matrixCoeffBaseChangeAlgEquiv R S n A).symm_apply_eq.mpr <| by
    ext p q
    simp [Matrix.single_apply, apply_ite (s ⊗ₜ[R] ·)]

/-- If scalar extension of a `K`-algebra to a nontrivial commutative `K`-algebra `L` is an
`n × n` matrix algebra over `L`, then its dimension over `K` is `n ^ 2`.

Neither finite-dimensionality of `A` nor a field structure on `L` needs to be assumed. -/
theorem finrank_eq_sq_of_algEquiv_matrix (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] (L : Type*) [CommRing L] [Nontrivial L] [Algebra K L]
    {n : ℕ} (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    Module.finrank K A = n ^ 2 := by
  rw [← Module.finrank_baseChange (R := L) (S := K) (M' := A), e.toLinearEquiv.finrank_eq]
  simp [Module.finrank_matrix, sq]

end Algebra

end TauCeti

open scoped TensorProduct

namespace AlgEquiv

variable {A B S T R n : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring S]
  [CommSemiring T] [Semiring R] [Algebra A B] [Algebra A S] [Algebra A T] [Algebra A R]
  [Fintype n] [DecidableEq n]

/-- Extend a matrix splitting over `B` along the coefficient homomorphism `f : B →ₐ[A] S`. -/
def baseChangeMatrix (e : B ⊗[A] R ≃ₐ[B] Matrix n n B) (f : B →ₐ[A] S) :
    S ⊗[A] R ≃ₐ[S] Matrix n n S :=
  let : Algebra B S := f.toAlgebra
  let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv A B R S).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      (TauCeti.Algebra.matrixBaseChangeAlgEquiv B S n))

/-- On a pure tensor, the extended splitting maps the entries along `f` and scales the matrix
by the coefficient of the tensor. -/
@[simp]
theorem baseChangeMatrix_tmul (e : B ⊗[A] R ≃ₐ[B] Matrix n n B)
    (f : B →ₐ[A] S) (s : S) (x : R) :
    e.baseChangeMatrix f (s ⊗ₜ x) = s • (e (1 ⊗ₜ x)).map f := by
  unfold baseChangeMatrix
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_tmul]
  simp [RingHom.algebraMap_toAlgebra]

/-- Mapping the entries of an extended splitting agrees with extending along the composite
coefficient homomorphism. -/
theorem map_baseChangeMatrix_apply (e : B ⊗[A] R ≃ₐ[B] Matrix n n B)
    (f : B →ₐ[A] S) (g : S →ₐ[A] T) (x : S ⊗[A] R) :
    (e.baseChangeMatrix f x).map g = e.baseChangeMatrix (g.comp f) (g.toLinearMap.rTensor R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    ext i j
    simp [Matrix.smul_apply, smul_eq_mul]
  | add x y hx hy => simp [Matrix.map_add, hx, hy]

/-- Extending a matrix splitting along the identity leaves the splitting unchanged. -/
@[simp]
theorem baseChangeMatrix_id (e : B ⊗[A] R ≃ₐ[B] Matrix n n B) :
    e.baseChangeMatrix (AlgHom.id A B) = e := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.toLinearMap_injective
  ext b x
  simp

/-- Extending a matrix splitting twice agrees with extending along the composite. -/
@[simp]
theorem baseChangeMatrix_comp (e : B ⊗[A] R ≃ₐ[B] Matrix n n B)
    (f : B →ₐ[A] S) (g : S →ₐ[A] T) :
    (e.baseChangeMatrix f).baseChangeMatrix g = e.baseChangeMatrix (g.comp f) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.toLinearMap_injective
  ext t x
  simp

end AlgEquiv
