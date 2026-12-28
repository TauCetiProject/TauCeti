/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
-- `Matrix.comp` and `Module.Basis.piEquivFun` occur in the statement of
-- `Algebra.comp_map_leftMulMatrix_mulVec_piEquivFun`.
public import Mathlib.Data.Matrix.Composition
public import TauCeti.LinearAlgebra.Basis.Pi
-- `Module.End`, `Matrix` and `algEquivMatrix` occur in the statement and the body below; this is
-- also the Mathlib file that `algEquivMatrix` itself lives in.
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Module.Free`, `Module.Finite` and `Module.finrank` occur in the statement, and
-- `Module.finBasisOfFinrankEq`, which this import defines, in the body.
public import Mathlib.LinearAlgebra.Dimension.Free
-- `LinearMap.det` occurs in the statement of `TauCeti.Algebra.det_endAlgEquivMatrix`.
public import Mathlib.LinearAlgebra.Determinant
-- `Function.Exact` occurs in `Function.Exact.toMatrix_mulVecLin`.
public import Mathlib.Algebra.Exact.Basic
-- `Module.End.eigenspace` occurs in the split-quadratic dimension and trace lemmas below.
public import Mathlib.LinearAlgebra.Eigenspace.Basic

public import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Matrix.StdBasis
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Matrix realizations of endomorphisms and their action on a basis

Mathlib's `algEquivMatrix` turns `Module.End R M` into matrices indexed by the index type of a
chosen basis of `M`. This file records the form of it that is wanted when `M` is finite free of
known *rank* but no particular basis is: for `Module.finrank R M = n`, an isomorphism

`Module.End R M ≃ₐ[R] Matrix (Fin n) (Fin n) R`.

In the other direction it records how a matrix unit acts on the basis it is read in, which is the
computation every matrix model of a Lie algebra performs on its root vectors.

## Main results

* `Function.ExtendByZero.toMatrix_linearMap`: the matrix of extension by zero is given by the
  columns of the identity selected by the embedding.
* `TauCeti.Algebra.endAlgEquivMatrix` uses `Module.finBasisOfFinrankEq` to identify
  `Module.End R M` with `Matrix (Fin n) (Fin n) R` as `R`-algebras.
* `TauCeti.Algebra.endAlgEquivMatrix_apply`: its evaluation as `LinearMap.toMatrix` in that basis.
* `TauCeti.Algebra.det_endAlgEquivMatrix`: its matrices compute determinants of endomorphisms.
* `Module.Basis.endMatrix` represents the endomorphism basis `b.end` by matrices.
* `Module.Basis.toLinAlgEquiv_single_apply_basis`: the endomorphism of a matrix unit sends a basis
  vector to a single coordinate.
* `TauCeti.matrixGeneralLinearEquiv`: matrix `GL` and the linear automorphisms of coordinate
  vectors are equivalent over a commutative semiring; the abbreviation
  `TauCeti.matrixLinearEquiv` lands in `(n → R) ≃ₗ[R] (n → R)`, and evaluates through
  `TauCeti.matrixGeneralLinearEquiv_apply`.
* `Module.Basis.matrixLinearEquiv`: the same identification for a module with a finite basis; in
  coordinates a matrix acts by multiplication (`Module.Basis.matrixLinearEquiv_equivFun_symm`).
* `LinearMap.toMatrixAlgEquiv_eq_toMatrix`: the algebra equivalence of a basis is the matrix in
  that basis on both sides.
* `LinearMap.toMatrix'_pow`: the matrix of a power of an endomorphism of `n → R` is the power of
  its matrix.
* `Module.Basis.toMatrixAlgEquiv_eq_single_of_apply_basis`: an endomorphism with one matrix-unit
  coordinate action has the corresponding single-entry matrix.
* `LinearMap.toMatrix_eq_fromBlocks_iff`: for bases indexed by sums, a linear map has a given
  block matrix exactly when its values on the two halves of the source basis are given by the
  columns of the blocks.
* `LinearMap.vecMul_toMatrixRight'` and `LinearMap.isIdempotentElem_toMatrixRight'_iff`: over a
  possibly noncommutative semiring, linear maps of coordinate vectors are matrices acting on row
  vectors, and idempotent endomorphisms correspond to idempotent matrices.
* `LinearMap.of_apply_single_mulVec`: over a possibly noncommutative semiring, right-linear maps of
  coordinate vectors are matrices acting on column vectors.
* `TauCeti.matrixLinearEquivOp`: over a possibly noncommutative semiring, matrix `GL` is the group
  of right-linear automorphisms of coordinate vectors, a matrix acting on column vectors;
  `TauCeti.matrixLinearEquivOp_apply`, `TauCeti.symm_matrixLinearEquivOp_apply` and
  `TauCeti.coe_matrixLinearEquivOp_symm_apply` evaluate it, the inverse automorphism and the
  inverse equivalence.
* `LinearMap.isIdempotentElem_toMatrixRight'_comp` and
  `LinearMap.exists_toMatrixRight'_comp_eq_fromBlocks`: a direct summand of `m → R` is presented
  by an idempotent matrix, and a split short exact sequence of such summands presents its middle
  term by the block-diagonal sum of the idempotent matrices of its outer terms.
* `LinearMap.apply_eq_sum_apply_single_one_mul`: over a possibly noncommutative semiring, maps of
  free right modules of coordinate vectors are matrices acting on column vectors.
* `LinearMap.sum_apply_single_one_mul_apply`: its companion over a commutative semiring, for
  `R`-linear maps of coordinate vectors; `LinearEquiv.sum_symm_apply_single_one_mul_apply`
  recovers `y` from `e y` through the matrix of `e⁻¹`.
* `LinearMap.toMatrix_mulVec_eq_repr`: the coordinate vector of `φ (∑ j, x j • v j)` is the
  matrix of `φ` applied to `x`.
* `LinearMap.sum_toMatrix_mulVec_smul`: the vector whose coordinates are the matrix of `φ` applied
  to `x` is `φ (∑ j, x j • v j)`.
* `LinearMap.toLin'_toMatrix_comp_equivFun`, `LinearMap.equivFun_symm_comp_toLin'_toMatrix`, and
  `Function.Exact.toMatrix_mulVecLin`: the coordinate equivalences of two bases intertwine a linear
  map with its matrix, and transport exactness to the matrix map.
* `LinearMap.isUnit_toMatrix_iff_bijective`, `LinearMap.isUnit_det_toMatrix_iff_bijective`,
  `Matrix.toLin_bijective_iff`, and `Matrix.toLin_bijective_iff_isUnit_det`: for bases of two
  modules indexed by the same finite type, the representing matrix (and, over a commutative ring,
  its determinant) is a unit if and only if the linear map is bijective.
* `Matrix.mulVecLin_comp_mulVecLin_eq_iff`, `Matrix.mulVecLin_pow_comp_mulVecLin_eq_smul_iff`,
  `Matrix.mulVecLin_sub_smul_one_mul_eq_zero`,
  `Matrix.finrank_eigenspace_mulVecLin_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero`,
  and `Matrix.trace_eq_of_sub_smul_one_mul_eq_zero`: the matrix equations `M J = K A`,
  `M ^ k J = ε K`, and `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` transport to the corresponding
  linear maps, and over a field when `ρ₁ ≠ ρ₂` the eigenspace dimensions add up to `card n` and
  the trace is the weighted sum of those dimensions.
* `Matrix.toLin_apply_fin_two`: for bases indexed by `Fin 2`, the linear map of a matrix acts on
  coordinates by the matrix.
* `LinearEquiv.map_toMatrix_mul_map_toMatrix_symm`: even after applying a ring homomorphism to
  their entries, the matrix of a linear equivalence is a left inverse of the matrix of its inverse;
  applying the lemma to `T.symm` gives the product in the other order.
* `Matrix.linearIndependent_row_one`: over any semiring, the rows of an identity matrix are
  linearly independent.
* `Matrix.mulVecBilin_mul` and `IsIdempotentElem.mulVecBilin`: over a possibly noncommutative
  semiring, the action of matrices on column vectors is multiplicative, so idempotent matrices act
  by idempotent endomorphisms.
* `Algebra.toLin_leftMulMatrix`: the linear map of the left multiplication matrix of `x` is left
  multiplication by `x`.
* `Algebra.leftMulMatrix_algebraMap`: the left multiplication matrix of an element of the base ring
  is the corresponding scalar matrix.
* `Algebra.comp_map_leftMulMatrix_mulVec_piEquivFun`: over an algebra with a basis `b`, the
  coordinates in `b` of `u *ᵥ w` are those of `w` multiplied by the block matrix
  `Matrix.comp _ _ _ _ R (u.map (Algebra.leftMulMatrix b))`.
* `Module.Basis.equivFun_list_prod_smul`: the coordinates of a product of linear automorphisms
  applied to a vector are the product of their matrices applied to its coordinates.

The first is used to turn the Azumaya isomorphism of a finite-dimensional central simple algebra
into a matrix algebra in `TauCeti/Algebra/CentralSimple/Opposite.lean`.
-/

public section

namespace Function.ExtendByZero

/-- The basis matrix for extension by zero along an embedding consists of the
corresponding columns of the identity. -/
theorem toMatrix_linearMap {ι κ S : Type*} [CommSemiring S]
    [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (Function.ExtendByZero.linearMap S S e) =
      (1 : Matrix κ κ S).submatrix id e := by
  ext q p
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Function.ExtendByZero.linearMap_single S e.injective]
  simp [Pi.single_apply, Matrix.one_apply]

end Function.ExtendByZero


namespace TauCeti

/-- The matrix general linear group is the group of linear automorphisms of coordinate vectors
over a commutative semiring. Mathlib's `Matrix.GeneralLinearGroup.toLin` requires a commutative
ring. -/
def matrixGeneralLinearEquiv {R : Type*} [CommSemiring R] {n : Type*} [Fintype n]
    [DecidableEq n] :
    Matrix.GeneralLinearGroup n R ≃* LinearMap.GeneralLinearGroup R (n → R) :=
  Units.mapEquiv Matrix.toLinAlgEquiv'.toMulEquiv

/-- A general linear matrix acts on coordinate vectors by matrix-vector multiplication. -/
@[simp]
theorem matrixGeneralLinearEquiv_apply {R : Type*} [CommSemiring R] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix.GeneralLinearGroup n R) (v : n → R) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R)
      (matrixGeneralLinearEquiv A)) v = Matrix.mulVec (A : Matrix n n R) v := by
  rw [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    matrixGeneralLinearEquiv, Units.coe_mapEquiv]
  exact Matrix.toLinAlgEquiv'_apply _ _

/-- Invertible matrices are the linear automorphisms of coordinate vectors, a matrix acting by
multiplication of column vectors: `TauCeti.matrixGeneralLinearEquiv` followed by Mathlib's
identification of `LinearMap.GeneralLinearGroup` with linear automorphisms. -/
noncomputable abbrev matrixLinearEquiv {R : Type*} [CommSemiring R] {n : Type*} [Fintype n]
    [DecidableEq n] : Matrix.GeneralLinearGroup n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
  matrixGeneralLinearEquiv.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R))

end TauCeti

namespace Module.Basis

section

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The basis of matrices obtained by representing the endomorphisms in `b.end` as matrices
in the standard coordinates. -/
noncomputable def endMatrix (b : Module.Basis κ R (ι → R)) :
    Module.Basis (κ × κ) R (Matrix ι ι R) :=
  b.end.map Matrix.toLin'.symm

/-- The matrix at index `a` represents the corresponding endomorphism in `b.end`. -/
theorem endMatrix_apply (b : Module.Basis κ R (ι → R)) (a : κ × κ) :
    b.endMatrix a = Matrix.toLin'.symm (b.end a) := by
  rw [endMatrix, Module.Basis.map_apply]

/-- The coordinates of a matrix in `b.endMatrix` are the entries of its matrix in `b`. -/
@[simp] theorem endMatrix_repr_apply (b : Module.Basis κ R (ι → R))
    (M : Matrix ι ι R) (i j : κ) :
    b.endMatrix.repr M (i, j) = LinearMap.toMatrix b b M.mulVecLin i j := by
  simp only [endMatrix, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Matrix.toLin'_apply', Module.Basis.end_repr_apply, Matrix.stdBasis_repr_apply]

/-- In `b`-coordinates, the endomorphism at index `(i, j)` has matrix `Matrix.single i j 1`. -/
@[simp] theorem toMatrix_mulVecLin_endMatrix (b : Module.Basis κ R (ι → R)) (i j : κ) :
    LinearMap.toMatrix b b (b.endMatrix (i, j)).mulVecLin = Matrix.single i j 1 := by
  rw [endMatrix_apply, ← Matrix.toLin'_apply', LinearEquiv.apply_symm_apply,
    Module.Basis.end_apply, LinearMap.toMatrix_toLin, Matrix.stdBasis_eq_single]

end

/-- A finite basis identifies invertible matrices with linear automorphisms of its module. -/
noncomputable def matrixLinearEquiv {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) :
    Matrix.GeneralLinearGroup ι R ≃* (M ≃ₗ[R] M) :=
  (Units.mapEquiv (Matrix.toLinAlgEquiv b).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R M)

/-- The linear automorphism defined by an invertible matrix acts by its basis linear map. -/
@[simp] theorem matrixLinearEquiv_apply {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (g : Matrix.GeneralLinearGroup ι R) (x : M) :
    matrixLinearEquiv b g x = Matrix.toLin b b g.val x := by
  rfl

/-- **A matrix acts on coordinates by multiplication**: the automorphism attached to `g` sends the
vector with coordinates `x` to the vector with coordinates `g *ᵥ x`. -/
theorem matrixLinearEquiv_equivFun_symm {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (g : Matrix.GeneralLinearGroup ι R) (x : ι → R) :
    b.matrixLinearEquiv g (b.equivFun.symm x) = b.equivFun.symm (g.val.mulVec x) := by
  rw [matrixLinearEquiv_apply, Matrix.toLin_apply, ← equivFun_apply,
    LinearEquiv.apply_symm_apply, equivFun_symm_apply]

/-- The basis construction on the standard coordinate basis is the coordinate equivalence. -/
@[simp] theorem matrixLinearEquiv_basisFun (R ι : Type*) [CommSemiring R] [Fintype ι]
    [DecidableEq ι] : (Pi.basisFun R ι).matrixLinearEquiv = TauCeti.matrixLinearEquiv := by
  ext g v i
  rw [matrixLinearEquiv_apply, Matrix.toLin_eq_toLin']
  exact congrFun (TauCeti.matrixGeneralLinearEquiv_apply g v).symm i

/-- Reading this linear automorphism in the same basis recovers the original matrix. -/
@[simp] theorem toMatrix_matrixLinearEquiv {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (g : Matrix.GeneralLinearGroup ι R) :
    LinearMap.toMatrix b b (matrixLinearEquiv b g).toLinearMap = g.val := by
  exact LinearMap.toMatrix_toLin b b g.val

/-- The inverse sends a linear automorphism to its matrix in the chosen basis. -/
@[simp] theorem coe_matrixLinearEquiv_symm_apply {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (e : M ≃ₗ[R] M) :
    ((b.matrixLinearEquiv.symm e : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R) =
      LinearMap.toMatrix b b e.toLinearMap := by
  rw [← b.toMatrix_matrixLinearEquiv, MulEquiv.apply_symm_apply]

/-- **A matrix unit acts on a basis by a single coordinate.** The endomorphism attached to
`Matrix.single p q v` sends the basis vector indexed by the column `q` to `v • bas p`, and every
other basis vector to `0`. -/
theorem toLinAlgEquiv_single_apply_basis {R : Type*} [CommSemiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] {n : Type*} [Fintype n] [DecidableEq n]
    (bas : Module.Basis n R M) (p q : n) (v : R) (c : n) :
    Matrix.toLinAlgEquiv bas (Matrix.single p q v) (bas c) =
      (if q = c then v else 0) • bas p := by
  rw [Matrix.toLinAlgEquiv_self]
  simp [Matrix.single_apply, ite_and, ite_smul]

/-- **An endomorphism with a matrix-unit action has a single-entry matrix.** If an endomorphism
sends the basis vector indexed by `q` to `v • bas p` and every other basis vector to zero, its
matrix in `bas` is `Matrix.single p q v`. -/
theorem toMatrixAlgEquiv_eq_single_of_apply_basis {R : Type*} [CommSemiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] {n : Type*} [Fintype n] [DecidableEq n]
    (bas : Module.Basis n R M) (f : Module.End R M) (p q : n) (v : R)
    (h : ∀ c, f (bas c) = (if q = c then v else 0) • bas p) :
    LinearMap.toMatrixAlgEquiv bas f = Matrix.single p q v := by
  apply (Matrix.toLinAlgEquiv bas).injective
  rw [Matrix.toLinAlgEquiv_toMatrixAlgEquiv]
  apply bas.ext
  intro c
  rw [toLinAlgEquiv_single_apply_basis]
  exact h c

open Matrix in
/-- **Coordinates of a product of linear automorphisms.** In a basis `b`, the coordinates of
`(∏ G a) • x` are the ordered product of the matrices of the `G a` applied to the coordinates of
`x`. -/
theorem equivFun_list_prod_smul {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] {n α : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n R M) (l : List α)
    (G : α → LinearMap.GeneralLinearGroup R M) (x : M) :
    b.equivFun ((l.map G).prod • x) =
      (l.map fun a ↦ LinearMap.toMatrixAlgEquiv b (G a : Module.End R M)).prod *ᵥ
        b.equivFun x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, List.map_cons, List.prod_cons,
      ← mulVec_mulVec, ← ih, Units.smul_def, Module.End.smul_def]
    exact (LinearMap.toMatrix_mulVec_repr b b _ _).symm

/-- The matrix of the linear equivalence `b.equiv c e`, which matches the bases `b` and `c` along
`e`, is the permutation matrix of `e`. Mathlib's `LinearMap.toMatrix_basis_equiv` is the case
`e = Equiv.refl _`. -/
theorem toMatrix_basis_equiv_eq_toMatrix_toPEquiv_symm {R M N ι κ : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι]
    [Finite κ] (b : Module.Basis ι R M) (c : Module.Basis κ R N) (e : ι ≃ κ) :
    LinearMap.toMatrix b c (b.equiv c e).toLinearMap = e.symm.toPEquiv.toMatrix := by
  classical
  apply Matrix.transpose_injective
  funext j
  simp only [LinearMap.toMatrix_transpose_apply, LinearEquiv.coe_toLinearMap,
    Basis.equiv_apply, Basis.repr_self, Finsupp.coe_single,
    PEquiv.transpose_toMatrix_toPEquiv_apply, Equiv.symm_symm]

end Module.Basis

namespace LinearMap

variable {R : Type*} [Semiring R] {m n : Type*} [Fintype m] [DecidableEq m]

/-- Multiplying a row vector by the matrix `f.toMatrixRight'` applies the linear map `f`. -/
@[simp]
theorem vecMul_toMatrixRight' (f : (m → R) →ₗ[R] n → R) (v : m → R) :
    Matrix.vecMul v f.toMatrixRight' = f v := by
  rw [← Matrix.toLinearMapRight'_apply, LinearEquiv.symm_apply_apply]

/-- **A right-linear map of coordinate vectors is a matrix acting on column vectors.** Over a
possibly noncommutative semiring, an `Rᵐᵒᵖ`-linear map `f : (m → R) → (n → R)` (one commuting with
right scalar multiplication) is `Matrix.mulVec` by the matrix whose `j`-th column is the image
`f eⱼ` of the `j`-th standard basis vector. -/
@[simp]
theorem of_apply_single_mulVec (f : (m → R) →ₗ[Rᵐᵒᵖ] n → R) (v : m → R) :
    Matrix.mulVec (Matrix.of fun i j ↦ f (Pi.single j 1) i) v = f v := by
  -- Both sides are `Rᵐᵒᵖ`-linear in `v`, and they agree on the `eⱼ`.
  have h : Matrix.mulVecBilin R Rᵐᵒᵖ (Matrix.of fun i j ↦ f (Pi.single j 1) i) = f :=
    LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring_op <| by
      ext i
      simp
  exact LinearMap.congr_fun h v

/-- The matrix of an endomorphism of `m → R`, acting on row vectors, is idempotent exactly when
the endomorphism is. -/
theorem isIdempotentElem_toMatrixRight'_iff (f : Module.End R (m → R)) :
    IsIdempotentElem f.toMatrixRight' ↔ IsIdempotentElem f := by
  rw [IsIdempotentElem, IsIdempotentElem, ← toMatrixRight'_comp, Module.End.mul_eq_comp]
  exact toMatrixRight'.injective.eq_iff

/-- A direct summand `s ∘ i = id` of `m → R` is the image of the idempotent matrix of `i ∘ s`,
acting on row vectors. -/
theorem isIdempotentElem_toMatrixRight'_comp {P : Type*} [AddCommMonoid P] [Module R P]
    {s : (m → R) →ₗ[R] P} {i : P →ₗ[R] m → R} (h : s ∘ₗ i = LinearMap.id) :
    IsIdempotentElem (i ∘ₗ s).toMatrixRight' :=
  (isIdempotentElem_toMatrixRight'_iff _).2 <|
    LinearMap.ext fun x ↦ congrArg i (LinearMap.congr_fun h (s x))

/-- A split short exact sequence `X₁ → X₂ → X₃` whose outer terms are direct summands of `m → R`
and `n → R` presents its middle term as a direct summand of `m ⊕ n → R`, whose idempotent matrix
is the block-diagonal sum of the idempotent matrices of the outer terms. -/
theorem exists_toMatrixRight'_comp_eq_fromBlocks [Fintype n] [DecidableEq n]
    {X₁ X₂ X₃ : Type*} [AddCommMonoid X₁] [Module R X₁] [AddCommMonoid X₂] [Module R X₂]
    [AddCommMonoid X₃] [Module R X₃]
    {f : X₁ →ₗ[R] X₂} {g : X₂ →ₗ[R] X₃} {r : X₂ →ₗ[R] X₁} {σ : X₃ →ₗ[R] X₂}
    (hfr : r ∘ₗ f = LinearMap.id) (hσg : g ∘ₗ σ = LinearMap.id)
    (hid : f ∘ₗ r + σ ∘ₗ g = LinearMap.id) (hfg : g ∘ₗ f = 0) (hσr : r ∘ₗ σ = 0)
    {s₁ : (m → R) →ₗ[R] X₁} {i₁ : X₁ →ₗ[R] m → R} (h₁ : s₁ ∘ₗ i₁ = LinearMap.id)
    {s₃ : (n → R) →ₗ[R] X₃} {i₃ : X₃ →ₗ[R] n → R} (h₃ : s₃ ∘ₗ i₃ = LinearMap.id) :
    ∃ (s₂ : (m ⊕ n → R) →ₗ[R] X₂) (i₂ : X₂ →ₗ[R] m ⊕ n → R), s₂ ∘ₗ i₂ = LinearMap.id ∧
      (i₂ ∘ₗ s₂).toMatrixRight' =
        Matrix.fromBlocks (i₁ ∘ₗ s₁).toMatrixRight' 0 0 (i₃ ∘ₗ s₃).toMatrixRight' := by
  have hrf (x : X₁) : r (f x) = x := LinearMap.congr_fun hfr x
  have hgσ (x : X₃) : g (σ x) = x := LinearMap.congr_fun hσg x
  have hgf (x : X₁) : g (f x) = 0 := LinearMap.congr_fun hfg x
  have hrσ (x : X₃) : r (σ x) = 0 := LinearMap.congr_fun hσr x
  have hs₁ (x : X₁) : s₁ (i₁ x) = x := LinearMap.congr_fun h₁ x
  have hs₃ (x : X₃) : s₃ (i₃ x) = x := LinearMap.congr_fun h₃ x
  let e := LinearEquiv.sumArrowLequivProdArrow m n R R
  have hl (u : m → R) (v : n → R) : LinearMap.funLeft R R Sum.inl (e.symm (u, v)) = u :=
    funext fun _ ↦ by simp [e, LinearMap.funLeft_apply]
  have hr (u : m → R) (v : n → R) : LinearMap.funLeft R R Sum.inr (e.symm (u, v)) = v :=
    funext fun _ ↦ by simp [e, LinearMap.funLeft_apply]
  have hl' (x : m ⊕ n → R) : LinearMap.funLeft R R Sum.inl x = x ∘ Sum.inl := (rfl)
  have hr' (x : m ⊕ n → R) : LinearMap.funLeft R R Sum.inr x = x ∘ Sum.inr := (rfl)
  refine ⟨f ∘ₗ s₁ ∘ₗ LinearMap.funLeft R R Sum.inl + σ ∘ₗ s₃ ∘ₗ LinearMap.funLeft R R Sum.inr,
    e.symm.toLinearMap ∘ₗ (i₁ ∘ₗ r).prod (i₃ ∘ₗ g), ?_, ?_⟩
  · refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun hid x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
    simpa [hl, hr, hs₁, hs₃] using hx
  · apply Matrix.toLinearMapRight'.injective
    refine LinearMap.ext fun x ↦ funext fun q ↦ ?_
    rcases q with b | d <;>
      simp [e, Matrix.vecMul_fromBlocks, hl', hr', hrf, hgσ, hgf, hrσ]

/-- A linear map of coordinate vectors over `Rᵐᵒᵖ`, that is, a map of free right `R`-modules,
is left multiplication of column vectors by the matrix with entries `f (Pi.single j 1) i`. -/
theorem apply_eq_sum_apply_single_one_mul (f : (m → R) →ₗ[Rᵐᵒᵖ] n → R) (x : m → R) (i : n) :
    f x i = ∑ j, f (Pi.single j 1) i * x j := by
  have hx : x = ∑ j, MulOpposite.op (x j) • (Pi.single j 1 : m → R) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, Finset.sum_apply]

end LinearMap

namespace TauCeti

open Matrix

variable {R : Type*} [Semiring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertible matrices are the right-linear automorphisms of coordinate vectors.** Over a
possibly noncommutative semiring, an invertible matrix `u` acts on the column vectors `n → R` by
`v ↦ u v`, which commutes with right scalar multiplication, and every `Rᵐᵒᵖ`-linear automorphism `e`
of `n → R` is the action of the matrix whose `j`-th column is `e eⱼ`. Over a commutative semiring,
`TauCeti.matrixLinearEquiv` is the `R`-linear form. -/
def matrixLinearEquivOp : GL n R ≃* ((n → R) ≃ₗ[Rᵐᵒᵖ] (n → R)) where
  toFun u :=
    { mulVecBilin R Rᵐᵒᵖ (u : Matrix n n R) with
      invFun v := ((u⁻¹ : GL n R) : Matrix n n R) *ᵥ v
      left_inv v := by simp [mulVec_mulVec]
      right_inv v := by simp [mulVec_mulVec] }
  invFun e :=
    { val := .of fun i j ↦ e.toLinearMap (Pi.single j 1) i
      inv := .of fun i j ↦ e.symm.toLinearMap (Pi.single j 1) i
      val_inv := ext_of_mulVec_single fun j ↦ by
        rw [← mulVec_mulVec, LinearMap.of_apply_single_mulVec, LinearMap.of_apply_single_mulVec,
          one_mulVec]
        simp
      inv_val := ext_of_mulVec_single fun j ↦ by
        rw [← mulVec_mulVec, LinearMap.of_apply_single_mulVec, LinearMap.of_apply_single_mulVec,
          one_mulVec]
        simp }
  left_inv u := by
    ext i j
    simp
  right_inv e := LinearEquiv.ext e.toLinearMap.of_apply_single_mulVec
  map_mul' u v := LinearEquiv.ext fun w ↦ (mulVec_mulVec w _ _).symm

/-- An invertible matrix acts on column vectors by matrix-vector multiplication. -/
@[simp]
theorem matrixLinearEquivOp_apply (u : GL n R) (v : n → R) :
    matrixLinearEquivOp u v = (u : Matrix n n R) *ᵥ v :=
  (rfl)

/-- The inverse of the action of an invertible matrix `u` is the action of `u⁻¹`. -/
@[simp]
theorem symm_matrixLinearEquivOp_apply (u : GL n R) (v : n → R) :
    (matrixLinearEquivOp u).symm v = ((u⁻¹ : GL n R) : Matrix n n R) *ᵥ v :=
  (rfl)

/-- The `j`-th column of the matrix of a right-linear automorphism `e` of `n → R` is `e eⱼ`. -/
@[simp]
theorem coe_matrixLinearEquivOp_symm_apply (e : (n → R) ≃ₗ[Rᵐᵒᵖ] (n → R)) (i j : n) :
    (matrixLinearEquivOp.symm e : Matrix n n R) i j = e (Pi.single j 1) i :=
  (rfl)

end TauCeti

namespace LinearMap

open Matrix

/-- The algebra equivalence `LinearMap.toMatrixAlgEquiv` of a basis is the matrix of an
endomorphism in that basis on both sides. -/
theorem toMatrixAlgEquiv_eq_toMatrix {R M n : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype n] [DecidableEq n] (b : Module.Basis n R M) (f : M →ₗ[R] M) :
    toMatrixAlgEquiv b f = toMatrix b b f :=
  rfl

/-- The matrix of the power `f ^ k` of an endomorphism `f` of `n → R` is the `k`-th power of the
matrix of `f`: `LinearMap.toMatrix'` is the algebra equivalence `LinearMap.toMatrixAlgEquiv'`. -/
theorem toMatrix'_pow {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (f : (n → R) →ₗ[R] n → R) (k : ℕ) : toMatrix' (f ^ k) = toMatrix' f ^ k :=
  map_pow toMatrixAlgEquiv' f k

/-- **Block matrices of a linear map.** For bases `e₁` and `e₂` indexed by sums, a linear map has
the block matrix `[[A, B], [C, D]]` exactly when its values on the two halves of `e₁` are given by
the columns of the blocks. -/
theorem toMatrix_eq_fromBlocks_iff {R M₁ M₂ n o p q : Type*} [CommSemiring R] [AddCommMonoid M₁]
    [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [Fintype n] [Fintype o] [Fintype p]
    [Fintype q] [DecidableEq n] [DecidableEq o] (e₁ : Module.Basis (n ⊕ o) R M₁)
    (e₂ : Module.Basis (p ⊕ q) R M₂) (f : M₁ →ₗ[R] M₂) (A : Matrix p n R) (B : Matrix p o R)
    (C : Matrix q n R) (D : Matrix q o R) :
    toMatrix e₁ e₂ f = fromBlocks A B C D ↔
      (∀ k, f (e₁ (.inl k)) = ∑ i, A i k • e₂ (.inl i) + ∑ i, C i k • e₂ (.inr i)) ∧
        ∀ k, f (e₁ (.inr k)) = ∑ i, B i k • e₂ (.inl i) + ∑ i, D i k • e₂ (.inr i) := by
  -- Both sides say that `f` agrees with `toLin e₁ e₂ (fromBlocks A B C D)` on the basis `e₁`.
  rw [← toMatrix_toLin e₁ e₂ (fromBlocks A B C D), (toMatrix e₁ e₂).injective.eq_iff,
    show f = toLin e₁ e₂ (fromBlocks A B C D) ↔
      ∀ x, f (e₁ x) = toLin e₁ e₂ (fromBlocks A B C D) (e₁ x) from ⟨fun h _ ↦ h ▸ rfl, e₁.ext⟩,
    Sum.forall]
  simp only [Matrix.toLin_self, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂]

/-- **A linear map of coordinate vectors is a matrix.** Over a commutative semiring, a linear
map `f` of coordinate vectors is left multiplication of column vectors by the matrix with entries
`f (Pi.single j 1) i`. This is the `R`-linear companion of
`LinearMap.apply_eq_sum_apply_single_one_mul`. -/
theorem sum_apply_single_one_mul_apply {R ι κ : Type*} [CommSemiring R] [Fintype κ]
    [DecidableEq κ] (f : (κ → R) →ₗ[R] ι → R) (x : κ → R) (i : ι) :
    ∑ j, f (Pi.single j 1) i * x j = f x i := by
  simpa only [mulVec, dotProduct, toMatrix'_apply] using congrFun (toMatrix'_mulVec f x) i

/-- **Coordinates through the coefficient matrix.** The coordinate vector of
`φ (∑ j, x j • v j)` in the basis `b` is the coefficient matrix `LinearMap.toMatrix v b φ` applied
to `x`. -/
theorem toMatrix_mulVec_eq_repr {R V M ι κ : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ] [Finite ι]
    (v : Module.Basis κ R V) (b : Module.Basis ι R M) (φ : V →ₗ[R] M) (x : κ → R) :
    toMatrix v b φ *ᵥ x = b.repr (φ (∑ j, x j • v j)) := by
  rw [← v.equivFun_symm_apply, ← toMatrix_mulVec_repr v b, ← v.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- **Vectors through the coefficient matrix.** The vector whose coordinates in the basis `b` are
the coefficient matrix `LinearMap.toMatrix v b φ` applied to `x` is `φ (∑ j, x j • v j)`. -/
theorem sum_toMatrix_mulVec_smul {R V M ι κ : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ] [Fintype ι]
    (v : Module.Basis κ R V) (b : Module.Basis ι R M) (φ : V →ₗ[R] M) (x : κ → R) :
    ∑ c, (toMatrix v b φ *ᵥ x) c • b c = φ (∑ j, x j • v j) := by
  rw [toMatrix_mulVec_eq_repr, b.sum_repr]

/-- In the coordinates of bases `v` and `b`, a linear map `φ` acts by its matrix
`LinearMap.toMatrix v b φ`. -/
theorem toLin'_toMatrix_comp_equivFun {R V M ι κ : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ] [Finite ι]
    (v : Module.Basis κ R V) (b : Module.Basis ι R M) (φ : V →ₗ[R] M) :
    toLin' (toMatrix v b φ) ∘ₗ v.equivFun.toLinearMap = b.equivFun.toLinearMap ∘ₗ φ := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,
    Matrix.toLin'_apply', mulVecLin_apply, v.equivFun_apply, b.equivFun_apply, toMatrix_mulVec_repr]

/-- The matrix of a linear map acts injectively on coordinate vectors exactly when the
original map is injective. -/
@[simp]
theorem toMatrix_mulVecLin_injective_iff {R V M ι κ : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ] [Finite ι]
    (φ : V →ₗ[R] M) (v : Module.Basis κ R V) (b : Module.Basis ι R M) :
    Function.Injective (toMatrix v b φ).mulVecLin ↔ Function.Injective φ := by
  rw [← Function.Injective.of_comp_iff' _ (g := v.equivFun.toLinearMap) v.equivFun.bijective]
  rw [← Matrix.toLin'_apply', ← coe_comp, toLin'_toMatrix_comp_equivFun]
  rw [coe_comp, LinearEquiv.coe_toLinearMap, b.equivFun.injective.of_comp_iff]

/-- The inverse coordinate equivalences of bases `v` and `b` turn the matrix
`LinearMap.toMatrix v b φ` back into the linear map `φ`. -/
theorem equivFun_symm_comp_toLin'_toMatrix {R V M ι κ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ]
    [Finite ι] (v : Module.Basis κ R V) (b : Module.Basis ι R M) (φ : V →ₗ[R] M) :
    b.equivFun.symm.toLinearMap ∘ₗ toLin' (toMatrix v b φ) =
      φ ∘ₗ v.equivFun.symm.toLinearMap := by
  refine LinearMap.ext fun x ↦ b.equivFun.injective ?_
  have h := LinearMap.congr_fun (toLin'_toMatrix_comp_equivFun v b φ) (v.equivFun.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h ⊢
  exact h

/-- Exactness of `f` and `g` transports along bases `b₁` and `b₀` to exactness of
`(LinearMap.toMatrix b₁ b₀ f).mulVecLin` and `g ∘ₗ b₀.equivFun.symm.toLinearMap`. -/
theorem _root_.Function.Exact.toMatrix_mulVecLin {R V M N ι κ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Fintype κ] [DecidableEq κ] [Finite ι]
    {f : V →ₗ[R] M} {g : M →ₗ[R] N} (b₁ : Module.Basis κ R V) (b₀ : Module.Basis ι R M)
    (h : Function.Exact f g) :
    Function.Exact (toMatrix b₁ b₀ f).mulVecLin (g ∘ₗ b₀.equivFun.symm.toLinearMap) := by
  rw [← Matrix.toLin'_apply', ← b₁.equivFun.precomp_exact_iff_exact,
    toLin'_toMatrix_comp_equivFun, LinearEquiv.conj_exact_iff_exact]
  exact h

/-- **Invertibility of a representing matrix.** For bases `v` and `b` indexed by the same finite
type, `LinearMap.toMatrix v b φ` is a unit matrix if and only if `φ` is bijective. This extends
`LinearMap.isUnit_toMatrix_iff` from endomorphisms in a single basis to linear maps between two
modules. -/
theorem isUnit_toMatrix_iff_bijective {R V M ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι R V) (b : Module.Basis ι R M) (φ : V →ₗ[R] M) :
    IsUnit (toMatrix v b φ) ↔ Function.Bijective φ := by
  have h : toMatrix v b φ =
      toMatrix' (b.equivFun.toLinearMap ∘ₗ φ ∘ₗ v.equivFun.symm.toLinearMap) := by
    ext i j
    simp [toMatrix_apply, toMatrix'_apply]
  rw [h, isUnit_toMatrix'_iff, Module.End.isUnit_iff, LinearMap.coe_comp, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective _ b.equivFun,
    EquivLike.bijective_comp v.equivFun.symm]

/-- **Invertible-determinant criterion for bijectivity.** Over a commutative ring, for bases `v`
and `b` indexed by the same finite type, `(LinearMap.toMatrix v b φ).det` is a unit if and only if
`φ` is bijective. -/
theorem isUnit_det_toMatrix_iff_bijective {R V M ι : Type*} [CommRing R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι R V) (b : Module.Basis ι R M) (φ : V →ₗ[R] M) :
    IsUnit (toMatrix v b φ).det ↔ Function.Bijective φ := by
  rw [← Matrix.isUnit_iff_isUnit_det, isUnit_toMatrix_iff_bijective]

end LinearMap

namespace LinearEquiv

/-- **Matrices of a linear equivalence and its inverse.** For bases `v` and `b`, the image under a
ring homomorphism `f` of the matrix `LinearMap.toMatrix v b T` of a linear equivalence `T` is a
left inverse of the image of the matrix `LinearMap.toMatrix b v T.symm` of its inverse. -/
theorem map_toMatrix_mul_map_toMatrix_symm {R S V M ι κ : Type*} [CommSemiring R] [Semiring S]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : Module.Basis ι R V) (b : Module.Basis κ R M) (T : V ≃ₗ[R] M)
    (f : R →+* S) :
    (LinearMap.toMatrix v b T.toLinearMap).map f *
      (LinearMap.toMatrix b v T.symm.toLinearMap).map f = 1 := by
  rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, comp_symm, LinearMap.toMatrix_id,
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- **Inverting a linear equivalence of coordinate vectors by its matrix.** Over a commutative
semiring, the coordinates of `y` are recovered from `e y` by the matrix of `e⁻¹`, with entries
`e.symm (Pi.single j 1) i`. -/
theorem sum_symm_apply_single_one_mul_apply {R ι κ : Type*} [CommSemiring R] [Fintype κ]
    [DecidableEq κ] (e : (ι → R) ≃ₗ[R] (κ → R)) (y : ι → R) (i : ι) :
    ∑ j, e.symm (Pi.single j 1) i * e y j = y i := by
  rw [← coe_toLinearMap, LinearMap.sum_apply_single_one_mul_apply, coe_toLinearMap,
    symm_apply_apply]

end LinearEquiv

namespace Matrix

/-- Evaluate a matrix on a finitely supported vector in the standard basis by multiplying
its coefficient function and reading the result in the target basis. -/
theorem toLin_basisSingleOne_apply {R m n V : Type*} [CommSemiring R] [Fintype n]
    [Finite m] [DecidableEq n] [AddCommMonoid V] [Module R V]
    (M : Matrix m n R) (b : Module.Basis m R V) (a : n →₀ R) :
    M.toLin Finsupp.basisSingleOne b a = b.equivFun.symm (M *ᵥ (a : n → R)) := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply, Matrix.repr_toLin,
    Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]

/-- Over an infinite field, the matrices with injective column action form an infinite set
whenever the column index type has an element and embeds into the row index type. -/
theorem infinite_setOf_injective_mulVecLin
    {k r n : Type*} [Field k] [Infinite k] [Fintype r] (u : r ↪ n) (r₀ : r) :
    Infinite {b : Matrix n r k | Function.Injective b.mulVecLin} := by
  classical
  have hne_inf : Infinite (Set.univ \ {(0 : k)} : Set k) :=
    Set.infinite_coe_iff.2 (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k)))
  refine Infinite.of_injective (fun a : (Set.univ \ {(0 : k)} : Set k) ↦
      (⟨a.val • (1 : Matrix n n k).submatrix id u, fun v w hvw ↦ by
        have ha : a.val ≠ 0 := Set.notMem_singleton_iff.1 a.property.2
        exact Matrix.mulVec_submatrix_one_injective k u
          (smul_right_injective (n → k) ha (by simpa [Matrix.smul_mulVec] using hvw))⟩ :
        {b : Matrix n r k | Function.Injective b.mulVecLin})) fun a b hab ↦ ?_
  exact Subtype.ext (by
    simpa [Matrix.one_apply] using congrFun (congrFun (congrArg Subtype.val hab) (u r₀)) r₀)

/-- The rows of an identity matrix are linearly independent: they are the standard basis
vectors `Pi.single i 1`. -/
theorem linearIndependent_row_one {R m : Type*} [Semiring R] [DecidableEq m] :
    LinearIndependent R (1 : Matrix m m R).row := by
  convert Pi.linearIndependent_single_one m R using 1
  ext i j
  exact one_eq_pi_single

/-- For bases `v` and `b` indexed by the same finite type, `Matrix.toLin v b A` is bijective if and
only if `A` is a unit matrix. -/
theorem toLin_bijective_iff {R V M ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι R V) (b : Module.Basis ι R M) (A : Matrix ι ι R) :
    Function.Bijective (Matrix.toLin v b A) ↔ IsUnit A := by
  rw [← LinearMap.isUnit_toMatrix_iff_bijective v b, LinearMap.toMatrix_toLin]

/-- Over a commutative ring, for bases `v` and `b` indexed by the same finite type,
`Matrix.toLin v b A` is bijective if and only if `A.det` is a unit. -/
theorem toLin_bijective_iff_isUnit_det {R V M ι : Type*} [CommRing R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι R V) (b : Module.Basis ι R M) (A : Matrix ι ι R) :
    Function.Bijective (Matrix.toLin v b A) ↔ IsUnit A.det := by
  rw [toLin_bijective_iff, isUnit_iff_isUnit_det]

/-- A matrix equation `M J = K A` is the equation between the corresponding linear maps. -/
theorem mulVecLin_comp_mulVecLin_eq_iff {R l m n p : Type*} [CommSemiring R] [Fintype m]
    [Fintype n] [Fintype p] (M : Matrix l n R) (J : Matrix n m R) (K : Matrix l p R)
    (A : Matrix p m R) :
    M.mulVecLin ∘ₗ J.mulVecLin = K.mulVecLin ∘ₗ A.mulVecLin ↔ M * J = K * A := by
  rw [← mulVecLin_mul, ← mulVecLin_mul, mulVecLin_inj]

/-- The matrix equation `M ^ k J = ε K` is the equation between the corresponding linear maps. -/
theorem mulVecLin_pow_comp_mulVecLin_eq_smul_iff {R m n : Type*} [CommSemiring R] [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix n n R) (k : ℕ) (J K : Matrix n m R) (ε : R) :
    (M.mulVecLin ^ k) ∘ₗ J.mulVecLin = ε • K.mulVecLin ↔ M ^ k * J = ε • K := by
  have hsmul : ε • K.mulVecLin = (ε • K).mulVecLin := (map_smul (mulVecBilin R R) ε K).symm
  rw [← mulVecLin_pow, ← mulVecLin_mul, hsmul, mulVecLin_inj]

/-- A split quadratic relation `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` on a square matrix lifts to its
linear endomorphism `Matrix.mulVecLin`. -/
theorem mulVecLin_sub_smul_one_mul_eq_zero {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {M : Matrix n n R} {ρ₁ ρ₂ : R}
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) :
    (M.mulVecLin - ρ₁ • 1) * (M.mulVecLin - ρ₂ • 1) = 0 := by
  simpa [Module.End.one_eq_id, Module.End.mul_eq_comp] using congr(mulVecLin $h)

/-- Over a field, if a square matrix `M` satisfies `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` with
`ρ₁ ≠ ρ₂`, then the dimensions of the `ρ₁`- and `ρ₂`-eigenspaces of `M.mulVecLin` add up to
`Fintype.card n`. -/
theorem finrank_eigenspace_mulVecLin_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {M : Matrix n n K} {ρ₁ ρ₂ : K}
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₁) +
      Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₂) =
      Fintype.card n := by
  rw [Module.End.finrank_eigenspace_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
      (mulVecLin_sub_smul_one_mul_eq_zero h) hρ,
    Module.finrank_fintype_fun_eq_card]

/-- Over a field, if a square matrix `M` satisfies `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` with
`ρ₁ ≠ ρ₂`, then its trace is `m₁ * ρ₁ + m₂ * ρ₂`, where `m₁` and `m₂` are the dimensions of the
`ρ₁`- and `ρ₂`-eigenspaces of `M.mulVecLin`. -/
theorem trace_eq_of_sub_smul_one_mul_eq_zero
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {M : Matrix n n K} {ρ₁ ρ₂ : K}
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    M.trace =
      (Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₁) : K) * ρ₁ +
        (Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₂) : K) * ρ₂ := by
  rw [← trace_mulVecLin_eq]
  exact Module.End.trace_eq_of_sub_smul_one_mul_eq_zero
    (mulVecLin_sub_smul_one_mul_eq_zero h) hρ

/-- For bases `v` and `b` indexed by `Fin 2`, the linear map with matrix `A` sends the vector with
coordinates `(x, y)` in `v` to the vector with coordinates `A (x, y)` in `b`. -/
theorem toLin_apply_fin_two {R V M : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid M] [Module R M] (v : Module.Basis (Fin 2) R V) (b : Module.Basis (Fin 2) R M)
    (A : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    Matrix.toLin v b A (x • v 0 + y • v 1) =
      (A 0 0 * x + A 0 1 * y) • b 0 + (A 1 0 * x + A 1 1 * y) • b 1 := by
  simp only [map_add, map_smul, toLin_self, Fin.sum_univ_two]
  match_scalars <;> ring

section Bilinear

variable {R S A l m n : Type*} [Semiring R] [Semiring S] [NonUnitalSemiring A] [Module R A]
  [Module S A] [SMulCommClass S R A] [SMulCommClass S A A] [IsScalarTower R A A]

/-- `Matrix.mulVecBilin` is multiplicative: over a possibly noncommutative semiring, the action
on column vectors of a product of matrices is the composite of their actions. -/
@[simp]
theorem mulVecBilin_mul [Fintype m] [Fintype n] (M : Matrix l m A) (N : Matrix m n A) :
    mulVecBilin R S (M * N) = mulVecBilin R S M ∘ₗ mulVecBilin R S N :=
  LinearMap.ext fun _ ↦ (mulVec_mulVec _ _ _).symm

end Bilinear

end Matrix

/-- Left multiplication of column vectors by an idempotent matrix is an idempotent endomorphism. -/
theorem IsIdempotentElem.mulVecBilin {A n : Type*} (R S : Type*) [Semiring R] [Semiring S]
    [NonUnitalSemiring A] [Module R A] [Module S A] [SMulCommClass S R A] [SMulCommClass S A A]
    [IsScalarTower R A A] [Fintype n] {e : Matrix n n A} (he : IsIdempotentElem e) :
    IsIdempotentElem (Matrix.mulVecBilin R S e) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecBilin_mul, he.eq]

namespace Algebra

/-- The linear map of the left multiplication matrix of `x` in a basis `b` is left multiplication
by `x`. -/
@[simp]
theorem toLin_leftMulMatrix {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {m : Type*} [Fintype m] [DecidableEq m] (b : Module.Basis m R S) (x : S) :
    Matrix.toLin b b (leftMulMatrix b x) = LinearMap.mulLeft R x := by
  rw [← toMatrix_lmul_eq, Matrix.toLin_toMatrix]

-- Not a `simp` lemma: `simp` rewrites the left-hand side through `AlgHom.commutes` first, into
-- `algebraMap R (Matrix ι ι R) r`, so this lemma would never fire.
/-- Left multiplication by an element of the base ring is the corresponding scalar matrix. -/
theorem leftMulMatrix_algebraMap {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (r : R) :
    leftMulMatrix b (algebraMap R S r) = Matrix.scalar ι r := by
  simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]

/-- The matrix of multiplication by `ψ x` in the image of a basis is the image of the matrix of
multiplication by `x`. -/
lemma leftMulMatrix_map {R B R' B' : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] [CommSemiring R'] [Semiring B'] [Algebra R' B']
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B)
    (b' : Module.Basis ι R' B') (σ : R →+* R') (ψ : B →+* B')
    (hψ : ∀ r, ψ (algebraMap R B r) = algebraMap R' B' (σ r))
    (hb : ∀ i, b' i = ψ (b i))
    (x : B) : leftMulMatrix b' (ψ x) = (leftMulMatrix b x).map σ := by
  have hrepr (y : B) : b'.repr (ψ y) = Finsupp.mapRange σ σ.map_zero (b.repr y) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    simp_rw [Algebra.smul_def, map_mul, hψ, ← hb, ← Algebra.smul_def]
    ext i
    rw [b'.repr_sum_self, Finsupp.mapRange_apply]
  ext i j
  rw [Matrix.map_apply, leftMulMatrix_eq_repr_mul, leftMulMatrix_eq_repr_mul, hb, ← map_mul,
    hrepr, Finsupp.mapRange_apply]

open Matrix in
/-- **Coordinates of a matrix product over an algebra.** Multiplying a column `w` over `S` by a
matrix `u` multiplies its coordinates in a basis `b` by the matrix over `R` whose `(i, j)` block is
the matrix in `b` of left multiplication by `u i j`. This is the block form of Mathlib's
`Algebra.leftMulMatrix_mulVec_repr`. -/
theorem comp_map_leftMulMatrix_mulVec_piEquivFun {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ R S) (u : Matrix m n S) (w : n → S) :
    Matrix.comp m n κ κ R (u.map (leftMulMatrix b)) *ᵥ b.piEquivFun n w =
      b.piEquivFun m (u *ᵥ w) := by
  ext p
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ← leftMulMatrix_mulVec_repr]

end Algebra

namespace TauCeti.Algebra

section CommSemiring

variable (R : Type*) [CommSemiring R] [StrongRankCondition R] (M : Type*) [AddCommMonoid M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- A finite free `R`-module `M` of rank `n` has `Module.End R M ≃ₐ[R] Matrix (Fin n) (Fin n) R`,
read off a chosen `R`-basis of `M`.

This is Mathlib's `algEquivMatrix` at the basis `Module.finBasisOfFinrankEq`, named here because it
is wanted wherever the endomorphism algebra of a finite free module has to be turned into
matrices of a known size, including the second half of the opposite isomorphism
`TauCeti.Algebra.tensorOpAlgEquivMatrix`.

The basis is a choice: beyond `endAlgEquivMatrix_apply`, which reads the matrix in
`Module.finBasisOfFinrankEq`, this file proves nothing about which basis that is. -/
noncomputable def endAlgEquivMatrix {n : ℕ} (hn : Module.finrank R M = n) :
    Module.End R M ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  algEquivMatrix (Module.finBasisOfFinrankEq R M hn)

/-- The chosen-basis matrix of an endomorphism is its `LinearMap.toMatrix` in
`Module.finBasisOfFinrankEq`. This is the stable unfolding rule for `endAlgEquivMatrix`; it does
not compute the entries of the chosen basis. -/
@[simp]
theorem endAlgEquivMatrix_apply {n : ℕ} (hn : Module.finrank R M = n) (f : Module.End R M) :
    endAlgEquivMatrix R M hn f =
      LinearMap.toMatrix (Module.finBasisOfFinrankEq R M hn)
        (Module.finBasisOfFinrankEq R M hn) f := by
  ext i j
  simp [endAlgEquivMatrix, algEquivMatrix, algEquivMatrix',
    LinearEquiv.conjAlgEquiv_apply, LinearMap.toMatrix_apply]

end CommSemiring

section CommRing

-- `LinearMap.det` needs a commutative ring and an additive group.
variable (R : Type*) [CommRing R] [StrongRankCondition R] (M : Type*) [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- The chosen-basis matrix of an endomorphism has the determinant of the endomorphism. Since
`endAlgEquivMatrix` is an algebra isomorphism, this computes the determinant of every polynomial
expression in `f`, such as `det (1 - f ^ n)`, as that of the same expression in its matrix. -/
theorem det_endAlgEquivMatrix {n : ℕ} (hn : Module.finrank R M = n) (f : Module.End R M) :
    (endAlgEquivMatrix R M hn f).det = LinearMap.det f := by
  rw [endAlgEquivMatrix_apply, LinearMap.det_toMatrix]

end CommRing

end TauCeti.Algebra
