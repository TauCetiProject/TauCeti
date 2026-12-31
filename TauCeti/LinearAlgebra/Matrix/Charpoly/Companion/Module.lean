/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.LinearAlgebra.Matrix.AEval.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# The polynomial module of a block diagonal matrix of companion matrices

Let `p` be a monic polynomial over a commutative ring `R`. The `R[X]`-module on which `X` acts by
the companion matrix of `p` is the cyclic module `R[X] ⧸ (p)`
(`Polynomial.Monic.companionAEvalEquiv`): the coordinate vector `v` is the class of
`∑ i, v i * X ^ i`. Hence the module of a block diagonal matrix with companion blocks is the product
of the modules `R[X] ⧸ (p i)` (`TauCeti.blockDiagonal'CompanionAEvalEquiv`), and a square matrix is
conjugate to such a matrix exactly when its module is this product
(`Matrix.isConj_reindex_blockDiagonal'_companion_iff`). The latter turns a decomposition of a
`K[X]`-module into cyclic modules, over a field `K`, into a normal form of matrices: the rational
canonical form for the invariant factors, and the primary form for the elementary divisors.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10.
-/

public section

open Matrix Module Polynomial

variable {R : Type*} [CommRing R]

namespace Polynomial.Monic

/-- For a monic polynomial `p`, the `R[X]`-module on which `X` acts by the companion matrix of `p`
is `R[X] ⧸ (p)`. The coordinates of a vector are its coefficients in the basis
`1, X, …, X ^ (d - 1)`, where `d` is the degree of `p`. -/
noncomputable def companionAEvalEquiv {p : R[X]} (hp : p.Monic) :
    AEval' (toLin' p.companion) ≃ₗ[R[X]] R[X] ⧸ Ideal.span {p} :=
  -- `AdjoinRoot p` is by definition the quotient `R[X] ⧸ Ideal.span {p}`.
  let e : (Fin p.natDegree → R) ≃ₗ[R] R[X] ⧸ Ideal.span {p} :=
    (AdjoinRoot.powerBasisAux' hp).equivFun.symm
  LinearEquiv.ofAEval (toLin' p.companion) e fun v ↦ by
    obtain ⟨x, rfl⟩ := e.symm.surjective v
    -- On `R[X] ⧸ (p)`, multiplication by `X` is multiplication by its class, which is by definition
    -- the root of `AdjoinRoot p`.
    have hX : (X : R[X]) • x = Ideal.Quotient.mk (Ideal.span {p}) X * x :=
      Algebra.smul_def (A := R[X] ⧸ Ideal.span {p}) X x
    -- The companion matrix is the matrix of multiplication by the root.
    have h := Algebra.leftMulMatrix_mulVec_repr (AdjoinRoot.powerBasis' hp).basis
      (AdjoinRoot.root p) x
    rw [leftMulMatrix_root_eq_companion hp] at h
    rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply, End.smul_def, toLin'_apply',
      mulVecLin_apply, hX]
    -- The basis of `AdjoinRoot.powerBasis' hp` is by definition `AdjoinRoot.powerBasisAux' hp`, and
    -- `e.symm` is by definition the coordinate function of the latter.
    exact h

-- Not `@[simp]`: `simp` rewrites `toLin' M` to `M.mulVecLin` inside the left-hand side.
/-- `Polynomial.Monic.companionAEvalEquiv` sends a vector `v` to the class of `∑ i, v i * X ^ i`. -/
theorem companionAEvalEquiv_of {p : R[X]} (hp : p.Monic) (v : Fin p.natDegree → R) :
    hp.companionAEvalEquiv (AEval'.of _ v) =
      Ideal.Quotient.mk (Ideal.span {p}) (∑ i, C (v i) * X ^ (i : ℕ)) := by
  simp_rw [C_mul_X_pow_eq_monomial]
  rw [companionAEvalEquiv]
  refine (LinearEquiv.ofAEval_of _ _ v).trans ?_
  -- `AdjoinRoot.mk p` is by definition the quotient map `Ideal.Quotient.mk (Ideal.span {p})`, and
  -- `equivFun` is by definition `repr` followed by `Finsupp.equivFunOnFinite`.
  exact AdjoinRoot.powerBasisAux'_repr_symm_apply hp (Finsupp.equivFunOnFinite.symm v)

end Polynomial.Monic

variable {ι : Type*} [DecidableEq ι] {p : ι → R[X]}

namespace TauCeti

/-- The `R[X]`-module on which `X` acts by the block diagonal matrix of the companion matrices of
monic polynomials `p i` is the product of the modules `R[X] ⧸ (p i)`. -/
noncomputable def blockDiagonal'CompanionAEvalEquiv [Fintype ι] (hp : ∀ i, (p i).Monic) :
    AEval' (toLin' (blockDiagonal' fun i ↦ (p i).companion)) ≃ₗ[R[X]]
      ∀ i, R[X] ⧸ Ideal.span {p i} :=
  blockDiagonal'AEvalEquiv _ ≪≫ₗ LinearEquiv.piCongrRight fun i ↦ (hp i).companionAEvalEquiv

-- Not `@[simp]`: `simp` rewrites `toLin' M` to `M.mulVecLin` inside the left-hand side.
/-- `TauCeti.blockDiagonal'CompanionAEvalEquiv` sends a vector to the family of the classes of the
polynomials whose coefficients are the entries of its blocks. -/
theorem blockDiagonal'CompanionAEvalEquiv_of [Fintype ι] (hp : ∀ i, (p i).Monic)
    (v : (Σ i, Fin (p i).natDegree) → R) (i : ι) :
    blockDiagonal'CompanionAEvalEquiv hp (AEval'.of _ v) i =
      Ideal.Quotient.mk (Ideal.span {p i}) (∑ j, C (v ⟨i, j⟩) * X ^ (j : ℕ)) := by
  rw [blockDiagonal'CompanionAEvalEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    blockDiagonal'AEvalEquiv_of, Polynomial.Monic.companionAEvalEquiv_of]

end TauCeti

/-- **Matrices with companion blocks.** A square matrix `A` over a commutative ring is conjugate to
the block diagonal matrix of the companion matrices of monic polynomials `p i`, its indices being
identified with those of `A` by any bijection `σ`, exactly when the `R[X]`-module on which `X` acts
by `A` is isomorphic to the product of the modules `R[X] ⧸ (p i)`. -/
theorem Matrix.isConj_reindex_blockDiagonal'_companion_iff [Finite ι] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (hp : ∀ i, (p i).Monic)
    (σ : (Σ i, Fin (p i).natDegree) ≃ n) :
    IsConj A (reindex σ σ (blockDiagonal' fun i ↦ (p i).companion)) ↔
      Nonempty (AEval' (toLin' A) ≃ₗ[R[X]] ∀ i, R[X] ⧸ Ideal.span {p i}) := by
  have := Fintype.ofFinite ι
  let e := reindexAEvalEquiv (blockDiagonal' fun i ↦ (p i).companion) σ ≪≫ₗ
    TauCeti.blockDiagonal'CompanionAEvalEquiv hp
  rw [TauCeti.isConj_matrix_iff_nonempty_linearEquiv]
  exact ⟨fun ⟨f⟩ ↦ ⟨f ≪≫ₗ e⟩, fun ⟨f⟩ ↦ ⟨f ≪≫ₗ e.symm⟩⟩
