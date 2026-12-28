/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Kronecker products of complete orthogonal idempotents

If `e : ι → Matrix m m R` and `f : κ → Matrix n n R` are complete families of orthogonal
idempotents over a commutative semiring, so are the Kronecker products `e i ⊗ₖ f j`, indexed by
`ι × κ`. Idempotence and orthogonality follow from the mixed-product rule
`(A * B) ⊗ₖ (A' * B') = (A ⊗ₖ A') * (B ⊗ₖ B')` (`Matrix.mul_kronecker_mul`), and completeness
from the bilinearity of `⊗ₖ` and `1 ⊗ₖ 1 = 1`. Over a local ring of characteristic zero, such as a
field of characteristic zero, the rank of a Kronecker product of idempotents is the product of the
ranks, because the rank of an idempotent matrix is its trace and the trace is multiplicative.

This is how spectral decompositions combine under Kronecker products: if `M = ∑ i, θ i • e i` and
`N = ∑ j, φ j • f j`, then `M ⊗ₖ N = ∑ (i, j), (θ i * φ j) • (e i ⊗ₖ f j)`, so the eigenvalues of
`M ⊗ₖ N` are the products `θ i * φ j` on the ranges of the `e i ⊗ₖ f j`. It is used for the
adjacency spectra of graphs whose adjacency matrix is a Kronecker product, such as the complete
equipartite graphs.

Over a commutative ring the column range of `e ⊗ₖ f` is the tensor product of the column ranges of
`e` and `f`: the ranges of idempotent matrices are projective, so their tensor product embeds in
that of the ambient free modules.

## Main definitions

* `Matrix.rangeMulVecLinKroneckerEquiv`: the isomorphism of the tensor product of the column ranges
  of two idempotent matrices with the column range of their Kronecker product.

## Main results

* `IsIdempotentElem.matrix_kronecker`: a Kronecker product of idempotent matrices is idempotent.
* `CompleteOrthogonalIdempotents.kronecker`: the Kronecker products of two complete orthogonal
  families of idempotent matrices form a complete orthogonal family.
* `Matrix.IsIdempotentElem.rank_kronecker`: the rank of a Kronecker product of idempotent
  matrices is the product of the ranks.
-/

public section

open Matrix
open scoped Kronecker

variable {R ι κ m n : Type*} [CommSemiring R] [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]

/-- The Kronecker product of two idempotent matrices is idempotent. -/
theorem IsIdempotentElem.matrix_kronecker {e : Matrix m m R} {f : Matrix n n R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e ⊗ₖ f) := by
  rw [IsIdempotentElem, ← mul_kronecker_mul, he.eq, hf.eq]

/-- The Kronecker products `e i ⊗ₖ f j` of two complete orthogonal families of idempotent matrices
form a complete orthogonal family of idempotent matrices indexed by `ι × κ`. -/
theorem CompleteOrthogonalIdempotents.kronecker [DecidableEq m] [DecidableEq n]
    {e : ι → Matrix m m R} {f : κ → Matrix n n R}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun p : ι × κ ↦ e p.1 ⊗ₖ f p.2 where
  idem p := (he.idem p.1).matrix_kronecker (hf.idem p.2)
  ortho p q hpq := by
    dsimp only
    rw [← mul_kronecker_mul]
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    by_cases hi : i = i'
    · rw [hf.ortho fun hj ↦ hpq (Prod.ext hi hj), kronecker_zero]
    · rw [he.ortho hi, zero_kronecker]
  complete := by
    rw [Fintype.sum_prod_type, ← one_kronecker_one, ← he.complete, ← hf.complete]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm

/-- Over a local ring of characteristic zero, the rank of a Kronecker product of idempotent
matrices is the product of their ranks. -/
theorem Matrix.IsIdempotentElem.rank_kronecker {A : Type*} [CommRing A] [IsLocalRing A]
    [CharZero A] {X : Matrix m m A} {Y : Matrix n n A} (hX : IsIdempotentElem X)
    (hY : IsIdempotentElem Y) : (X ⊗ₖ Y).rank = X.rank * Y.rank := by
  classical
  refine IsIdempotentElem.rank_eq_of_trace_eq (hX.matrix_kronecker hY) ?_
  rw [trace_kronecker, hX.trace_eq_rank, hY.trace_eq_rank, Nat.cast_mul]

section Range

open scoped TensorProduct

variable {A : Type*} [CommRing A] {e : Matrix m m A} {f : Matrix n n A}

/-- The column range of an idempotent matrix is a projective module. -/
theorem IsIdempotentElem.projective_range_mulVecLin (he : IsIdempotentElem e) :
    Module.Projective A (LinearMap.range e.mulVecLin) :=
  LinearMap.IsIdempotentElem.projective_range <| by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, he.eq]

namespace Matrix

/-- In the coordinates of the product basis, `e ⊗ₖ f` acts as the tensor product of the actions of
`e` and `f`. -/
private theorem mulVecLin_kronecker_comp_equivFun
    (e : Matrix m m A) (f : Matrix n n A) :
    (e ⊗ₖ f).mulVecLin ∘ₗ
        ((Pi.basisFun A m).tensorProduct (Pi.basisFun A n)).equivFun.toLinearMap =
      ((Pi.basisFun A m).tensorProduct (Pi.basisFun A n)).equivFun.toLinearMap ∘ₗ
        TensorProduct.map e.mulVecLin f.mulVecLin := by
  classical
  refine LinearMap.ext fun x ↦ ?_
  simpa [toLin_kronecker, toLin_eq_toLin', toLin'_apply'] using
    (repr_toLin ((Pi.basisFun A m).tensorProduct (Pi.basisFun A n))
      ((Pi.basisFun A m).tensorProduct (Pi.basisFun A n)) (e ⊗ₖ f) x).symm

/-- **The column range of a Kronecker product of idempotent matrices** is the tensor product of
their column ranges: `x ⊗ y` goes to the family `(i, j) ↦ x i * y j`. -/
noncomputable def rangeMulVecLinKroneckerEquiv (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    LinearMap.range e.mulVecLin ⊗[A] LinearMap.range f.mulVecLin ≃ₗ[A]
      LinearMap.range (e ⊗ₖ f).mulVecLin :=
  have := he.projective_range_mulVecLin
  have := hf.projective_range_mulVecLin
  let b := (Pi.basisFun A m).tensorProduct (Pi.basisFun A n)
  (LinearEquiv.ofInjective (b.equivFun.toLinearMap ∘ₗ TensorProduct.mapIncl _ _)
    (b.equivFun.injective.comp (TensorProduct.map_injective_of_flat_flat _ _
      (Submodule.injective_subtype _) (Submodule.injective_subtype _)))).trans <|
    LinearEquiv.ofEq _ _ <| by
      rw [LinearMap.range_comp, TensorProduct.range_mapIncl, ← TensorProduct.range_map,
        ← LinearMap.range_comp, ← mulVecLin_kronecker_comp_equivFun, LinearEquiv.range_comp]

@[simp]
theorem coe_rangeMulVecLinKroneckerEquiv_tmul (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (x : LinearMap.range e.mulVecLin) (y : LinearMap.range f.mulVecLin) (p : m × n) :
    (rangeMulVecLinKroneckerEquiv he hf (x ⊗ₜ y) : m × n → A) p =
      (x : m → A) p.1 * (y : n → A) p.2 := by
  obtain ⟨i, j⟩ := p
  simp [rangeMulVecLinKroneckerEquiv, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

end Matrix

end Range
