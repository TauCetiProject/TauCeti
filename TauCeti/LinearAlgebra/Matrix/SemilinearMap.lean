/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic

/-!
# The matrix of a semilinear map

Let `σ : R →+* R` be a ring endomorphism of a commutative ring, let `Φ : V → V` be a
`σ`-semilinear map and let `e` be a finite basis of `V`. The matrix of `Φ` in `e` is
`A = e.toMatrix (Φ ∘ e)` (Mathlib's `Basis.toMatrix`), whose `i`-th column holds the coordinates
of `Φ (e i)`. Since `Φ` is only semilinear, applying `Φ` multiplies coordinates by `A` after
applying `σ` to them, so the matrix of `Φ ^ n` is the `n`-fold Frobenius norm
`A σ(A) ⋯ σⁿ⁻¹(A)` of `A` (Tau Ceti's `MonoidHom.twistedNorm`).

## Main results

* `LinearMap.repr_apply_eq_sum_toMatrix`: the coordinates of `Φ y` are `A` applied to `σ` of the
  coordinates of `y`.
* `LinearMap.repr_iterate_eq_twistedNorm`: the columns of the `n`-fold Frobenius norm of `A` are
  the coordinates of `Φ ^ n (e i)`.
* `LinearMap.twistedNorm_toMatrix_eq_diagonal`: if `Φ ^ r` is diagonal on `e`, the `r`-fold
  Frobenius norm of `A` is the corresponding diagonal matrix.
-/

public section

open Function Module

namespace LinearMap

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {σ : R →+* R} [Fintype ι]
  {Φ : V →ₛₗ[σ] V} {e : Basis ι R V}

/-- The coordinates of `Φ y` in the basis `e` are the matrix `e.toMatrix (Φ ∘ e)` of `Φ` applied
to `σ` of the coordinates of `y`. -/
theorem repr_apply_eq_sum_toMatrix (y : V) (j : ι) :
    e.repr (Φ y) j = ∑ k, e.toMatrix (Φ ∘ e) j k * σ (e.repr y k) := by
  conv_lhs => rw [← e.sum_repr y]
  simp only [map_sum, map_smulₛₗ, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    RingHom.id_apply, Basis.toMatrix_apply, Function.comp_apply, mul_comm]

/-- The columns of the `n`-fold Frobenius norm `A σ(A) ⋯ σⁿ⁻¹(A)` of the matrix
`A = e.toMatrix (Φ ∘ e)` of `Φ` are the coordinates of `Φ ^ n (e i)`. -/
theorem repr_iterate_eq_twistedNorm [DecidableEq ι] (n : ℕ) (i j : ι) :
    e.repr (Φ^[n] (e i)) j =
      MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι R →+* Matrix ι ι R).toMonoidHom n
        (e.toMatrix (Φ ∘ e)) j i := by
  induction n generalizing j with
  | zero => simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [iterate_succ_apply', repr_apply_eq_sum_toMatrix, MonoidHom.twistedNorm_succ,
      Matrix.mul_apply]
    simp [ih]

/-- If `Φ ^ r` is diagonal on the basis `e` with entries `d i`, then the `r`-fold Frobenius norm
`A σ(A) ⋯ σʳ⁻¹(A)` of the matrix `A = e.toMatrix (Φ ∘ e)` of `Φ` is the diagonal matrix of the
`d i`. -/
theorem twistedNorm_toMatrix_eq_diagonal [DecidableEq ι] {r : ℕ} {d : ι → R}
    (he : ∀ i, Φ^[r] (e i) = d i • e i) :
    MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι R →+* Matrix ι ι R).toMonoidHom r
      (e.toMatrix (Φ ∘ e)) = Matrix.diagonal d := by
  ext j i
  rw [← repr_iterate_eq_twistedNorm, he, map_smul, Finsupp.smul_apply, e.repr_self,
    Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with h₁ h₂ h₂ <;> simp_all

end LinearMap
