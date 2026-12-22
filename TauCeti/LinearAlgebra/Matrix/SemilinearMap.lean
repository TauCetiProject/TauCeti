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

* `Matrix.twistedNorm_mul_map_iterate`: a semilinear intertwining relation persists
  under iteration.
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
  simp only [map_sum, map_smulₛₗ, sum_apply, smul_apply, smul_eq_mul,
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
  rw [← repr_iterate_eq_twistedNorm, he, map_smul, smul_apply, e.repr_self,
    Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

end LinearMap

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

open MonoidHom in
/-- A rectangular intertwiner of semilinear systems intertwines their iterates, with
the coefficients replaced by twisted norms and the endomorphism iterated. -/
theorem Matrix.twistedNorm_mul_map_iterate {R : Type*} [Semiring R] (σ : R →+* R)
    {A : Matrix α α R} {B : Matrix β β R} {X : Matrix α β R}
    (h : A * X.map σ = X * B) (d : ℕ) :
    twistedNorm σ.mapMatrix.toMonoidHom d A * X.map σ^[d] =
      X * twistedNorm σ.mapMatrix.toMonoidHom d B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [twistedNorm_succ, twistedNorm_succ, Matrix.mul_assoc,
      Function.iterate_succ', ← Matrix.map_map]
    change A * ((twistedNorm σ.mapMatrix.toMonoidHom d A).map σ * _) =
      X * (B * (twistedNorm σ.mapMatrix.toMonoidHom d B).map σ)
    rw [← Matrix.map_mul, ih, Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
