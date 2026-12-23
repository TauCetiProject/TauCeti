/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Pi.Map

/-!
# The matrix of a semilinear map

Let `σ : R →+* R` be a ring endomorphism of a commutative semiring, let `Φ : V → V` be a
`σ`-semilinear map and let `e` be a finite basis of `V`. The matrix of `Φ` in `e` is
`A = e.toMatrix (Φ ∘ e)` (Mathlib's `Basis.toMatrix`), whose `i`-th column holds the coordinates
of `Φ (e i)`. Since `Φ` is only semilinear, applying `Φ` multiplies coordinates by `A` after
applying `σ` to them, so the matrix of `Φ ^ n` is the `n`-fold Frobenius norm
`A σ(A) ⋯ σⁿ⁻¹(A)` of `A` (Tau Ceti's `MonoidHom.twistedNorm`).

Conversely, a matrix `A` over `S` and a ring homomorphism `σ : R →+* S` define the `σ`-semilinear
map `x ↦ A σ(x)` of coordinate spaces, `Matrix.mulVecSemilinear σ A`. For `S = R` its matrix in
the standard basis is `A`.

## Main definitions

* `Matrix.mulVecSemilinear`: the semilinear map `x ↦ A σ(x)` of coordinate spaces.

## Main results

* `LinearMap.repr_apply_eq_sum_toMatrix`: the coordinates of `Φ y` are `A` applied to `σ` of the
  coordinates of `y`.
* `LinearMap.repr_apply_of_forall_apply_eq_smul`: the coordinates of `Φ x` for a semilinear map that
  sends each vector of a basis to a multiple of the corresponding vector of a second basis.
* `LinearMap.repr_iterate_eq_twistedNorm`: the columns of the `n`-fold Frobenius norm of `A` are
  the coordinates of `Φ ^ n (e i)`.
* `LinearMap.twistedNorm_toMatrix_eq_diagonal`: if `Φ ^ r` is diagonal on `e`, the `r`-fold
  Frobenius norm of `A` is the corresponding diagonal matrix.
* `LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq`: a linear map with matrix `G` intertwines
  the semilinear maps with matrices `A` and `B` exactly when `G A = B σ(G)`.
-/

public section

open Function Module

namespace LinearMap

/-- If a `σ`-semilinear map `Φ` sends each `b i` to `a i • b' i`, the coordinates of `Φ x` in the
basis `b'` are the `σ(xᵢ) * a i`, for `xᵢ` the coordinates of `x` in the basis `b`. -/
theorem repr_apply_of_forall_apply_eq_smul {ι R S M M' : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
    {Φ : M →ₛₗ[σ] M'} {b : Basis ι R M} {b' : Basis ι S M'} {a : ι → S}
    (h : ∀ i, Φ (b i) = a i • b' i) (x : M) (i : ι) :
    b'.repr (Φ x) i = σ (b.repr x i) * a i := by
  classical
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [h, map_smul, smul_apply, b'.repr_self_apply, b.repr_self_apply, smul_eq_mul]
    split_ifs with hji <;> simp [hji]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, add_mul]
  | smul c x _ hx => simp [hx, mul_assoc]

variable {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {σ : R →+* R} [Fintype ι]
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

/-- Let `Φ` and `Ψ` be `σ`-semilinear maps with matrices `A` and `B`. A linear map `g` with
matrix `G` satisfies `g ∘ Φ = Ψ ∘ g` exactly when `G A = B σ(G)`. -/
theorem forall_map_apply_eq_iff_toMatrix_mul_eq [DecidableEq ι] {W κ : Type*} [AddCommMonoid W]
    [Module R W] [Fintype κ] {Ψ : W →ₛₗ[σ] W} {f : Basis κ R W} (g : V →ₗ[R] W) :
    (∀ x, g (Φ x) = Ψ (g x)) ↔
      toMatrix e f g * e.toMatrix (Φ ∘ e) = f.toMatrix (Ψ ∘ f) * (toMatrix e f g).map σ := by
  -- The columns of the two products are the coordinates of `g (Φ (e i))` and `Ψ (g (e i))`.
  have hl (j : κ) (i : ι) :
      (toMatrix e f g * e.toMatrix (Φ ∘ e)) j i = f.repr (g (Φ (e i))) j :=
    congrFun (toMatrix_mulVec_repr e f g (Φ (e i))) j
  have hr (j : κ) (i : ι) :
      (f.toMatrix (Ψ ∘ f) * (toMatrix e f g).map σ) j i = f.repr (Ψ (g (e i))) j := by
    simp only [repr_apply_eq_sum_toMatrix (Φ := Ψ), Matrix.mul_apply, Matrix.map_apply,
      toMatrix_apply]
  refine ⟨fun h ↦ Matrix.ext fun j i ↦ by rw [hl, hr, h], fun h ↦ ?_⟩
  have hcomp : g ∘ₛₗ Φ = Ψ ∘ₛₗ g := e.ext fun i ↦ f.ext_elem fun j ↦ by
    rw [comp_apply, comp_apply, ← hl, ← hr, h]
  exact LinearMap.congr_fun hcomp

end LinearMap

namespace Matrix

variable {R S m n : Type*} [Semiring R] [CommSemiring S] [Fintype n] (σ : R →+* S)

/-- The `σ`-semilinear map `x ↦ A σ(x)` of coordinate spaces defined by a matrix `A`: apply `σ` to
the coordinates, then multiply by `A`. For `σ = RingHom.id` it is `Matrix.mulVecLin`. -/
def mulVecSemilinear (A : Matrix m n S) : (n → R) →ₛₗ[σ] (m → S) :=
  A.mulVecLin ∘ₛₗ σ.toSemilinearMap.compLeftSemilinear n

@[simp]
theorem mulVecSemilinear_apply (A : Matrix m n S) (x : n → R) :
    A.mulVecSemilinear σ x = A *ᵥ (σ ∘ x) :=
  congrArg (A *ᵥ ·) (funext fun i ↦ σ.toSemilinearMap.compLeftSemilinear_apply x i)

/-- For the identity homomorphism, `Matrix.mulVecSemilinear` is `Matrix.mulVecLin`. -/
@[simp]
theorem mulVecSemilinear_id (A : Matrix m n S) :
    A.mulVecSemilinear (RingHom.id S) = A.mulVecLin :=
  LinearMap.ext fun x ↦ by simp

/-- The map `x ↦ A σ(x)` sends the `j`-th standard basis vector to the `j`-th column of `A`. -/
theorem mulVecSemilinear_single_one [DecidableEq n] (A : Matrix m n S) (j : n) :
    A.mulVecSemilinear σ (Pi.single j 1) = A.col j := by
  have h : σ ∘ (Pi.single j 1 : n → R) = Pi.single j 1 := by
    ext i
    simp [Pi.single_apply, apply_ite σ]
  rw [mulVecSemilinear_apply, h, mulVec_single_one]

/-- The matrix of `x ↦ A σ(x)` in the standard basis is `A`. -/
@[simp]
theorem toMatrix_basisFun_mulVecSemilinear {R : Type*} [CommSemiring R] (σ : R →+* R)
    (A : Matrix n n R) :
    (Pi.basisFun R n).toMatrix (A.mulVecSemilinear σ ∘ Pi.basisFun R n) = A := by
  classical
  ext i j
  rw [Module.Basis.toMatrix_apply, Function.comp_apply, Pi.basisFun_apply,
    mulVecSemilinear_single_one, Pi.basisFun_repr, col_apply]

end Matrix
