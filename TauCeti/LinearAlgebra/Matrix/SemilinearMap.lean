/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Matrix.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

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
the standard basis is `A`. Every `σ`-semilinear map `Rⁿ → Sᵐ` arises in this way from its matrix.

A matrix equation `M g(X) - h(X') = Y`, where `g` and `h` are applied to the entries, is the family
of the equations `M g(x) - h(x') = y` for the columns. If `M` is invertible and `M g(Q) = h(Q)` for
a square matrix `Q` and two ring homomorphisms `g` and `h`, then `g (det Q)` and `h (det Q)` are
associated. For instance, `g` can be a Frobenius and `h` the identity or a restriction map.

## Main definitions

* `Matrix.mulVecSemilinear`: the semilinear map `x ↦ A σ(x)` of coordinate spaces.

## Main results

* `Matrix.mul_map_sub_map_eq_iff`: the equation `M g(X) - h(X') = Y` holds if and only if it holds
  for every column.
* `Matrix.associated_map_det_of_mul_map_eq`: the determinant of a solution of `M g(Q) = h(Q)`.
* `RingHom.twistedNorm_mul_map_iterate`: a semilinear intertwining relation persists
  under iteration.
* `LinearMap.repr_apply_eq_sum_toMatrix`: the coordinates of `Φ y` are `A` applied to `σ` of the
  coordinates of `y`.
* `LinearMap.repr_iterate_eq_twistedNorm`: the columns of the `n`-fold Frobenius norm of `A` are
  the coordinates of `Φ ^ n (e i)`.
* `LinearMap.twistedNorm_toMatrix_eq_diagonal`: if `Φ ^ r` is diagonal on `e`, the `r`-fold
  Frobenius norm of `A` is the corresponding diagonal matrix.
* `LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq`: a linear map with matrix `G` intertwines
  the semilinear maps with matrices `A` and `B` exactly when `G A = B σ(G)`.
* `LinearMap.sum_companion_mulVec_smul`: if `Φ ^ (n + 1) w = ∑ aᵢ Φ ^ i w`, then `Φ` acts on the
  linear combinations of `w, Φ w, …, Φ ^ n w` through the companion matrix with last column `a`.
* `Matrix.mulVecSemilinear_injective`: the map `x ↦ A σ(x)` is injective if `σ` and multiplication
  by `A` are.
* `LinearMap.mulVecSemilinear_toMatrix_basisFun`: a semilinear map `Φ : Rⁿ → Sᵐ` is `x ↦ A σ(x)` for
  its matrix `A` in the standard bases.
* `Matrix.span_range_mulVecSemilinear`: the map `x ↦ A σ(x)` and multiplication by `A` have the
  same span of values.
-/

public section

open Function Module

namespace LinearMap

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
    congrArg (fun A => A j i) (e.linearMap_toMatrix_mul_toMatrix f g (Φ ∘ e))
  have hr (j : κ) (i : ι) :
      (f.toMatrix (Ψ ∘ f) * (toMatrix e f g).map σ) j i = f.repr (Ψ (g (e i))) j := by
    simp only [repr_apply_eq_sum_toMatrix (Φ := Ψ), Matrix.mul_apply, Matrix.map_apply,
      toMatrix_apply]
  refine ⟨fun h ↦ Matrix.ext fun j i ↦ by rw [hl, hr, h], fun h ↦ ?_⟩
  have hcomp : g ∘ₛₗ Φ = Ψ ∘ₛₗ g := e.ext fun i ↦ f.ext_elem fun j ↦ by
    rw [comp_apply, comp_apply, ← hl, ← hr, h]
  exact LinearMap.congr_fun hcomp

/-- If `Φ ^ (n + 1) w = ∑ aᵢ Φ ^ i w`, then the map `x ↦ ∑ xᵢ Φ ^ i w` intertwines `x ↦ C σ(x)` with
`Φ`, where `C` is the companion matrix with last column `a`. If `w` is a cyclic vector, that is, if
`w, Φ w, …, Φ ^ n w` is a basis of `V`, this is `Φ` in coordinates. -/
theorem sum_companion_mulVec_smul {n : ℕ} {a : Fin (n + 1) → R} (Φ : V →ₛₗ[σ] V) {w : V}
    (hw : ∑ i, a i • Φ^[i] w = Φ^[n + 1] w) (x : Fin (n + 1) → R) :
    ∑ i, (Matrix.companion a).mulVec (σ ∘ x) i • Φ^[i] w = Φ (∑ i, x i • Φ^[i] w) := by
  rw [map_sum, Fin.sum_univ_castSucc (n := n) (fun i ↦ Φ (x i • Φ^[i] w))]
  simp only [map_smulₛₗ, ← iterate_succ_apply', Fin.val_castSucc, Fin.val_last]
  rw [← hw, Finset.smul_sum, Fin.sum_univ_succ, Matrix.companion_mulVec_apply_zero,
    Fin.sum_univ_succ (n := n) (fun i ↦ σ (x (Fin.last n)) • a i • Φ^[i] w)]
  simp only [Matrix.companion_mulVec_apply_succ, Function.comp_apply, add_smul, mul_smul,
    Finset.sum_add_distrib, Fin.val_succ, smul_comm (a _)]
  exact add_left_comm ..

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

/-- If `σ` and multiplication by `A` are injective, then so is `x ↦ A σ(x)`. -/
theorem mulVecSemilinear_injective {σ : R →+* S} {A : Matrix m n S} (hσ : Function.Injective σ)
    (hA : Function.Injective A.mulVec) : Function.Injective (A.mulVecSemilinear σ) :=
  fun x y hxy ↦ hσ.comp_left (hA (by simpa only [mulVecSemilinear_apply] using hxy))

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

/-- The values of `x ↦ A σ(x)` span the range of multiplication by `A`, even if `σ` is not
surjective. -/
theorem span_range_mulVecSemilinear (A : Matrix m n S) :
    Submodule.span S (Set.range (A.mulVecSemilinear σ)) = LinearMap.range A.mulVecLin := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨σ ∘ x, by simp⟩
  · rw [range_mulVecLin]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, mulVecSemilinear_single_one σ A j⟩

/-- The matrix of `x ↦ A σ(x)` in the standard basis is `A`. -/
@[simp]
theorem toMatrix_basisFun_mulVecSemilinear {R : Type*} [CommSemiring R] (σ : R →+* R)
    (A : Matrix n n R) :
    (Pi.basisFun R n).toMatrix (A.mulVecSemilinear σ ∘ Pi.basisFun R n) = A := by
  classical
  ext i j
  rw [Module.Basis.toMatrix_apply, Function.comp_apply, Pi.basisFun_apply,
    mulVecSemilinear_single_one, Pi.basisFun_repr, col_apply]

/-- A matrix equation `M * g(X) - h(X') = Y`, where `g` and `h` are applied to the entries, is the
family of these equations for the columns of `X`, `X'` and `Y`. -/
theorem mul_map_sub_map_eq_iff {m n J R S : Type*} [Fintype n] [NonUnitalNonAssocRing S]
    {M : Matrix m n S} {X : Matrix n J R} {Y : Matrix m J S} {X' : Matrix m J R} {g h : R → S} :
    M * X.map g - X'.map h = Y ↔ ∀ j, M *ᵥ (g ∘ X.col j) - h ∘ X'.col j = Y.col j := by
  rw [← col_inj, funext_iff]
  simp only [col_sub, Pi.sub_apply, col_mul_eq_mulVec_col, col_map]

/-- If a square matrix `Q` satisfies `M * g(Q) = h(Q)` for an invertible matrix `M` and two ring
homomorphisms `g` and `h`, then `h (det Q)` and `g (det Q)` are associated. -/
theorem associated_map_det_of_mul_map_eq {R S κ : Type*} [CommRing R] [CommRing S] [Fintype κ]
    [DecidableEq κ] {g h : R →+* S} {M : Matrix κ κ S} (hM : IsUnit M) {Q : Matrix κ κ R}
    (hQ : M * Q.map g = Q.map h) : Associated (h Q.det) (g Q.det) := by
  rw [h.map_det, g.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← hQ, det_mul]
  exact associated_unit_mul_left _ _ ((isUnit_iff_isUnit_det M).1 hM)

end Matrix

namespace LinearMap

/-- Every `σ`-semilinear map `Φ : Rⁿ → Sᵐ` is `x ↦ A σ(x)` for its matrix `A` in the standard
bases. -/
@[simp]
theorem mulVecSemilinear_toMatrix_basisFun {R S m n : Type*} [Semiring R] [CommSemiring S]
    [Fintype n] [Finite m] {σ : R →+* S} (Φ : (n → R) →ₛₗ[σ] (m → S)) :
    ((Pi.basisFun S m).toMatrix (Φ ∘ Pi.basisFun R n)).mulVecSemilinear σ = Φ := by
  classical
  refine (Pi.basisFun R n).ext fun j ↦ funext fun i ↦ ?_
  simp [Matrix.mulVecSemilinear_single_one, Basis.toMatrix_apply, -Matrix.mulVecSemilinear_apply]

end LinearMap

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

open MonoidHom in
/-- A rectangular intertwiner of semilinear systems intertwines their iterates, with
the coefficients replaced by twisted norms and the endomorphism iterated. -/
theorem RingHom.twistedNorm_mul_map_iterate {R : Type*} [Semiring R] (σ : R →+* R)
    {A : Matrix α α R} {B : Matrix β β R} {X : Matrix α β R}
    (h : A * X.map σ = X * B) (d : ℕ) :
    twistedNorm σ.mapMatrix.toMonoidHom d A * X.map σ^[d] =
      X * twistedNorm σ.mapMatrix.toMonoidHom d B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [twistedNorm_succ, twistedNorm_succ, Matrix.mul_assoc,
      Function.iterate_succ', ← Matrix.map_map]
    simp only [RingHom.coe_toMonoidHom, RingHom.mapMatrix_apply]
    rw [← Matrix.map_mul, ih, Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
