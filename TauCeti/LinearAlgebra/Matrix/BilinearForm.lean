/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Group.Even
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Bilinear forms attached to matrices

Mathlib's `Matrix.toBilin'` reads a square matrix `M` over a commutative semiring `R` as the
bilinear form `(x, y) ↦ xᵀ M y` on `n → R`. This file records facts about these forms that
Mathlib lacks. The identity matrix gives the standard form `∑ i, x i * y i`, which takes the value
`1` on every standard basis vector, so over a nontrivial `R` it is alternating only when the index
type is empty (over the trivial semiring `1 = 0` and every form is alternating). Since the identity
matrix is symmetric and invertible, the standard form over a nontrivial `R` is in every positive
dimension a nondegenerate symmetric form that is not alternating, the model for the orthonormal
normal form of such forms.

In the other direction, `LinearMap.BilinForm.toMatrix` reads a bilinear form in a basis as its
Gram matrix. For a nondegenerate form, the Gram matrix in the `B`-dual basis is the inverse
transpose of the Gram matrix in the original basis; for a symmetric form it is the inverse Gram
matrix, which is how the dual of a lattice is described in coordinates. The `B`-dual basis itself
is obtained from the original basis by the inverse Gram matrix. Likewise, the
coordinates of a vector are recovered from its pairings with the basis vectors through the inverse
Gram matrix.

A linearly independent family is a basis of its span. Its Gram determinant therefore differs
from the Gram determinant in any other finite basis of the span by a unit square, even when
the restricted form is degenerate. An isometry
`Matrix.toBilin' G ≅ Matrix.toBilin' G'` turns a family with Gram matrix `G` into one with Gram
matrix `G'` and the same span.

Suppose two finite families indexed by the same type have Gram matrices `c • A` and `c • A'`
and are both left-orthogonal to a common submodule `T`. If `c`, `det A` and `det A'` are
non-zero-divisors, adjoining `T` to their spans gives two submodules whose Gram determinants
in any finite bases are `q * det A` and `q * det A'` up to unit squares, with the same scalar
`q`. The block determinants need not be units, and `T` need not be free.

Gram determinants transform by the square of the coordinate-map determinant, and reindexing a
basis does not change them. Consequently, the Gram determinants of equivalent bilinear forms, in
any finite bases, differ by the square of a unit and their product is a square, without symmetry
or nondegeneracy assumptions. A linear map that carries one symmetric form to another only modulo
`a * r`, with `2 ∣ r`, still relates the two Gram determinants: a square times the determinant
of the target form equals a factor in `1 + 2rR` times the determinant of the source form,
provided the source form has a Gram matrix `G` with a partner `H` satisfying `G * H = a • 1` and a
parity condition holds.

Pullback along a rectangular matrix preserves alternation over a commutative semiring. Over a
commutative ring, alternation is equivalent to skew-symmetry together with a zero diagonal;
the diagonal condition remains necessary in characteristic two. In a basis, the Gram matrix of an
alternating form is `Z - Zᵀ`, with `Z` its strictly upper triangular part; in particular it is
skew-symmetric with zero diagonal.

A ring homomorphism `f` carries the value of `Matrix.toBilin' A` at `v` and `w` to the value of
`Matrix.toBilin' (A.map f)` at `f ∘ v` and `f ∘ w`. Hence, for an algebra `A` over `R`, the scalar
extension of the form of a matrix over `R` is the form of the image of this matrix over `A`, in the
coordinates `A ⊗[R] (n → R) ≃ (n → A)`.

## Main results

* `RingHom.map_toBilin'_apply`: a ring homomorphism commutes with evaluating the form of a matrix.
* `Matrix.baseChange_toBilin'_apply`: the scalar extension of the form of a matrix is the form of
  the image of the matrix.
* `Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp`: two square matrices are equal if their
  bilinear pairings agree on a family whose images under an injective ring homomorphism span the
  extended coordinate space.
* `Matrix.isAlt_toBilin'_transpose_mul_mul`: rectangular pullback preserves alternation.
* `Matrix.sum_sum_transpose_mul_mul_smul_apply`: a bilinear map summed against the entries of
  `Wᵀ A W` on vectors `eₖ` is the bilinear map summed against the entries of `A` on the vectors
  `∑ₖ Wᵢₖ eₖ`.
* `Matrix.isAlt_toBilin'_iff`: alternation is skew-symmetry and a zero diagonal over any
  commutative ring.
* `Matrix.isAlt_toBilin'_units_smul_iff`: scaling a matrix by a unit preserves alternation of its
  form.
* `Matrix.isAlt_toBilin'_one_iff`: for `R` nontrivial, the standard form on `n → R` is alternating
  exactly when `n` is empty.
* `Matrix.equivalent_toBilin'_iff_exists_mul_mul_transpose_eq`: the forms of two matrices are
  isometric exactly when the matrices are congruent by an invertible matrix.
* `Matrix.toBilin_apply_basis`, `Matrix.toBilin_one_apply`, `Matrix.nondegenerate_toBilin_one`,
  `Matrix.toBilin_one_apply_self_nonneg`: evaluation on basis vectors, coordinate dot-product
  formula, nondegeneracy, and diagonal nonnegativity for the identity-matrix form in a finite basis.
* `Matrix.forall_toBilin'_apply_eq_mul_iff`: the form of `D` satisfies `B y x = ε * B x y` exactly
  when `Dᵀ = ε D`.
* `TauCeti.isUnit_det_hyperbolic`: the hyperbolic plane `!![0, 1; 1, 0]` is unimodular over every
  commutative ring.
* `LinearMap.BilinForm.toMatrix_dualBasis`: the Gram matrix of a nondegenerate form in a `B`-dual
  basis is the inverse transpose of its Gram matrix in the original basis.
* `LinearMap.BilinForm.det_toMatrix_dualBasis_mul_det_toMatrix`: the Gram determinants of a
  nondegenerate form in a basis and in its `B`-dual basis are inverse to each other.
* `LinearMap.BilinForm.dualBasis_apply_eq_sum_inv_toMatrix_smul`: the `B`-dual basis is obtained
  from the basis by the inverse Gram matrix.
* `LinearMap.repr_eq_sum_inv_toMatrix₂_mul_apply` and
  `LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply`: the coordinates of a
  vector in a basis are its pairings with the basis, contracted against the inverse Gram matrix.
* `LinearMap.BilinForm.separatingLeft_of_toMatrix_mul_eq_smul` and
  `LinearMap.BilinForm.nondegenerate_of_toMatrix_mul_eq_smul`: a form whose Gram matrix has a right
  inverse up to a non-zero-divisor is left-separating over any commutative semiring, and
  nondegenerate over any commutative ring.
* `LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero`: over a domain, a form on `n → R`
  is nondegenerate exactly when the determinant of its Gram matrix is nonzero.
* `LinearMap.BilinForm.apply_inv_toMatrix'_mulVec`: pairing with the inverse Gram matrix applied
  to `y` is the dot product with `y`.
* `LinearMap.BilinForm.toMatrix_collectedBasis`: the Gram matrix of a form in a basis collected
  from a pairwise orthogonal internal direct sum is block diagonal, with the Gram matrices of the
  summands as blocks.
* `LinearMap.BilinForm.exists_basis_toMatrix_mul_toMatrix_eq_smul_of_isInternal`: Gram matrices
  of two forms on the summands of an orthogonal internal direct sum that multiply to `c • 1` give
  Gram matrices on the whole module with the same product; the same holds for the restrictions to
  the supremum of a finite subfamily that is independent and orthogonal for both forms
  (`LinearMap.BilinForm.exists_basis_restrict_biSup_toMatrix_mul_toMatrix_eq_smul`).
* `LinearMap.BilinForm.equivalent_iff_equivalent_of_toMatrix_mul_eq_smul`: if the Gram matrices of
  `B` and `D` in some basis multiply to `c • 1`, for a non-zero-divisor `c`, then `D` is determined
  up to isometry by `B` and conversely: such pairs `(B₁, D₁)` and `(B₂, D₂)` have `B₁ ≅ B₂` exactly
  when `D₁ ≅ D₂`. On a lattice `D` is the form `c B⁻¹`, read on the dual lattice, so this compares
  isometry classes of lattices with those of their `c`-scaled duals.
* `LinearMap.BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt`: an alternating form has a Gram
  matrix of the form `Z - Zᵀ`.
* `LinearMap.BilinForm.toMatrix_eq_toMatrix₂`: the Gram matrix of a bilinear form is its matrix
  as a bilinear map, with the same basis in both arguments.
* `LinearMap.BilinForm.det_toMatrix_comp`, `LinearMap.BilinForm.det_toMatrix_eq_det_sq_mul_det`:
  the Gram determinant under a linear map and under a change of basis.
* `LinearMap.BilinForm.toMatrix_reindex`, `LinearMap.BilinForm.det_toMatrix_reindex`: reindexing
  a basis reindexes the Gram matrix and keeps its determinant.
* `LinearMap.BilinForm.Equivalent.exists_det_eq_unit_sq_mul_det`: equivalent forms have Gram
  determinants differing by a unit square, in any finite bases.
* `LinearMap.BilinForm.Equivalent.isSquare_det_mul_det`: hence the product of their Gram
  determinants is a square.
* `LinearMap.BilinForm.isSquare_det_toMatrix_iff`: whether a Gram determinant is a square does not
  depend on the basis.
* `LinearMap.BilinForm.IsSymm.exists_sq_mul_det_toMatrix_eq_of_dvd_sub`: Gram determinants under
  an approximate isometry agree up to a square and a factor in `1 + 2rR`.
* `LinearMap.BilinForm.exists_span_range_eq_of_equivalent_toBilin'`: an isometry of Gram forms
  replaces a family by another of the prescribed Gram matrix with the same span.
* `LinearMap.BilinForm.exists_det_toMatrix_eq_unit_sq_mul_det_of_eq_span`: the Gram determinant
  of a linearly independent family agrees up to a unit square with that of its span in any
  finite basis.
* `LinearMap.BilinForm.exists_det_toMatrix_eq_unit_sq_mul_det_mul_of_eq_sup` and
  `LinearMap.BilinForm.isSquare_mul_det_mul_det_of_eq_span`: for blocks `c • A` and `c • A'`
  left-orthogonal to the same submodule, assume `c`, `det A` and `det A'` are non-zero-divisors.
  The Gram determinants of the sums are `q * det A` and `q * det A'` up to unit squares for
  a common `q`, so the square test on `u * det A * det A'` passes to the sums.
-/

public section

universe u

namespace RingHom

variable {R S n : Type*} [CommSemiring R] [CommSemiring S] [Fintype n] [DecidableEq n]

/-- A ring homomorphism `f` carries the value of the form `Matrix.toBilin' A` at `v` and `w` to the
value of `Matrix.toBilin' (A.map f)` at `f ∘ v` and `f ∘ w`. -/
theorem map_toBilin'_apply (f : R →+* S) (A : Matrix n n R) (v w : n → R) :
    f (Matrix.toBilin' A v w) = Matrix.toBilin' (A.map f) (f ∘ v) (f ∘ w) := by
  simpa only [Matrix.toBilin'_apply'] using f.map_dotProduct_mulVec A v w

end RingHom

open scoped TensorProduct in
/-- **Base change of the form of a matrix.** In the coordinates `A ⊗[R] (n → R) ≃ (n → A)`, the base
change of the form of a matrix `M` over `R` is the form of the image of `M` over `A`. -/
theorem Matrix.baseChange_toBilin'_apply {R A n : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [Fintype n] [DecidableEq n] (M : Matrix n n R) (x y : A ⊗[R] (n → R)) :
    (toBilin' M).baseChange A x y = toBilin' (M.map (algebraMap R A))
      (TensorProduct.piScalarRight R A A n x) (TensorProduct.piScalarRight R A A n y) := by
  induction x with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b w =>
      rw [TensorProduct.piScalarRight_tmul_eq_smul, TensorProduct.piScalarRight_tmul_eq_smul,
        map_smul, map_smul, LinearMap.smul_apply, ← RingHom.map_toBilin'_apply,
        LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, smul_eq_mul, smul_eq_mul]
      ring

/-- The flip of the bilinear form of a matrix is the bilinear form of its transpose. -/
theorem Matrix.flip_toBilin' {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) : (toBilin' A).flip = toBilin' A.transpose :=
  LinearMap.BilinForm.toMatrix'.injective <| by
    ext i j
    simp [LinearMap.BilinForm.toMatrix'_apply, toBilin'_single]

namespace LinearMap.BilinForm

open Matrix Module

/-- A bilinear form whose Gram matrix in some finite basis has a right inverse up to a
non-zero-divisor `c` is left-separating, over any commutative semiring. -/
theorem separatingLeft_of_toMatrix_mul_eq_smul {R M n : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype n] [DecidableEq n] (B : LinearMap.BilinForm R M) (b : Basis n R M)
    {H : Matrix n n R} {c : R} (hc : c ∈ nonZeroDivisors R) (hH : B.toMatrix b * H = c • 1) :
    B.SeparatingLeft := by
  intro x hx
  apply b.repr.injective
  ext i
  have h0 : (b.repr x) ᵥ* B.toMatrix b = 0 := by
    ext j
    have hj := hx (b j)
    rw [apply_eq_dotProduct_toMatrix_mulVec b, dotProduct_mulVec] at hj
    simpa [dotProduct, Finsupp.single_apply] using hj
  have h1 : (b.repr x) ᵥ* (B.toMatrix b * H) = 0 := by
    rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
  rw [hH, Matrix.vecMul_smul, Matrix.vecMul_one] at h1
  have hi : c * b.repr x i = 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h1 i
  simpa using mem_nonZeroDivisors_iff_left.mp hc (b.repr x i) hi

end LinearMap.BilinForm

namespace Matrix

/-- Two square matrices over a non-associative semiring `R` are equal if their bilinear pairings
`v x ⬝ᵥ (A *ᵥ v y)` agree on a family `v : X → (m → R)` whose images under an injective ring
homomorphism `φ : R →+* K` into a commutative semiring `K` span `m → K`. -/
theorem eq_of_dotProduct_mulVec_eq_of_span_range_comp {R K m X : Type*} [NonAssocSemiring R]
    [CommSemiring K] [Fintype m] {φ : R →+* K} (hφ : Function.Injective φ) {v : X → m → R}
    (hspan : Submodule.span K (Set.range fun x ↦ φ ∘ v x) = ⊤) {A B : Matrix m m R}
    (h : ∀ x y, v x ⬝ᵥ (A *ᵥ v y) = v x ⬝ᵥ (B *ᵥ v y)) : A = B := by
  classical
  refine Matrix.map_injective hφ ((Matrix.toLinearMap₂' K).injective <|
    LinearMap.ext_on_range hspan fun x ↦ LinearMap.ext_on_range hspan fun y ↦ ?_)
  simp only [toLinearMap₂'_apply', ← RingHom.map_dotProduct_mulVec, h x y]

/-- Over a nontrivial commutative semiring `R`, the standard form `∑ i, x i * y i` on `n → R` is
alternating only when `n` is empty: it takes the value `1 ≠ 0` on every standard basis vector. -/
@[simp]
theorem isAlt_toBilin'_one_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    [Nontrivial R] : (toBilin' (1 : Matrix n n R)).IsAlt ↔ IsEmpty n := by
  refine ⟨fun h => ⟨fun i => by simpa using h (Pi.single i 1)⟩, fun hn x => ?_⟩
  simp [Subsingleton.elim x 0]

/-- Evaluating `Matrix.toBilin b A` on basis vectors `b i` and `b j` recovers the matrix entry
`A i j`. -/
theorem toBilin_apply_basis {n R M : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis n R M) (A : Matrix n n R) (i j : n) :
    Matrix.toBilin b A (b i) (b j) = A i j := by
  rw [← LinearMap.BilinForm.toMatrix_apply b, LinearMap.BilinForm.toMatrix_toBilin]

/-- The standard bilinear form attached to the identity matrix in a finite basis `b` evaluates to
the coordinate dot product `∑ i, b.repr x i * b.repr y i`. -/
theorem toBilin_one_apply {n R M : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis n R M) (x y : M) :
    Matrix.toBilin b (1 : Matrix n n R) x y = ∑ i, b.repr x i * b.repr y i := by
  simp only [Matrix.toBilin_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The standard bilinear form attached to the identity matrix in a finite basis is
nondegenerate. -/
theorem nondegenerate_toBilin_one {n R M : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis n R M) :
    (Matrix.toBilin b (1 : Matrix n n R)).Nondegenerate := by
  have hsep := (Matrix.toBilin b (1 : Matrix n n R)).separatingLeft_of_toMatrix_mul_eq_smul
    b (H := 1) (one_mem _) (by simp)
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    rw [((Matrix.isSymm_toBilin_iff_isSymm b).mpr Matrix.isSymm_one).eq]
    exact hy x⟩

/-- The bilinear form with matrix `D` satisfies `B y x = ε * B x y` exactly when `Dᵀ = ε D`. -/
theorem forall_toBilin'_apply_eq_mul_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    {D : Matrix n n R} {ε : R} :
    (∀ x y, toBilin' D y x = ε * toBilin' D x y) ↔ Dᵀ = ε • D := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using h (Pi.single i 1) (Pi.single j 1),
    fun h x y ↦ ?_⟩
  simpa [toBilin'_apply'] using
    apply_comp_dotProduct_mulVec (σ := RingHom.id R) (fun _ ↦ rfl) (by simpa using h) y x

/-- Over a linearly ordered commutative semiring satisfying `ExistsAddOfLE` (in particular any
linearly ordered commutative ring), the identity-matrix bilinear form in a finite basis has
nonnegative diagonal values. -/
theorem toBilin_one_apply_self_nonneg {n R M : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    [LinearOrder R] [IsOrderedRing R] [ExistsAddOfLE R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis n R M) (x : M) :
    0 ≤ Matrix.toBilin b (1 : Matrix n n R) x x := by
  rw [toBilin_one_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

section BilinearAlternation

variable {R I : Type*} [CommSemiring R] [DecidableEq I] [Fintype I]

/-- In any finite basis, the bilinear form of a matrix is alternating exactly when its
coordinate form is alternating. -/
theorem isAlt_toBilin_iff {M : Type*} [AddCommMonoid M] [Module R M]
    (b : Module.Basis I R M) (A : Matrix I I R) :
    (Matrix.toBilin b A).IsAlt ↔ A.toBilin'.IsAlt := by
  have h (x : M) : Matrix.toBilin b A x x = A.toBilin' (b.equivFun x) (b.equivFun x) := by
    rw [Matrix.toBilin_apply, Matrix.toBilin'_apply, Module.Basis.equivFun_apply]
  refine ⟨fun hA x ↦ ?_, fun hA x ↦ (h x).trans (hA _)⟩
  obtain ⟨y, rfl⟩ := b.equivFun.surjective x
  exact (h y).symm.trans (hA y)

/-- Pulling back an alternating matrix form along a rectangular matrix preserves alternation. -/
theorem isAlt_toBilin'_transpose_mul_mul {J : Type*} [DecidableEq J] [Fintype J]
    {Λ : Matrix I I R} (hΛ : Λ.toBilin'.IsAlt) (E : Matrix I J R) :
    (Eᵀ * Λ * E).toBilin'.IsAlt := by
  rw [← Matrix.toBilin'_comp]
  intro x
  rw [LinearMap.BilinForm.comp_apply, hΛ.self_eq_zero]

/-- Scaling a matrix by a unit does not change whether its bilinear form is alternating; the matrix
case of `LinearMap.BilinForm.isAlt_units_smul_iff`. -/
@[simp]
theorem isAlt_toBilin'_units_smul_iff (u : Rˣ) (Λ : Matrix I I R) :
    (u • Λ).toBilin'.IsAlt ↔ Λ.toBilin'.IsAlt := by
  rw [Units.smul_def, map_smul, ← Units.smul_def, LinearMap.BilinForm.isAlt_units_smul_iff]

/-- Every diagonal entry of an alternating matrix form is zero, over any commutative semiring. -/
theorem apply_self_eq_zero_of_isAlt_toBilin' {Λ : Matrix I I R}
    (hΛ : Λ.toBilin'.IsAlt) (i : I) : Λ i i = 0 := by
  simpa using hΛ.self_eq_zero (Pi.single i 1)

end BilinearAlternation

section BilinearSum

/-- Summing a bilinear map `B` against the entries of `Wᵀ A W` on a family of vectors `e` is
summing it against the entries of `A` on the vectors `∑ₖ Wᵢₖ eₖ`. -/
theorem sum_sum_transpose_mul_mul_smul_apply {R M N I J : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype I] [Fintype J]
    (A : Matrix I I R) (W : Matrix I J R) (B : M →ₗ[R] M →ₗ[R] N) (e : J → M) :
    ∑ k, ∑ l, (Wᵀ * A * W) k l • B (e k) (e l) =
      ∑ i, ∑ j, A i j • B (∑ k, W i k • e k) (∑ l, W j l • e l) := by
  simpa only [transpose_transpose, transpose_apply, LinearMap.apply_sum_smul_sum_smul,
    smul_smul] using (sum_sum_smul_congruence Wᵀ A (fun k l ↦ B (e k) (e l))).symm

end BilinearSum

section BilinearAlternationRing

variable {R I : Type*} [CommRing R] [DecidableEq I] [Fintype I]

/-- Transposing the arguments of an alternating matrix form negates its entry. -/
theorem neg_apply_eq_of_isAlt_toBilin' {Λ : Matrix I I R} (hΛ : Λ.toBilin'.IsAlt) (i j : I) :
    -Λ i j = Λ j i := by
  simpa using hΛ.neg_eq (Pi.single i 1) (Pi.single j 1)

/-- The matrix of an alternating form is the negative of its transpose in every characteristic. -/
theorem transpose_eq_neg_of_isAlt_toBilin' {Λ : Matrix I I R}
    (hΛ : Λ.toBilin'.IsAlt) : Λᵀ = -Λ := by
  ext i j
  exact (neg_apply_eq_of_isAlt_toBilin' hΛ i j).symm

/-- Alternation is equivalent to skew-symmetry together with vanishing diagonal. The diagonal
condition is essential in characteristic two. -/
theorem isAlt_toBilin'_iff (Λ : Matrix I I R) :
    Λ.toBilin'.IsAlt ↔ Λᵀ = -Λ ∧ ∀ i, Λ i i = 0 := by
  refine ⟨fun h ↦ ⟨transpose_eq_neg_of_isAlt_toBilin' h,
    apply_self_eq_zero_of_isAlt_toBilin' h⟩, ?_⟩
  rintro ⟨ht, hd⟩
  refine LinearMap.IsAlt.of_add_eq_zero_of_span_eq_top (ω := Λ.toBilin') (Pi.basisFun R I).span_eq
    (fun x y ↦ ?_) ?_
  · rw [toBilin'_apply', toBilin'_apply', dotProduct_mulVec y, ← mulVec_transpose, ht, neg_mulVec,
      neg_dotProduct, dotProduct_comm (Λ *ᵥ y), add_neg_cancel]
  · rintro _ ⟨i, rfl⟩
    simp [hd]

end BilinearAlternationRing

section Congruence

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- **Isometric matrix forms are congruent matrices.** The forms `xᵀ A y` and `xᵀ A' y` on `n → R`
are isometric exactly when `g A gᵀ = A'` for an invertible matrix `g`. An isometry from the form of
`A'` to that of `A` with matrix `Q` gives `Qᵀ A Q = A'`, so `g = Qᵀ`; conversely `g` gives the
isometry `x ↦ gᵀ x`. -/
theorem equivalent_toBilin'_iff_exists_mul_mul_transpose_eq {A A' : Matrix n n R} :
    (toBilin' A).Equivalent (toBilin' A') ↔
      ∃ g : GL n R, (g : Matrix n n R) * A * (g : Matrix n n R)ᵀ = A' := by
  constructor
  · rintro ⟨e⟩
    set P := LinearMap.toMatrix' (e.toLinearEquiv : (n → R) →ₗ[R] n → R)
    set Q := LinearMap.toMatrix' (e.toLinearEquiv.symm : (n → R) →ₗ[R] n → R)
    have hPQ : Pᵀ * Qᵀ = 1 := by
      rw [← transpose_mul, ← LinearMap.toMatrix'_comp]
      simp
    have hQP : Qᵀ * Pᵀ = 1 := by
      rw [← transpose_mul, ← LinearMap.toMatrix'_comp]
      simp
    have hc : (toBilin' A).comp (e.toLinearEquiv.symm : (n → R) →ₗ[R] n → R)
        e.toLinearEquiv.symm = toBilin' A' := LinearMap.ext₂ fun x y ↦ by
      rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, ← e.map_app,
        ← LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    have h := congrArg LinearMap.BilinForm.toMatrix' hc
    rw [LinearMap.BilinForm.toMatrix'_comp, LinearMap.BilinForm.toMatrix'_toBilin',
      LinearMap.BilinForm.toMatrix'_toBilin'] at h
    exact ⟨⟨Qᵀ, Pᵀ, hQP, hPQ⟩, by rwa [Units.val_mk, transpose_transpose]⟩
  · rintro ⟨g, rfl⟩
    have hT {a b : GL n R} (h : a * b = 1) : (b : Matrix n n R)ᵀ * (a : Matrix n n R)ᵀ = 1 := by
      rw [← transpose_mul, ← Units.val_mul, h, Units.val_one, transpose_one]
    let f : (n → R) ≃ₗ[R] n → R := toLin'OfInv (hT (mul_inv_cancel g)) (hT (inv_mul_cancel g))
    have hfg : (f : (n → R) →ₗ[R] n → R) = (g : Matrix n n R)ᵀ.mulVecLin :=
      LinearMap.ext fun v ↦ funext fun i ↦ by
        rw [LinearEquiv.coe_toLinearMap, toLin'OfInv_apply, mulVecLin_apply]
    have hf : (toBilin' A).comp (f : (n → R) →ₗ[R] n → R) f =
        toBilin' ((g : Matrix n n R) * A * (g : Matrix n n R)ᵀ) := by
      rw [hfg, toBilin'_comp, transpose_transpose]
    exact ⟨hf ▸ LinearMap.BilinForm.isometryEquivOfCompLinearEquiv (toBilin' A) f⟩

end Congruence

end Matrix

namespace TauCeti

open Matrix

/-- The hyperbolic plane `U` is unimodular. -/
theorem isUnit_det_hyperbolic {R : Type*} [CommRing R] :
    IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R).det := by
  simp [det_fin_two_of]

end TauCeti

namespace LinearMap.BilinForm

open Matrix Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a nondegenerate bilinear form in the `B`-dual basis of `b` is the inverse of
the transpose of its Gram matrix in `b`. For a symmetric form this is the inverse Gram matrix. -/
theorem toMatrix_dualBasis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (b : Basis ι K V) :
    toMatrix (B.dualBasis hB b) B = (toMatrix b B)ᵀ⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  ext i j
  calc (toMatrix (B.dualBasis hB b) B * (toMatrix b B)ᵀ) i j
      = ∑ k, B (b j) (b k) • B (B.dualBasis hB b i) (B.dualBasis hB b k) := by
        simp only [Matrix.mul_apply, toMatrix_apply, transpose_apply, smul_eq_mul, mul_comm]
    _ = (1 : Matrix ι ι K) i j := by
        rw [sum_apply_smul_apply_dualBasis B hB b, apply_dualBasis_left, Matrix.one_apply]
        simp only [eq_comm]

/-- The Gram determinants of a nondegenerate bilinear form in a basis and in its `B`-dual basis
are inverse to each other. -/
theorem det_toMatrix_dualBasis_mul_det_toMatrix (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (b : Basis ι K V) : (toMatrix (B.dualBasis hB b) B).det * (toMatrix b B).det = 1 := by
  rw [toMatrix_dualBasis, det_nonsing_inv, det_transpose,
    Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.mpr ((nondegenerate_iff_det_ne_zero b).mp hB))]

/-- **The dual basis through the inverse Gram matrix**: the `i`-th vector of the `B`-dual basis
of `b` is `∑ⱼ (G⁻¹)ᵢⱼ bⱼ`, where `G = (B (b i) (b j))` is the Gram matrix of `B` in `b`. -/
theorem dualBasis_apply_eq_sum_inv_toMatrix_smul (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (b : Basis ι K V) (i : ι) :
    B.dualBasis hB b i = ∑ j, (toMatrix b B)⁻¹ i j • b j := by
  -- Expand `B.dualBasis hB b i` in `b`: its coefficients are entries of the Gram matrix of the
  -- dual basis, which is the inverse transpose of the Gram matrix in `b`.
  conv_lhs => rw [← sum_apply_dualBasis_smul hB b (B.dualBasis hB b i)]
  simp_rw [← toMatrix_apply, toMatrix_dualBasis, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_apply]

/-- **Coordinates from pairings.** For a bilinear pairing `B : M₁ →ₗ[R] M₂ →ₗ[R] R` whose Gram
matrix `G = toMatrix₂ b₁ b₂ B` in finite bases `b₁`, `b₂` has unit determinant, the `k`-th
coordinate of `v : M₂` in `b₂` is `∑ l, G⁻¹ k l * B (b₁ l) v`. -/
theorem _root_.LinearMap.repr_eq_sum_inv_toMatrix₂_mul_apply {R M₁ M₂ ι : Type*} [CommRing R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [Fintype ι] [DecidableEq ι]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] R) (b₁ : Basis ι R M₁) (b₂ : Basis ι R M₂)
    (hB : IsUnit (LinearMap.toMatrix₂ b₁ b₂ B).det) (v : M₂) (k : ι) :
    b₂.repr v k = ∑ l, (LinearMap.toMatrix₂ b₁ b₂ B)⁻¹ k l * B (b₁ l) v := by
  set G := LinearMap.toMatrix₂ b₁ b₂ B
  have hG : (fun l ↦ B (b₁ l) v) = G *ᵥ b₂.repr v := by
    ext l
    rw [apply_eq_dotProduct_toMatrix₂_mulVec b₁ b₂]
    simp [G, dotProduct, Finsupp.single_apply]
  let := G.invertibleOfIsUnitDet hB
  simpa only [Matrix.mulVec_apply_eq_sum] using congrFun (Matrix.inv_mulVec_eq_vec hG).symm k

/-- **Coordinates from pairings.** For a nondegenerate bilinear form `B` over a field and a basis
`b`, the `k`-th coordinate of a vector `v` is `∑ l, B^(kl) B(b l, v)`, where `B^(kl)` is the
inverse of the Gram matrix `B_ij = B(b i, b j)`. -/
theorem Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply {K V ι : Type*} [Field K]
    [AddCommMonoid V] [Module K V] [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Basis ι K V) (v : V) (k : ι) :
    b.repr v k = ∑ l, (LinearMap.toMatrix₂ b b B)⁻¹ k l * B (b l) v :=
  B.repr_eq_sum_inv_toMatrix₂_mul_apply b b
    (isUnit_iff_ne_zero.2 ((LinearMap.nondegenerate_iff_det_ne_zero b).1 hB)) v k

/-- A bilinear form whose Gram matrix in some finite basis has a right inverse up to a
non-zero-divisor `c` is nondegenerate, over any commutative ring. -/
theorem nondegenerate_of_toMatrix_mul_eq_smul {R M n : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [Fintype n] [DecidableEq n] (B : LinearMap.BilinForm R M) (b : Basis n R M)
    {H : Matrix n n R} {c : R} (hc : c ∈ nonZeroDivisors R) (hH : B.toMatrix b * H = c • 1) :
    B.Nondegenerate := by
  -- For a finite square matrix over a commutative ring, left separation implies right separation.
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  rw [← nondegenerate_toMatrix_iff b, Matrix.nondegenerate_iff_separatingLeft,
    separatingLeft_toMatrix_iff]
  exact B.separatingLeft_of_toMatrix_mul_eq_smul b hc hH

/-- A bilinear form on `n → R` over a domain is nondegenerate if and only if the determinant of its
Gram matrix is nonzero. -/
theorem nondegenerate_iff_det_toMatrix'_ne_zero {R n : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] {B : LinearMap.BilinForm R (n → R)} :
    B.Nondegenerate ↔ (toMatrix' B).det ≠ 0 := by
  rw [← Matrix.nondegenerate_iff_det_ne_zero, nondegenerate_toMatrix'_iff]

/-- If the Gram matrix `A` of a bilinear form `B` on `n → R` has unit determinant, pairing with
`A⁻¹ y` is the dot product with `y`: `B (x, A⁻¹ y) = x ⬝ᵥ y`. -/
theorem apply_inv_toMatrix'_mulVec {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B : LinearMap.BilinForm R (n → R)} (hB : IsUnit (toMatrix' B).det) (x y : n → R) :
    B x ((toMatrix' B)⁻¹ *ᵥ y) = x ⬝ᵥ y := by
  simpa [mulVec_mulVec, mul_nonsing_inv _ hB] using
    Matrix.toBilin'_apply' (toMatrix' B) x ((toMatrix' B)⁻¹ *ᵥ y)

section CollectedBasis

open LinearMap (BilinForm)

variable {R : Type*} [CommSemiring R]

/-- **The Gram matrix of an orthogonal sum.** If `M` is the internal direct sum of submodules
`P i` which are pairwise orthogonal for `B`, the Gram matrix of `B` in the basis collected from
bases `d i` of the `P i` is block diagonal, with blocks the Gram matrices of the restrictions of
`B` to the `P i`. -/
theorem toMatrix_collectedBasis {M o : Type*} [AddCommMonoid M] [Module R M] [Fintype o]
    [DecidableEq o] {B : BilinForm R M} {P : o → Submodule R M} (hP : DirectSum.IsInternal P)
    (horth : ∀ i i', i ≠ i' → ∀ x ∈ P i, ∀ y ∈ P i', B x y = 0) {α : o → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (d : ∀ i, Basis (α i) R (P i)) :
    B.toMatrix (hP.collectedBasis d) =
      Matrix.blockDiagonal' fun i ↦ (B.restrict (P i)).toMatrix (d i) := by
  ext ⟨i, a⟩ ⟨i', a'⟩
  rw [toMatrix_apply, DirectSum.IsInternal.collectedBasis_coe]
  by_cases hii : i = i'
  · subst hii
    simp [Matrix.blockDiagonal'_apply_eq, toMatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hii]
    exact horth _ _ hii _ (d i a).property _ (d i' a').property

/-- If two forms are pairwise orthogonal across a family of submodules `P i` of which `M` is the
internal direct sum, and their Gram matrices in bases `d i` of the `P i` multiply to `c • 1`, then
so do their Gram matrices in the collected basis. -/
theorem toMatrix_collectedBasis_mul_toMatrix_collectedBasis {M o : Type*} [AddCommMonoid M]
    [Module R M] [Fintype o] [DecidableEq o] {B D : BilinForm R M} {P : o → Submodule R M}
    (hP : DirectSum.IsInternal P) (hB : ∀ i i', i ≠ i' → ∀ x ∈ P i, ∀ y ∈ P i', B x y = 0)
    (hD : ∀ i i', i ≠ i' → ∀ x ∈ P i, ∀ y ∈ P i', D x y = 0) {α : o → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (d : ∀ i, Basis (α i) R (P i)) {c : R}
    (hd : ∀ i, (B.restrict (P i)).toMatrix (d i) * (D.restrict (P i)).toMatrix (d i) = c • 1) :
    B.toMatrix (hP.collectedBasis d) * D.toMatrix (hP.collectedBasis d) = c • 1 := by
  rw [toMatrix_collectedBasis hP hB, toMatrix_collectedBasis hP hD, ← Matrix.blockDiagonal'_mul]
  simp only [hd]
  have := Matrix.blockDiagonal'_smul c (1 : ∀ i, Matrix (α i) (α i) R)
  rwa [Matrix.blockDiagonal'_one] at this

open scoped DirectSum in
/-- If two forms are pairwise orthogonal across a family of submodules `N i` of which `M` is the
internal direct sum, finitely many of them nonzero, and their Gram matrices in some basis of each
nonzero `N i` multiply to `c • 1`, then so do their Gram matrices in some basis of `M`. -/
theorem exists_basis_toMatrix_mul_toMatrix_eq_smul_of_isInternal {M : Type*} {o : Type u}
    [AddCommMonoid M] [Module R M] [DecidableEq o] {B D : BilinForm R M} {N : o → Submodule R M}
    (hN : DirectSum.IsInternal N) (hfin : {i | N i ≠ ⊥}.Finite)
    (hB : ∀ i i', i ≠ i' → ∀ x ∈ N i, ∀ y ∈ N i', B x y = 0)
    (hD : ∀ i i', i ≠ i' → ∀ x ∈ N i, ∀ y ∈ N i', D x y = 0) {c : R}
    (hd : ∀ i, N i ≠ ⊥ → ∃ (α : Type u) (_ : Fintype α) (_ : DecidableEq α) (d : Basis α R (N i)),
      (B.restrict (N i)).toMatrix d * (D.restrict (N i)).toMatrix d = c • 1) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (b : Basis β R M),
      B.toMatrix b * D.toMatrix b = c • 1 := by
  classical
  have : Finite {i // N i ≠ ⊥} := hfin.to_subtype
  have : Fintype {i // N i ≠ ⊥} := Fintype.ofFinite _
  choose α _ _ d hd using fun i : {i // N i ≠ ⊥} ↦ hd i i.property
  have hP : DirectSum.IsInternal fun i : {i // N i ≠ ⊥} ↦ N i :=
    DirectSum.isInternal_ne_bot_iff'.mpr hN
  refine ⟨_, inferInstance, inferInstance, hP.collectedBasis d,
    toMatrix_collectedBasis_mul_toMatrix_collectedBasis hP ?_ ?_ d hd⟩
  · exact fun i i' hii ↦ hB i i' fun h ↦ hii (Subtype.ext h)
  · exact fun i i' hii ↦ hD i i' fun h ↦ hii (Subtype.ext h)

/-- Suppose the finite subfamily `N i` indexed by `i ∈ s` is independent and pairwise orthogonal
for both `B` and `D`. If the Gram matrices multiply to `c • 1` in some basis of each selected
submodule, the same holds in some basis of their supremum. No condition is imposed outside `s`. -/
theorem exists_basis_restrict_biSup_toMatrix_mul_toMatrix_eq_smul {R M : Type*} {o : Type u}
    [CommRing R] [AddCommMonoid M] [Module R M] {B D : BilinForm R M} {N : o → Submodule R M}
    {s : Set o} (hs : s.Finite) (hN : iSupIndep fun i : s ↦ N i)
    (hB : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → ∀ x ∈ N i, ∀ y ∈ N i', B x y = 0)
    (hD : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → ∀ x ∈ N i, ∀ y ∈ N i', D x y = 0) {c : R}
    (hd : ∀ i ∈ s, ∃ (α : Type u) (_ : Fintype α) (_ : DecidableEq α) (d : Basis α R (N i)),
      (B.restrict (N i)).toMatrix d * (D.restrict (N i)).toMatrix d = c • 1) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (b : Basis β R ↥(⨆ i ∈ s, N i)),
      (B.restrict (⨆ i ∈ s, N i)).toMatrix b * (D.restrict (⨆ i ∈ s, N i)).toMatrix b =
        c • 1 := by
  classical
  have : Fintype s := hs.fintype
  choose α _ _ d hd using fun i : s ↦ hd i i.property
  set A := ⨆ i ∈ s, N i
  have hle (i : s) : N i ≤ A := le_biSup N i.property
  -- Transport the bases of the `N i` into `A`.
  let d' (i : s) : Basis (α i) R ((N i).comap A.subtype) :=
    (d i).map (Submodule.comapSubtypeEquivOfLe (hle i)).symm
  have hgram (F : BilinForm R M) (i : s) :
      ((F.restrict A).restrict ((N i).comap A.subtype)).toMatrix (d' i) =
        (F.restrict (N i)).toMatrix (d i) := by
    ext a a'
    simp only [toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply, d', Basis.map_apply,
      Submodule.comapSubtypeEquivOfLe_symm_apply]
  -- Over a ring the module structure supplies additive inverses for the direct-sum criterion.
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  have hP := DirectSum.isInternal_biSup_submodule_of_iSupIndep s hN
  refine ⟨_, inferInstance, inferInstance, hP.collectedBasis d',
    toMatrix_collectedBasis_mul_toMatrix_collectedBasis hP ?_ ?_ d' fun i ↦ ?_⟩
  · exact fun i i' hii x hx y hy ↦
      hB i i.property i' i'.property (fun h ↦ hii (Subtype.ext h)) _ hx _ hy
  · exact fun i i' hii x hx y hy ↦
      hD i i.property i' i'.property (fun h ↦ hii (Subtype.ext h)) _ hx _ hy
  · rw [hgram, hgram]
    exact hd i

end CollectedBasis

section Dual

open LinearMap (BilinForm)

variable {R M₁ M₂ ι κ : Type*} [CommRing R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- One direction of `LinearMap.BilinForm.equivalent_iff_equivalent_of_toMatrix_mul_eq_smul`. If
`e` is an isometry with matrix `P`, the contragredient map, with matrix the inverse transpose of
`P`, carries `D₁` to `D₂`. -/
private theorem Equivalent.of_toMatrix_mul_eq_smul {B₁ D₁ : BilinForm R M₁}
    {B₂ D₂ : BilinForm R M₂} (b₁ : Basis ι R M₁) (b₂ : Basis κ R M₂) {c : R}
    (hc : c ∈ nonZeroDivisors R) (h₁ : B₁.toMatrix b₁ * D₁.toMatrix b₁ = c • 1)
    (h₂ : B₂.toMatrix b₂ * D₂.toMatrix b₂ = c • 1) (h : B₁.Equivalent B₂) : D₁.Equivalent D₂ := by
  obtain ⟨e⟩ := h
  set P := LinearMap.toMatrix b₁ b₂ e.toLinearEquiv.toLinearMap
  set P' := LinearMap.toMatrix b₂ b₁ e.toLinearEquiv.symm.toLinearMap
  have hP'P : P' * P = 1 := by
    rw [← LinearMap.toMatrix_comp]
    simp
  have hPP' : P * P' = 1 := by
    rw [← LinearMap.toMatrix_comp]
    simp
  have hG : B₁.toMatrix b₁ = Pᵀ * B₂.toMatrix b₂ * P := by
    rw [← toMatrix_comp]
    congr 1
    ext x y
    simp [e.map_app]
  -- The candidate Gram matrix `P' * H₂ * P'ᵀ` of `D₂` pulled back is `D₁`'s, after cancelling `c`.
  have hX := Matrix.mul_mul_transpose_eq_of_mul_eq_smul_one hc hPP' hG h₁ h₂
  let f : M₁ ≃ₗ[R] M₂ := LinearEquiv.ofLinearMap (Matrix.toLin b₁ b₂ P'ᵀ) (Matrix.toLin b₂ b₁ Pᵀ)
    (by rw [← Matrix.toLin_mul, ← Matrix.transpose_mul, hPP', Matrix.transpose_one,
      Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, ← Matrix.transpose_mul, hP'P, Matrix.transpose_one,
      Matrix.toLin_one])
  have hf : D₂.comp f.toLinearMap f.toLinearMap = D₁ := by
    refine (toMatrix b₁).injective ?_
    rw [toMatrix_comp b₂, LinearEquiv.toLinearMap_ofLinearMap, LinearMap.toMatrix_toLin,
      Matrix.transpose_transpose, hX]
  exact ⟨{ toLinearEquiv := f, map_app' := fun x y ↦ by simpa using LinearMap.congr_fun₂ hf x y }⟩

/-- **Isometry classes of forms and of their scaled duals.** Let `c` be a non-zero-divisor, and
let `B₁, D₁` and `B₂, D₂` be bilinear forms whose Gram matrices in bases `b₁` and `b₂` multiply to
`c • 1`. Then `B₁` and `B₂` are isometric exactly when `D₁` and `D₂` are. On a lattice, `D` is
the form `c B⁻¹` transported from the dual lattice, so the isometry class of a nondegenerate form
determines that of its `c`-scaled dual and conversely. -/
theorem equivalent_iff_equivalent_of_toMatrix_mul_eq_smul {B₁ D₁ : BilinForm R M₁}
    {B₂ D₂ : BilinForm R M₂} (b₁ : Basis ι R M₁) (b₂ : Basis κ R M₂) {c : R}
    (hc : c ∈ nonZeroDivisors R) (h₁ : B₁.toMatrix b₁ * D₁.toMatrix b₁ = c • 1)
    (h₂ : B₂.toMatrix b₂ * D₂.toMatrix b₂ = c • 1) : B₁.Equivalent B₂ ↔ D₁.Equivalent D₂ :=
  ⟨Equivalent.of_toMatrix_mul_eq_smul b₁ b₂ hc h₁ h₂,
    Equivalent.of_toMatrix_mul_eq_smul b₁ b₂ hc ((Matrix.mul_eq_smul_one_comm hc).mp h₁)
      ((Matrix.mul_eq_smul_one_comm hc).mp h₂)⟩

end Dual

section Alternating

open LinearMap (BilinForm)

/-- The Gram matrix of an alternating bilinear form is of the form `Z - Zᵀ`. -/
theorem exists_toMatrix_eq_sub_transpose_of_isAlt {R M ι : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Basis ι R M) {D : BilinForm R M}
    (hD : D.IsAlt) : ∃ Z : Matrix ι ι R, D.toMatrix b = Z - Zᵀ := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine ⟨Matrix.of fun i j => if i < j then D (b i) (b j) else 0, ?_⟩
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [toMatrix_apply, Function.swap, h, h.not_gt]
  · simp [toMatrix_apply, hD.self_eq_zero]
  · simp [toMatrix_apply, Function.swap, h, h.not_gt, (LinearMap.IsAlt.neg hD (b j) (b i)).symm]

/-- The Gram matrix of an alternating form is skew-symmetric. -/
theorem IsAlt.transpose_toMatrix {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] {B : BilinForm R M} (hB : B.IsAlt) (b : Basis ι R M) :
    (toMatrix b B)ᵀ = -toMatrix b B := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, toMatrix_apply, toMatrix_apply,
    ← LinearMap.IsAlt.neg hB]

/-- The Gram matrix of an alternating form has zero diagonal. -/
theorem IsAlt.toMatrix_apply_self {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] {B : BilinForm R M} (hB : B.IsAlt) (b : Basis ι R M) (i : ι) :
    toMatrix b B i i = 0 := by
  rw [toMatrix_apply, hB.self_eq_zero]

end Alternating

/-! ### Gram determinants -/

section GramDeterminant

open LinearMap (BilinForm)

/-- The Gram matrix `BilinForm.toMatrix b B` of a bilinear form is its matrix
`LinearMap.toMatrix₂ b b B` as a bilinear map, with the basis `b` in both arguments. -/
theorem toMatrix_eq_toMatrix₂ {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (B : BilinForm R M) :
    BilinForm.toMatrix b B = LinearMap.toMatrix₂ b b B :=
  rfl

/-- Reindexing a basis reindexes the Gram matrix along the same equivalence. -/
theorem toMatrix_reindex {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : Basis ι R M) (e : ι ≃ κ)
    (B : BilinForm R M) :
    B.toMatrix (b.reindex e) = Matrix.reindex e e (B.toMatrix b) := by
  ext i j
  simp [toMatrix_apply]

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {B : BilinForm R M}

/-- Pulling back a bilinear form along a linear map multiplies its Gram determinant by the
square of the coordinate-map determinant. The source and target bases use the same arbitrary
finite index type; no symmetry or nondegeneracy is required. -/
theorem det_toMatrix_comp {N ι : Type*} [AddCommMonoid N] [Module R N]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (c : Basis ι R N)
    (C : BilinForm R N) (f : M →ₗ[R] N) :
    ((C.comp f f).toMatrix b).det =
      (LinearMap.toMatrix b c f).det ^ 2 * (C.toMatrix c).det := by
  rw [toMatrix_comp c b, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- A change of basis multiplies the Gram determinant by the square of the basis-change
matrix determinant. -/
theorem det_toMatrix_eq_det_sq_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι R M) (B : BilinForm R M) :
    (B.toMatrix c).det = (b.toMatrix c).det ^ 2 * (B.toMatrix b).det := by
  simpa only [comp_id_id, LinearMap.toMatrix_id_eq_basis_toMatrix] using
    det_toMatrix_comp c b B LinearMap.id

/-- Reindexing a basis does not change the Gram determinant. -/
@[simp]
theorem det_toMatrix_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (b : Basis ι R M) (e : ι ≃ ι') (B : BilinForm R M) :
    (B.toMatrix (b.reindex e)).det = (B.toMatrix b).det := by
  rw [toMatrix_reindex, Matrix.det_reindex_self]

/-- The Gram determinants of equivalent bilinear forms differ by the square of a unit. This
holds over any commutative ring, including for singular and nonsymmetric forms, in any
caller-provided finite bases; their index types need not be the same. -/
theorem Equivalent.exists_det_eq_unit_sq_mul_det {N ι κ : Type*} [AddCommMonoid N] [Module R N]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {C : BilinForm R N}
    (h : B.Equivalent C) (b : Basis ι R M) (c : Basis κ R N) :
    ∃ u : Rˣ, (B.toMatrix b).det = (u : R) ^ 2 * (C.toMatrix c).det := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨e⟩ := h
  -- Compare with `c` reindexed along `κ ≃ ι`, which exists since `M ≃ N` over a nontrivial ring.
  let c' := c.reindex (c.indexEquiv (b.map e.toLinearEquiv))
  have hform : B = C.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap := by
    ext x y
    simp [e.map_app]
  have hunit : IsUnit (LinearMap.toMatrix b c' e.toLinearEquiv.toLinearMap).det :=
    (LinearMap.isUnit_det_toMatrix_iff_bijective b c' e.toLinearEquiv.toLinearMap).mpr
      e.toLinearEquiv.bijective
  refine ⟨hunit.unit, ?_⟩
  conv_lhs => rw [hform]
  rw [det_toMatrix_comp b c', IsUnit.unit_spec, det_toMatrix_reindex]

/-- The product of Gram determinants of equivalent bilinear forms is a square. This holds over
any commutative ring, including for singular and nonsymmetric forms, in any caller-provided
finite bases; their index types need not be the same. -/
theorem Equivalent.isSquare_det_mul_det {N ι κ : Type*} [AddCommMonoid N] [Module R N]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {C : BilinForm R N}
    (h : B.Equivalent C) (b : Basis ι R M) (c : Basis κ R N) :
    IsSquare ((B.toMatrix b).det * (C.toMatrix c).det) := by
  obtain ⟨u, hu⟩ := h.exists_det_eq_unit_sq_mul_det b c
  exact ⟨u * (C.toMatrix c).det, by rw [hu]; ring⟩

/-- Whether the Gram determinant of a bilinear form is a square does not depend on the finite
basis: a change of basis multiplies it by the square of a unit. -/
theorem isSquare_det_toMatrix_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : Basis ι R M) (c : Basis κ R M) :
    IsSquare (B.toMatrix b).det ↔ IsSquare (B.toMatrix c).det := by
  obtain ⟨u, hu⟩ := (Equivalent.refl B).exists_det_eq_unit_sq_mul_det b c
  rw [hu]
  exact u.isUnit.isSquare_sq_mul_iff

/-- **Gram determinants under approximate isometries.** Let `B` and `C` be symmetric, and let `b₀`
be a finite basis of the domain of `C` whose Gram matrix times a matrix `H` is `a • 1`. Let `φ`
carry `C` to `B` modulo `a * r`, where `2 ∣ r`, and suppose that `H` has even diagonal or that `φ`
also carries the self-pairings modulo `2 * (a * r)`. Then in any bases of the same size, the Gram
determinants `d` of `B` and `d'` of `C` satisfy `c ^ 2 * d = (1 + 2 r t) * d'` for some `c` and
`t`. -/
theorem IsSymm.exists_sq_mul_det_toMatrix_eq_of_dvd_sub {N : Type*}
    [AddCommMonoid N] [Module R N] {C : BilinForm R N} (hB : B.IsSymm) (hC : C.IsSymm)
    {a r : R} (h2 : 2 ∣ r) {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] (b₀ : Basis ι₀ R N) {H : Matrix ι₀ ι₀ R} (hH : C.toMatrix b₀ * H = a • 1)
    (φ : N →ₗ[R] M) (h₁ : ∀ x y, a * r ∣ C x y - B (φ x) (φ y))
    (hd : (∀ k, 2 ∣ H k k) ∨ ∀ x, 2 * (a * r) ∣ C x x - B (φ x) (φ x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (b' : Basis ι R N) :
    ∃ c t : R, c ^ 2 * (B.toMatrix b).det = (1 + 2 * r * t) * (C.toMatrix b').det := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  -- The difference of the Gram matrices of `C` and of the pullback of `B` is `(a * r) • E` for a
  -- symmetric `E`, with `E` of even diagonal in the second case of `hd`.
  have hG := (isSymm_toMatrix_iff_isSymm b₀).mpr hC
  have hS : (C.toMatrix b₀ - (B.comp φ φ).toMatrix b₀).IsSymm :=
    hG.sub ((isSymm_toMatrix_iff_isSymm b₀).mpr ⟨fun x y ↦ by rw [comp_apply, comp_apply, hB.eq]⟩)
  have hdiv : ∀ k l, a * r ∣ (C.toMatrix b₀ - (B.comp φ φ).toMatrix b₀) k l := fun k l ↦ by
    simpa [toMatrix_apply] using h₁ (b₀ k) (b₀ l)
  obtain ⟨E, hEs, hcomp, hd'⟩ : ∃ E : Matrix ι₀ ι₀ R, E.IsSymm ∧
      (B.comp φ φ).toMatrix b₀ = C.toMatrix b₀ - (a * r) • E ∧
        ((∀ k, 2 ∣ H k k) ∨ ∀ k, 2 ∣ E k k) := by
    rcases hd with hd | hd
    · obtain ⟨E, hE, hSE⟩ := hS.exists_eq_smul (a * r) hdiv
      exact ⟨E, hE, by rw [← hSE, sub_sub_cancel], .inl hd⟩
    · obtain ⟨D, hD⟩ := hS.exists_eq_smul_add_transpose (a * r) hdiv fun k ↦ by
        simpa [toMatrix_apply] using hd (b₀ k)
      exact ⟨D + Dᵀ, isSymm_add_transpose_self D, by rw [← hD, sub_sub_cancel],
        .inr fun k ↦ ⟨D k k, by simp [two_mul]⟩⟩
  obtain ⟨t, ht⟩ := hG.exists_det_sub_smul_eq_mul_det hEs hH hd' h2
  -- Compare with the given bases, reindexed along `ι ≃ ι₀`.
  let e : ι ≃ ι₀ := b'.indexEquiv b₀
  rw [← hcomp, det_toMatrix_comp b₀ (b.reindex e), det_toMatrix_reindex] at ht
  refine ⟨(LinearMap.toMatrix b₀ (b.reindex e) φ).det * (b₀.toMatrix (b'.reindex e)).det, t, ?_⟩
  rw [← det_toMatrix_reindex b' e, det_toMatrix_eq_det_sq_mul_det b₀ (b'.reindex e)]
  linear_combination (b₀.toMatrix (b'.reindex e)).det ^ 2 * ht

end GramDeterminant

section GramFamily

open LinearMap (BilinForm)

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : BilinForm R M}

/-- **Transporting a family along an isometry of Gram forms.** If a family `v` has Gram matrix
`G`, and the forms `Matrix.toBilin' G` and `Matrix.toBilin' G'` are isometric, then some family `v'`
spanning the same submodule as `v` has Gram matrix `G'`. -/
theorem exists_span_range_eq_of_equivalent_toBilin' {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : ι → M} {G : Matrix ι ι R} {G' : Matrix κ κ R}
    (hG : ∀ i j, B (v i) (v j) = G i j)
    (h : (Matrix.toBilin' G).Equivalent (Matrix.toBilin' G')) :
    ∃ v' : κ → M, (∀ i j, B (v' i) (v' j) = G' i j) ∧
      Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
  obtain ⟨ψ⟩ := h
  -- `Φ` sends a coordinate vector to the corresponding combination of `v`.
  let Φ := Fintype.linearCombination R v
  have hmat : (B.comp Φ Φ).toMatrix' = G := by
    ext i j
    simp [Φ, hG]
  have hΦ (x y : ι → R) : B (Φ x) (Φ y) = Matrix.toBilin' G x y := by
    rw [← hmat, Matrix.toBilin'_toMatrix', comp_apply]
  let b := (Pi.basisFun R κ).map ψ.symm.toLinearEquiv
  refine ⟨fun i ↦ Φ (b i), fun i j ↦ ?_, ?_⟩
  · simp [b, hΦ, Matrix.toBilin'_single]
  · rw [Set.range_comp' Φ b, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Fintype.range_linearCombination]

/-- The Gram matrix of the concatenation of two mutually orthogonal families `v` and `t`, with
Gram matrices `c * A` and `c * G`, is `c` times the block-diagonal matrix of `A` and `G`. -/
theorem IsRefl.apply_sum_elim_eq_mul_fromBlocks (hB : B.IsRefl) {c : R} {ι κ : Type*}
    {v : ι → M} {t : κ → M} {A : Matrix ι ι R} {G : Matrix κ κ R}
    (hA : ∀ i j, B (v i) (v j) = c * A i j) (hG : ∀ i j, B (t i) (t j) = c * G i j)
    (hvt : ∀ i j, B (v i) (t j) = 0) (i j : ι ⊕ κ) :
    B (Sum.elim v t i) (Sum.elim v t j) = c * Matrix.fromBlocks A 0 0 G i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [hA, hG, hvt, hB _ _ (hvt _ _)]

end Semiring

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {B : BilinForm R M}

/-- **The Gram determinant of the span of an independent family.** If a finite linearly independent
family `v` has Gram matrix `G`, the Gram determinant in every finite basis of its span differs
from `det G` by the square of a unit. The form may be degenerate on the span. -/
theorem exists_det_toMatrix_eq_unit_sq_mul_det_of_eq_span {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] {v : ι → M} {G : Matrix ι ι R} (hG : ∀ i j, B (v i) (v j) = G i j)
    (hli : LinearIndependent R v) {P : Submodule R M} (hP : P = Submodule.span R (Set.range v))
    (d : Basis ν R P) :
    ∃ u : Rˣ, ((B.restrict P).toMatrix d).det = (u : R) ^ 2 * G.det := by
  let b : Basis ι R P := (Basis.span hli).map (LinearEquiv.ofEq _ _ hP.symm)
  have hb : (B.restrict P).toMatrix b = G := by
    ext i j
    simp [toMatrix_apply, b, Basis.span_apply, hG]
  rw [← hb]
  exact (Equivalent.refl (B.restrict P)).exists_det_eq_unit_sq_mul_det d b

section Stabilization

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {v : ι → M} {G : Matrix ι ι R} {T P : Submodule R M}

/-- Adjoining the standard form on `ι → R` leaves the determinant unchanged. Regrouping the
summands then splits off the Gram determinant of `v`, up to a unit square. -/
private theorem exists_det_toMatrix_eq_of_stabilization
    (hG : ∀ i j, B (v i) (v j) = G i j) (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0)
    (e : ((ι → R) × ↥T) ≃ₗ[R] ↥P)
    (he : ∀ z, (e z).val = Fintype.linearCombination R v z.1 + z.2.val)
    (d : Basis ν R P) {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ R (↥T × (ι → R))) :
    ∃ u : Rˣ, ((B.restrict P).toMatrix d).det = (u : R) ^ 2 * (G.det *
      (Matrix.of fun i j ↦ B (b i).1.val (b j).1.val + (b i).2 ⬝ᵥ (b j).2).det) := by
  let a := Pi.basisFun R ι
  let C := (B.restrict P).prod (Matrix.toBilin' (1 : Matrix ι ι R))
  have h₁ : C.toMatrix (d.prod a) = Matrix.fromBlocks ((B.restrict P).toMatrix d) 0 0
      (1 : Matrix ι ι R) := by
    simp only [C, a, toMatrix_prod, toMatrix_basisFun, toMatrix'_toBilin']
  -- Regroup the summands as `(ι → R) × (T × (ι → R))` to use the given basis of the last two.
  let E := (e.symm.prodCongr (.refl R (ι → R))).trans (LinearEquiv.prodAssoc R _ _ _)
  have hE (z) : E.symm z = (e (z.1, z.2.1), z.2.2) := by
    rw [LinearEquiv.symm_apply_eq]
    simp [E]
  have hort (i : ι) (j : κ) := hvt i _ (b j).1.property
  have h₂ : C.toMatrix ((a.prod b).map E.symm) = Matrix.fromBlocks G 0
      (Matrix.of fun i j ↦ B (b i).1.val (v j))
      (Matrix.of fun i j ↦ B (b i).1.val (b j).1.val + (b i).2 ⬝ᵥ (b j).2) := by
    ext (i | i) (j | j) <;> simp [C, toMatrix_apply, prod_apply,
      Matrix.toBilin'_apply', a, hE, he, hG, hort]
  obtain ⟨u, hu⟩ :=
    (Equivalent.refl C).exists_det_eq_unit_sq_mul_det (d.prod a) ((a.prod b).map E.symm)
  rw [h₁, h₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at hu
  exact ⟨u, hu⟩

end Stabilization

/-- **Exchanging a block orthogonal to a common submodule.** Let `v` and `v'` have Gram matrices
`c • A` and `c • A'`, where `c`, `det A` and `det A'` are non-zero-divisors. Suppose both families
are left-orthogonal to `T`. In arbitrary finite bases of `P = span v ⊔ T` and `P' = span v' ⊔ T`,
the Gram determinants are `q * det A` and `q * det A'` up to unit squares, with the same `q`.
In particular, multiplying each by the other block's determinant gives equal results up to a
unit square. No symmetry of `B` or freeness of `T` is required. -/
theorem exists_det_toMatrix_eq_unit_sq_mul_det_mul_of_eq_sup {c : R}
    (hc : c ∈ nonZeroDivisors R) {ι ν ν' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] {v v' : ι → M} {A A' : Matrix ι ι R}
    (hA : ∀ i j, B (v i) (v j) = c * A i j) (hA' : ∀ i j, B (v' i) (v' j) = c * A' i j)
    (hAd : A.det ∈ nonZeroDivisors R) (hA'd : A'.det ∈ nonZeroDivisors R) {T : Submodule R M}
    (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0) (hv't : ∀ i, ∀ x ∈ T, B (v' i) x = 0)
    {P P' : Submodule R M} (hP : P = Submodule.span R (Set.range v) ⊔ T)
    (hP' : P' = Submodule.span R (Set.range v') ⊔ T) (d : Basis ν R P) (d' : Basis ν' R P') :
    ∃ (q : R) (r s : Rˣ), ((B.restrict P).toMatrix d).det = (r : R) ^ 2 * (q * A.det) ∧
      ((B.restrict P').toMatrix d').det = (s : R) ^ 2 * (q * A'.det) := by
  have hG (i j) : B (v i) (v j) = (c • A) i j := by rw [hA, Matrix.smul_apply, smul_eq_mul]
  have hG' (i j) : B (v' i) (v' j) = (c • A') i j := by rw [hA', Matrix.smul_apply, smul_eq_mul]
  have hinj {X : Matrix ι ι R} (hX : X.det ∈ nonZeroDivisors R) :
      Function.Injective (c • X).mulVec := by
    apply Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
    rw [Matrix.det_smul]
    exact mul_mem (pow_mem hc _) hX
  -- The coordinate decomposition needs additive cancellation, automatic over a ring.
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  obtain ⟨e, he⟩ := B.exists_linearEquiv_of_mulVec_injective hG (hinj hAd) hvt hP
  obtain ⟨e', he'⟩ := B.exists_linearEquiv_of_mulVec_injective hG' (hinj hA'd) hv't hP'
  -- Although `T` need not be free, `T × (ι → R)` is isomorphic to `P`. Use the same basis twice.
  let b := d.map (e.symm.trans (LinearEquiv.prodComm R _ _))
  obtain ⟨r, hr⟩ := exists_det_toMatrix_eq_of_stabilization hG hvt e he d b
  obtain ⟨s, hs⟩ := exists_det_toMatrix_eq_of_stabilization hG' hv't e' he' d' b
  refine ⟨c ^ Fintype.card ι *
    (Matrix.of fun i j ↦ B (b i).1.val (b j).1.val + (b i).2 ⬝ᵥ (b j).2).det, r, s, ?_, ?_⟩
  · rw [hr, Matrix.det_smul, mul_right_comm (c ^ Fintype.card ι)]
  · rw [hs, Matrix.det_smul, mul_right_comm (c ^ Fintype.card ι)]

/-- **Exchanging a block of an orthogonal sum.** Let `v` and `v'` be families with Gram matrices
`c • A` and `c • A'`, both left-orthogonal to a family `t`, where `c`, `det A` and `det A'` are
non-zero-divisors. If `u * det A * det A'` is a square, then so is `u` times the product of the
Gram determinants of the spans `P` of `v` and `t` and `P'` of `v'` and `t`, in any finite bases. -/
theorem isSquare_mul_det_mul_det_of_eq_span {c u : R}
    (hc : c ∈ nonZeroDivisors R) {ι κ ν ν' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {v v' : ι → M} {t : κ → M} {A A' : Matrix ι ι R}
    (hA : ∀ i j, B (v i) (v j) = c * A i j) (hA' : ∀ i j, B (v' i) (v' j) = c * A' i j)
    (hvt : ∀ i j, B (v i) (t j) = 0) (hv't : ∀ i j, B (v' i) (t j) = 0)
    (hAd : A.det ∈ nonZeroDivisors R) (hA'd : A'.det ∈ nonZeroDivisors R)
    (hu : IsSquare (u * A.det * A'.det))
    {P P' : Submodule R M} (hP : P = Submodule.span R (Set.range (Sum.elim v t)))
    (hP' : P' = Submodule.span R (Set.range (Sum.elim v' t)))
    (d : Basis ν R P) (d' : Basis ν' R P') :
    IsSquare (u * ((B.restrict P).toMatrix d).det * ((B.restrict P').toMatrix d').det) := by
  have horth (w : ι → M) (hwt : ∀ i j, B (w i) (t j) = 0) (i : ι) (x : M)
      (hx : x ∈ Submodule.span R (Set.range t)) : B (w i) x = 0 :=
    B.apply_eq_zero_of_mem_span (by rintro _ rfl _ ⟨j, rfl⟩; exact hwt i j)
      (Submodule.mem_span_singleton_self _) hx
  rw [Set.Sum.elim_range, Submodule.span_union] at hP hP'
  obtain ⟨q, r, s, hr, hs⟩ := exists_det_toMatrix_eq_unit_sq_mul_det_mul_of_eq_sup hc hA hA'
    hAd hA'd (horth v hvt) (horth v' hv't) hP hP' d d'
  obtain ⟨x, hx⟩ := hu
  refine ⟨(r : R) * s * q * x, ?_⟩
  rw [hr, hs]
  linear_combination ((r : R) * s * q) ^ 2 * hx

end GramFamily

end LinearMap.BilinForm
