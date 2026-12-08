/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Group.Even
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.ToLin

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

The Gram matrix of a family of vectors that is not a basis is used in the same way. A family whose
Gram matrix has a non-zero-divisor determinant is a basis of its span, so the Gram determinant in
any finite basis of its span differs from that determinant by a unit square. An isometry
`Matrix.toBilin' G ≅ Matrix.toBilin' G'` turns a family with Gram matrix `G` into one with Gram
matrix `G'` and the same span. Exchanging a block orthogonal to a common submodule `T` scales the
Gram determinant of the sum by the ratio of the block determinants up to a unit square, without
assuming `T` is free.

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
alternating form is `Z - Zᵀ`, with `Z` its strictly upper triangular part.

A ring homomorphism `f` carries the value of `Matrix.toBilin' A` at `v` and `w` to the value of
`Matrix.toBilin' (A.map f)` at `f ∘ v` and `f ∘ w`; this computes scalar extensions of forms given
by a Gram matrix.

## Main results

* `RingHom.map_toBilin'_apply`: a ring homomorphism commutes with evaluating the form of a matrix.
* `Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp`: two square matrices are equal if their
  bilinear pairings agree on a family whose images under an injective ring homomorphism span the
  extended coordinate space.
* `Matrix.isAlt_toBilin'_transpose_mul_mul`: rectangular pullback preserves alternation.
* `Matrix.sum_sum_transpose_mul_mul_smul_apply`: a bilinear map summed against the entries of
  `Wᵀ A W` on vectors `eₖ` is the bilinear map summed against the entries of `A` on the vectors
  `∑ₖ Wᵢₖ eₖ`.
* `Matrix.isAlt_toBilin'_iff`: alternation is skew-symmetry and a zero diagonal over any
  commutative ring.
* `Matrix.isAlt_toBilin'_one_iff`: for `R` nontrivial, the standard form on `n → R` is alternating
  exactly when `n` is empty.
* `Matrix.toBilin_apply_basis`, `Matrix.toBilin_one_apply`, `Matrix.nondegenerate_toBilin_one`,
  `Matrix.toBilin_one_apply_self_nonneg`: evaluation on basis vectors, coordinate dot-product
  formula, nondegeneracy, and diagonal nonnegativity for the identity-matrix form in a finite basis.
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
  inverse up to a left-regular scalar is left-separating over any commutative semiring, and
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
  the supremum of finitely many independent submodules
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
  of the span of a family whose Gram matrix has a non-zero-divisor determinant differs from that
  determinant by a unit square.
* `LinearMap.BilinForm.exists_det_toMatrix_mul_eq_unit_sq_mul_det_toMatrix_of_eq_sup` and
  `LinearMap.BilinForm.isSquare_mul_det_mul_det_of_eq_span`: exchanging a block orthogonal to a
  common submodule scales the Gram determinant by the ratio of the block determinants up to a unit
  square.
-/

public section

universe u

namespace RingHom

variable {R S n : Type*} [CommSemiring R] [CommSemiring S] [Fintype n] [DecidableEq n]

/-- A ring homomorphism `f` carries the value of the form `Matrix.toBilin' A` at `v` and `w` to the
value of `Matrix.toBilin' (A.map f)` at `f ∘ v` and `f ∘ w`. -/
theorem map_toBilin'_apply (f : R →+* S) (A : Matrix n n R) (v w : n → R) :
    f (Matrix.toBilin' A v w) = Matrix.toBilin' (A.map f) (f ∘ v) (f ∘ w) := by
  simp only [Matrix.toBilin'_apply', f.map_dotProduct, Function.comp_def, f.map_mulVec]

end RingHom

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
  have hmap (M : Matrix m m R) : M.map φ *ᵥ (φ ∘ v y) = φ ∘ (M *ᵥ v y) :=
    funext fun i ↦ (RingHom.map_mulVec φ M (v y) i).symm
  simp only [toLinearMap₂'_apply', hmap, ← RingHom.map_dotProduct, h x y]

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
  have hsep : (Matrix.toBilin b (1 : Matrix n n R)).SeparatingLeft := fun x hx ↦
    b.repr.injective <| Finsupp.ext fun i ↦ by
      have hi := hx (b i)
      rw [toBilin_one_apply] at hi
      simpa [Finsupp.single_apply] using hi
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    rw [((Matrix.isSymm_toBilin_iff_isSymm b).mpr Matrix.isSymm_one).eq]
    exact hy x⟩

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
  exact fun x ↦ hΛ (E.mulVecLin x)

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
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  calc
    ∑ k, ∑ l, ∑ j, ∑ i, (W i k * A i j * W j l) • B (e k) (e l)
        = ∑ k, ∑ l, ∑ i, ∑ j, (W i k * A i j * W j l) • B (e k) (e l) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, (W i k * A i j * W j l) • B (e k) (e l) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, (W i k * A i j * W j l) • B (e k) (e l) := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, (W i k * A i j * W j l) • B (e k) (e l) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (W i k * A i j * W j l) • B (e k) (e l) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, (A i j * (W j l * W i k)) • B (e k) (e l) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          congr 1; ring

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
  rintro ⟨ht, hd⟩ x
  have hsum : (∑ p : I × I, x p.1 * Λ p.1 p.2 * x p.2) = 0 := by
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      have hij : Λ j i = -Λ i j := congr_fun (congr_fun ht i) j
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hij]
      ring
    · rintro ⟨i, j⟩ hf he
      have hij : j = i := congrArg Prod.fst he
      subst j
      exact hf (by simp [hd])
    · intro p
      exact Finset.mem_univ _
    · intro p
      exact Prod.swap_swap p
  simpa only [Matrix.toBilin'_apply, Fintype.sum_prod_type] using hsum

end BilinearAlternationRing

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
    {B : M₁ →ₗ[R] M₂ →ₗ[R] R} (b₁ : Basis ι R M₁) (b₂ : Basis ι R M₂)
    (hB : IsUnit (LinearMap.toMatrix₂ b₁ b₂ B).det) (v : M₂) (k : ι) :
    b₂.repr v k = ∑ l, (LinearMap.toMatrix₂ b₁ b₂ B)⁻¹ k l * B (b₁ l) v := by
  set G := LinearMap.toMatrix₂ b₁ b₂ B
  set c : ι → R := fun p ↦ b₂.repr v p
  set r : ι → R := fun l ↦ B (b₁ l) v
  have hGc : G *ᵥ c = r := by
    ext l
    conv_rhs => simp only [r]; rw [← b₂.sum_repr v]
    simp only [Matrix.mulVec, dotProduct, G, LinearMap.toMatrix₂_apply, c, map_sum, map_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hc : c = G⁻¹ *ᵥ r := by
    rw [← hGc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
  exact congrFun hc k

/-- **Coordinates from pairings.** For a nondegenerate bilinear form `B` over a field and a basis
`b`, the `k`-th coordinate of a vector `v` is `∑ l, B^(kl) B(b l, v)`, where `B^(kl)` is the
inverse of the Gram matrix `B_ij = B(b i, b j)`. -/
theorem Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply {K V ι : Type*} [Field K]
    [AddCommMonoid V] [Module K V] [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Basis ι K V) (v : V) (k : ι) :
    b.repr v k = ∑ l, (LinearMap.toMatrix₂ b b B)⁻¹ k l * B (b l) v :=
  LinearMap.repr_eq_sum_inv_toMatrix₂_mul_apply b b
    (isUnit_iff_ne_zero.2 ((LinearMap.nondegenerate_iff_det_ne_zero b).1 hB)) v k

/-- A bilinear form whose Gram matrix in some finite basis has a right inverse up to a left-regular
scalar `c` is left-separating, over any commutative semiring. -/
theorem separatingLeft_of_toMatrix_mul_eq_smul {R M n : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype n] [DecidableEq n] {B : LinearMap.BilinForm R M} (b : Basis n R M)
    {H : Matrix n n R} {c : R} (hc : IsLeftRegular c) (hH : B.toMatrix b * H = c • 1) :
    B.SeparatingLeft := by
  intro x hx
  apply b.repr.injective
  ext i
  have h0 : (b.repr x) ᵥ* B.toMatrix b = 0 := by
    ext j
    have hj := hx (b j)
    conv_lhs at hj => rw [← b.sum_repr x]
    simpa [vecMul, dotProduct, toMatrix_apply, map_sum, map_smul, smul_eq_mul,
      -Basis.sum_repr] using hj
  have h1 : (b.repr x) ᵥ* (B.toMatrix b * H) = 0 := by
    rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
  rw [hH, Matrix.vecMul_smul, Matrix.vecMul_one] at h1
  exact hc (by simpa using congrFun h1 i)

/-- A bilinear form whose Gram matrix in some finite basis has a right inverse up to a left-regular
scalar `c` is nondegenerate, over any commutative ring. -/
theorem nondegenerate_of_toMatrix_mul_eq_smul {R M n : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [Fintype n] [DecidableEq n] {B : LinearMap.BilinForm R M} (b : Basis n R M)
    {H : Matrix n n R} {c : R} (hc : IsLeftRegular c) (hH : B.toMatrix b * H = c • 1) :
    B.Nondegenerate := by
  refine ⟨separatingLeft_of_toMatrix_mul_eq_smul b hc hH, ?_⟩
  have hc' : c ∈ nonZeroDivisors R :=
    isRegular_iff_mem_nonZeroDivisors.mp ⟨hc, fun _ _ h ↦ hc (by simpa [mul_comm] using h)⟩
  have hH' : (B.flip.toMatrix b) * Hᵀ = c • 1 := by
    have hcomm : H * B.toMatrix b = c • 1 := (Matrix.mul_eq_smul_one_comm hc').mp hH
    have hflip : B.flip.toMatrix b = (B.toMatrix b)ᵀ := by ext i j; simp [toMatrix_apply]
    rw [hflip, ← Matrix.transpose_mul, hcomm, Matrix.transpose_smul, Matrix.transpose_one]
  exact separatingLeft_of_toMatrix_mul_eq_smul (B := B.flip) b hc hH'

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

/-- The version of `exists_basis_toMatrix_mul_toMatrix_eq_smul_of_isInternal` for the
restrictions of the forms to the supremum of finitely many members `N i`, `i ∈ s`, of an
independent family of submodules. -/
theorem exists_basis_restrict_biSup_toMatrix_mul_toMatrix_eq_smul {R M : Type*} {o : Type u}
    [CommRing R] [AddCommGroup M] [Module R M] {B D : BilinForm R M} {N : o → Submodule R M}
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
  have hneg (x y : M) : D x y = -D y x := eq_neg_of_add_eq_zero_right <| by
    simpa [map_add, hD x, hD y] using hD (x + y)
  refine ⟨Matrix.of fun i j => if i < j then D (b i) (b j) else 0, ?_⟩
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [toMatrix_apply, Function.swap, h, h.not_gt]
  · simp [toMatrix_apply, hD.self_eq_zero]
  · simp [toMatrix_apply, Function.swap, h, h.not_gt, hneg (b i) (b j)]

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
  have hΦ (x y : ι → R) : B (Φ x) (Φ y) = Matrix.toBilin' G x y := by
    simp only [Φ, Fintype.linearCombination_apply, Matrix.toBilin'_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hG]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (y i) _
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

/-- **The Gram determinant of the span of a regular family.** If a finite family `v` has Gram
matrix `G` whose determinant is a non-zero-divisor, then in every finite basis of the span of `v`,
the Gram determinant differs from `det G` by the square of a unit. -/
theorem exists_det_toMatrix_eq_unit_sq_mul_det_of_eq_span {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] {v : ι → M} {G : Matrix ι ι R} (hG : ∀ i j, B (v i) (v j) = G i j)
    (hGd : G.det ∈ nonZeroDivisors R) {P : Submodule R M} (hP : P = Submodule.span R (Set.range v))
    (d : Basis ν R P) :
    ∃ u : Rˣ, ((B.restrict P).toMatrix d).det = (u : R) ^ 2 * G.det := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, Subsingleton.elim _ _⟩
  have hli : LinearIndependent R v := B.linearIndependent_of_det_mem_nonZeroDivisors hG hGd
  let b : Basis ι R P := (Basis.span hli).map (LinearEquiv.ofEq _ _ hP.symm)
  have hb : (B.restrict P).toMatrix b = G := by
    ext i j
    simp [toMatrix_apply, b, Basis.span_apply, hG]
  let e : ι ≃ ν := b.indexEquiv d
  have hunit : IsUnit ((b.reindex e).toMatrix d).det :=
    Matrix.isUnit_det_of_left_inverse (d.toMatrix_mul_toMatrix_flip (b.reindex e))
  refine ⟨hunit.unit, ?_⟩
  rw [det_toMatrix_eq_det_sq_mul_det (b.reindex e) d, IsUnit.unit_spec, det_toMatrix_reindex, hb]

/-- If `v` has Gram matrix `G` of non-zero-divisor determinant and is left-orthogonal to a
submodule `T`, then the addition map from `span v × T` to `P = span v ⊔ T` is bijective. -/
private theorem bijective_add_of_sup_ortho {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → M}
    {G : Matrix ι ι R} (hG : ∀ i j, B (v i) (v j) = G i j) (hGd : G.det ∈ nonZeroDivisors R)
    {T P : Submodule R M} (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0)
    (hP : P = Submodule.span R (Set.range v) ⊔ T) :
    Function.Bijective (fun (p : ↥(Submodule.span R (Set.range v)) × ↥T) ↦
      (⟨p.1.val + p.2.val, hP ▸ Submodule.add_mem_sup p.1.property p.2.property⟩ : P)) := by
  have hli : LinearIndependent R v := B.linearIndependent_of_det_mem_nonZeroDivisors hG hGd
  let bv : Basis ι R (Submodule.span R (Set.range v)) := Basis.span hli
  refine ⟨?_, fun z ↦ ?_⟩
  · rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h
    have heq : (x₁.val + t₁.val : M) = x₂.val + t₂.val := congrArg Subtype.val h
    let c : ι → R := fun j ↦ bv.repr x₁ j - bv.repr x₂ j
    have hGc : G *ᵥ c = 0 := by
      ext i
      have hxi (x : Submodule.span R (Set.range v)) :
          B (v i) x.val = ∑ j, G i j * bv.repr x j := by
        have hx : x.val = ∑ j, bv.repr x j • v j := by
          simpa [bv, Basis.span_apply] using congrArg Subtype.val (bv.sum_repr x).symm
        rw [hx]
        simp [map_sum, map_smul, hG, mul_comm]
      have hB12 : B (v i) x₁.val = B (v i) x₂.val := by
        simpa [map_add, hvt i _ t₁.property, hvt i _ t₂.property] using congrArg (B (v i)) heq
      simp only [Matrix.mulVec, dotProduct, c, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply,
        sub_eq_zero]
      rw [← hxi x₁, ← hxi x₂, hB12]
    have hx : x₁ = x₂ := bv.repr.injective <| Finsupp.ext fun j ↦ sub_eq_zero.mp <|
      (mul_cancel_left_mem_nonZeroDivisors hGd).mp <| by
        simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] using
          congrFun (congrArg (G.adjugate *ᵥ ·) hGc) j
    subst hx
    -- Over a ring `R`, an `R`-module has a canonical `AddCommGroup` structure with the same
    -- addition (`Module.addCommMonoidToAddCommGroup`), so left addition cancels.
    have ht : t₁ = t₂ := by
      let := Module.addCommMonoidToAddCommGroup R (M := M)
      exact Subtype.ext (add_left_cancel heq)
    exact Prod.ext rfl ht
  · have hz : z.val ∈ Submodule.span R (Set.range v) ⊔ T := hP ▸ z.property
    obtain ⟨x, hx, t, ht, hxt⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨x, hx⟩, ⟨t, ht⟩), Subtype.ext hxt⟩

/-- If `v` has Gram matrix `G` of non-zero-divisor determinant and is left-orthogonal to a
submodule `T`, then `Submodule.span R (Set.range v) ⊔ T` splits internally as their product. -/
private noncomputable def prodEquivOfSupOrtho {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → M}
    {G : Matrix ι ι R} (hG : ∀ i j, B (v i) (v j) = G i j) (hGd : G.det ∈ nonZeroDivisors R)
    {T P : Submodule R M} (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0)
    (hP : P = Submodule.span R (Set.range v) ⊔ T) :
    (↥(Submodule.span R (Set.range v)) × ↥T) ≃ₗ[R] ↥P :=
  LinearEquiv.ofBijective
    ({ toFun := fun (p : ↥(Submodule.span R (Set.range v)) × ↥T) ↦
          ⟨p.1.val + p.2.val, hP ▸ Submodule.add_mem_sup p.1.property p.2.property⟩
       map_add' := fun _ _ ↦ Subtype.ext (add_add_add_comm _ _ _ _)
       map_smul' := fun _ _ ↦ Subtype.ext (smul_add _ _ _).symm } :
      ↥(Submodule.span R (Set.range v)) × ↥T →ₗ[R] ↥P)
    (bijective_add_of_sup_ortho hG hGd hvt hP)

private theorem prodEquivOfSupOrtho_apply_val {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → M}
    {G : Matrix ι ι R} (hG : ∀ i j, B (v i) (v j) = G i j) (hGd : G.det ∈ nonZeroDivisors R)
    {T P : Submodule R M} (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0)
    (hP : P = Submodule.span R (Set.range v) ⊔ T) (p : ↥(Submodule.span R (Set.range v)) × ↥T) :
    (prodEquivOfSupOrtho hG hGd hvt hP p).val = p.1.val + p.2.val :=
  (rfl)

/-- Left-cancellation shear on `span w × T`: sends `t ∈ T` to
`-∑ k, (∑ l, B t (w l) * adj X l k) • w k`, so that `B (S t + (c * det X) • t) y = 0` for every
`y ∈ span w`. -/
private noncomputable def orthoShear {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → M}
    {X : Matrix ι ι R} (bw : Basis ι R (Submodule.span R (Set.range w))) (T : Submodule R M) :
    ↥T →ₗ[R] ↥(Submodule.span R (Set.range w)) where
  toFun t := ∑ k, (-(∑ l, B t.val (w l) * X.adjugate l k)) • bw k
  map_add' t₁ t₂ := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib,
      neg_add, add_smul, Finset.sum_add_distrib]
  map_smul' r t := by
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_neg, RingHom.id_apply, Finset.smul_sum, smul_smul]

private theorem apply_orthoShear_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : R}
    {w : ι → M} {X : Matrix ι ι R} (hw : ∀ i j, B (w i) (w j) = c * X i j)
    (hli : LinearIndependent R w) {T : Submodule R M} (t : T) (j : ι) :
    B ((orthoShear (B := B) (X := X) (Basis.span hli) T t).val + (c * X.det) • t.val) (w j) =
      0 := by
  have h1 : B (orthoShear (B := B) (X := X) (Basis.span hli) T t).val (w j) =
      -(c * X.det * B t.val (w j)) := by
    simp only [orthoShear, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul,
      Basis.span_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hw, neg_mul, Finset.sum_neg_distrib]
    congr 1
    calc ∑ k, (∑ l, B t.val (w l) * X.adjugate l k) * (c * X k j)
        = c * ∑ l, B t.val (w l) * ∑ k, X.adjugate l k * X k j := by
            rw [Finset.mul_sum]
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = c * ∑ l, B t.val (w l) * (if l = j then X.det else 0) := by
            refine congrArg (c * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
            have h := congrFun (congrFun (Matrix.adjugate_mul X) l) j
            simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
              congrArg (B t.val (w l) * ·) h
      _ = c * X.det * B t.val (w j) := by simp; ring
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h1, neg_add_cancel]

/-- The left-cancellation shear conjugated onto `P` via `eP`, sending
`eP (x, t)` to `eP (x + orthoShear bw T t, (c * det X) • t)`. -/
private noncomputable def orthoShearEndo {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → M}
    {T P : Submodule R M} (eP : (↥(Submodule.span R (Set.range w)) × ↥T) ≃ₗ[R] ↥P)
    (bw : Basis ι R (Submodule.span R (Set.range w))) (c : R) (X : Matrix ι ι R) :
    Module.End R P :=
  eP.conj (Module.End.blockTriangular LinearMap.id ((c * X.det) • LinearMap.id)
    (orthoShear (B := B) (X := X) bw T))

private theorem orthoShearEndo_apply_val {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → M}
    {T P : Submodule R M} {eP : (↥(Submodule.span R (Set.range w)) × ↥T) ≃ₗ[R] ↥P}
    (heP : ∀ p, (eP p).val = p.1.val + p.2.val)
    (bw : Basis ι R (Submodule.span R (Set.range w))) (c : R) (X : Matrix ι ι R)
    (x : Submodule.span R (Set.range w)) (t : T) :
    (orthoShearEndo (B := B) eP bw c X (eP (x, t))).val =
      x.val + ((orthoShear (B := B) (X := X) bw T t).val + (c * X.det) • t.val) := by
  simp [orthoShearEndo, LinearEquiv.conj_apply, heP, add_assoc]

/-- The block-diagonal adjugate endomorphism conjugated onto `P` via `eP`, sending
`eP (x, t)` to `eP (toLin bv bv (adj A * A') x, det A' • t)`. -/
private noncomputable def adjBlockEndo {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → M}
    {T P : Submodule R M} (eP : (↥(Submodule.span R (Set.range v)) × ↥T) ≃ₗ[R] ↥P)
    (bv : Basis ι R (Submodule.span R (Set.range v))) (A A' : Matrix ι ι R) :
    Module.End R P :=
  eP.conj (Module.End.blockTriangular (Matrix.toLin bv bv (A.adjugate * A'))
    (A'.det • LinearMap.id) 0)

private theorem adjBlockEndo_apply_val {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → M}
    {T P : Submodule R M} {eP : (↥(Submodule.span R (Set.range v)) × ↥T) ≃ₗ[R] ↥P}
    (heP : ∀ p, (eP p).val = p.1.val + p.2.val)
    (bv : Basis ι R (Submodule.span R (Set.range v))) (A A' : Matrix ι ι R)
    (x : Submodule.span R (Set.range v)) (t : T) :
    (adjBlockEndo eP bv A A' (eP (x, t))).val =
      (Matrix.toLin bv bv (A.adjugate * A') x).val + A'.det • t.val := by
  simp [adjBlockEndo, LinearEquiv.conj_apply, heP]

/-- The linear equivalence `P ≃ₗ[R] P'` identifying `span v` with `span v'` along their bases
and fixing `T`. -/
private noncomputable def supBlockEquiv {ι : Type*} {v v' : ι → M} {T P P' : Submodule R M}
    (eP : (↥(Submodule.span R (Set.range v)) × ↥T) ≃ₗ[R] ↥P)
    (eP' : (↥(Submodule.span R (Set.range v')) × ↥T) ≃ₗ[R] ↥P')
    (bv : Basis ι R (Submodule.span R (Set.range v)))
    (bv' : Basis ι R (Submodule.span R (Set.range v'))) : P ≃ₗ[R] P' :=
  eP.symm.trans (((bv.equiv bv' (Equiv.refl ι)).prodCongr (.refl R T)).trans eP')

private theorem supBlockEquiv_apply {ι : Type*} {v v' : ι → M} {T P P' : Submodule R M}
    (eP : (↥(Submodule.span R (Set.range v)) × ↥T) ≃ₗ[R] ↥P)
    (eP' : (↥(Submodule.span R (Set.range v')) × ↥T) ≃ₗ[R] ↥P')
    (bv : Basis ι R (Submodule.span R (Set.range v)))
    (bv' : Basis ι R (Submodule.span R (Set.range v')))
    (x : Submodule.span R (Set.range v)) (t : T) :
    supBlockEquiv eP eP' bv bv' (eP (x, t)) = eP' (bv.equiv bv' (Equiv.refl ι) x, t) := by
  simp [supBlockEquiv]

/-- Helper for `exists_det_toMatrix_mul_eq_unit_sq_mul_det_toMatrix_of_eq_sup`: after applying the
left-cancellation shears `orthoShearEndo`, the right-action `adjBlockEndo` intertwines `B|_P` with
`A.det` times the pullback of `B|_P'` along `supBlockEquiv`. -/
private theorem comp_orthoShear_eq_smul_comp {c : R} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v v' : ι → M} {A A' : Matrix ι ι R} (hA : ∀ i j, B (v i) (v j) = c * A i j)
    (hA' : ∀ i j, B (v' i) (v' j) = c * A' i j) (hli : LinearIndependent R v)
    (hli' : LinearIndependent R v') {T P P' : Submodule R M}
    (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0) (hv't : ∀ i, ∀ x ∈ T, B (v' i) x = 0)
    (eP : (↥(Submodule.span R (Set.range v)) × ↥T) ≃ₗ[R] ↥P)
    (heP : ∀ p, (eP p).val = p.1.val + p.2.val)
    (eP' : (↥(Submodule.span R (Set.range v')) × ↥T) ≃ₗ[R] ↥P')
    (heP' : ∀ p, (eP' p).val = p.1.val + p.2.val) :
    (B.restrict P).comp (orthoShearEndo (B := B) eP (Basis.span hli) c A)
        (adjBlockEndo eP (Basis.span hli) A A') =
      A.det • ((B.restrict P').comp (orthoShearEndo (B := B) eP' (Basis.span hli') c A')
        LinearMap.id).comp
        (supBlockEquiv eP eP' (Basis.span hli) (Basis.span hli')).toLinearMap
        (supBlockEquiv eP eP' (Basis.span hli) (Basis.span hli')).toLinearMap := by
  let bv := Basis.span hli; let bv' := Basis.span hli'
  let eV := bv.equiv bv' (Equiv.refl ι)
  let F := Matrix.toLin bv bv (A.adjugate * A')
  have hV : (B.restrict _).compRight F =
      A.det • (B.restrict _).comp eV.toLinearMap eV.toLinearMap := by
    refine (toMatrix bv).injective ?_
    have heV : LinearMap.toMatrix bv bv' eV.toLinearMap = 1 := by
      ext; simp [LinearMap.toMatrix_apply, eV, Finsupp.single_apply, Matrix.one_apply, eq_comm]
    have hbv : (B.restrict _).toMatrix bv = c • A := by ext; simp [bv, Basis.span_apply, hA]
    have hbv' : (B.restrict _).toMatrix bv' = c • A' := by ext; simp [bv', Basis.span_apply, hA']
    rw [map_smul, toMatrix_compRight, toMatrix_comp bv', LinearMap.toMatrix_toLin, heV,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hbv, hbv', Matrix.smul_mul,
      ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, smul_comm]
  have hspan_ortho {w : ι → M} (hwt : ∀ i, ∀ x ∈ T, B (w i) x = 0)
      (a : Submodule.span R (Set.range w)) (t : T) : B a.val t.val = 0 :=
    LinearMap.mem_ker.mp ((Submodule.span_le (p := LinearMap.ker (B.flip t.val))).mpr
      (Set.range_subset_iff.mpr fun i ↦ hwt i _ t.property) a.property)
  have hshear_ortho {w : ι → M} {X : Matrix ι ι R} (hw : ∀ i j, B (w i) (w j) = c * X i j)
      (hliw : LinearIndependent R w) (t : T) (y : Submodule.span R (Set.range w)) :
      B ((orthoShear (B := B) (X := X) (Basis.span hliw) T t).val + (c * X.det) • t.val) y.val =
        0 :=
    LinearMap.mem_ker.mp ((Submodule.span_le (p := LinearMap.ker (B _))).mpr
      (Set.range_subset_iff.mpr (apply_orthoShear_add_smul hw hliw t)) y.property)
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  obtain ⟨⟨x₁, t₁⟩, rfl⟩ := eP.surjective x
  obtain ⟨⟨x₂, t₂⟩, rfl⟩ := eP.surjective y
  have hVxy : B x₁.val (F x₂).val = A.det * B (eV x₁).val (eV x₂).val := by
    simpa [compRight_apply, comp_apply, restrict_apply, smul_eq_mul] using
      LinearMap.congr_fun₂ hV x₁ x₂
  have hL := hshear_ortho hA hli t₁ (F x₂)
  have hR := hshear_ortho hA' hli' t₁ (eV x₂)
  dsimp only [F, eV, bv, bv'] at hVxy hL hR
  simp only [comp_apply, restrict_apply, LinearMap.domRestrict_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply, supBlockEquiv_apply,
    orthoShearEndo_apply_val heP, orthoShearEndo_apply_val heP', adjBlockEndo_apply_val heP, heP']
  -- Expand both sides into the four block pairings; the off-diagonal terms vanish by orthogonality.
  have hbil (a b c d : M) : B (a + b) (c + d) = B a c + B b c + (B a d + B b d) := by
    simp [map_add]
  rw [hbil, hbil, hL, hR]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hspan_ortho hvt, hspan_ortho hv't, hVxy, zero_add, add_zero, mul_zero]
  ring

/-- Algebraic elimination for `exists_det_toMatrix_mul_eq_unit_sq_mul_det_toMatrix_of_eq_sup`:
substituting the block-upper determinant identities `hL₁`, `hL₂`, `hψ`, and `hadj` into the
intertwining identity `hdet` after scaling by `(c * a * b) ^ (n + k)` cancels the non-zero-divisor
factor and yields `p * b = u ^ 2 * a * p'`. -/
private theorem cancel_blockUpper_det {c a b d₁ d₂ dψ u p p' q : R} {k n : ℕ}
    (hc : c ∈ nonZeroDivisors R) (ha : a ∈ nonZeroDivisors R) (hb : b ∈ nonZeroDivisors R)
    (hdet : d₁ * p * dψ = a ^ n * (u ^ 2 * (d₂ * p')))
    (hL₁ : d₁ * (c * a) ^ k = (c * a) ^ n) (hL₂ : d₂ * (c * b) ^ k = (c * b) ^ n)
    (hψ : dψ * b ^ k = b ^ n * q) (hadj : a * q = a ^ k * b) :
    p * b = u ^ 2 * a * p' := by
  refine (mul_cancel_left_mem_nonZeroDivisors
    (mul_mem (mul_mem (pow_mem hc (n + k)) (pow_mem ha (n + k))) (pow_mem hb (n + k)))).mp ?_
  calc c ^ (n + k) * a ^ (n + k) * b ^ (n + k) * (p * b)
      = (c * a) ^ n * (c * b) ^ k * b ^ n * (a ^ k * b) * p := by
          simp only [pow_add, mul_pow]; ring
    _ = (c * a) ^ n * (c * b) ^ k * (a * (b ^ n * q)) * p := by rw [← hadj]; ring
    _ = (d₁ * (c * a) ^ k) * (c * b) ^ k * (a * (dψ * b ^ k)) * p := by rw [← hL₁, ← hψ]
    _ = a * (c * a) ^ k * (c * b) ^ k * b ^ k * (d₁ * p * dψ) := by ring
    _ = a * (c * a) ^ k * b ^ k * a ^ n * u ^ 2 * p' * (d₂ * (c * b) ^ k) := by rw [hdet]; ring
    _ = a * (c * a) ^ k * b ^ k * a ^ n * u ^ 2 * p' * (c * b) ^ n := by rw [hL₂]
    _ = c ^ (n + k) * a ^ (n + k) * b ^ (n + k) * (u ^ 2 * a * p') := by
          simp only [pow_add, mul_pow]; ring

/-- **Exchanging a block orthogonal to a common submodule.** Let `v` and `v'` be families with Gram
matrices `c • A` and `c • A'` (for non-zero-divisors `c`, `det A`, and `det A'`), both
left-orthogonal to a submodule `T`. Then in any finite bases `d` of `P = span v ⊔ T` and `d'` of
`P' = span v' ⊔ T`, the Gram determinants satisfy
`det(B|_P, d) * det A' = u ^ 2 * det A * det(B|_P', d')` for a unit `u`. No symmetry or
reflexivity of `B` is required, and `T` need not be free. -/
theorem exists_det_toMatrix_mul_eq_unit_sq_mul_det_toMatrix_of_eq_sup {c : R}
    (hc : c ∈ nonZeroDivisors R) {ι ν ν' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] {v v' : ι → M} {A A' : Matrix ι ι R}
    (hA : ∀ i j, B (v i) (v j) = c * A i j) (hA' : ∀ i j, B (v' i) (v' j) = c * A' i j)
    (hAd : A.det ∈ nonZeroDivisors R) (hA'd : A'.det ∈ nonZeroDivisors R) {T : Submodule R M}
    (hvt : ∀ i, ∀ x ∈ T, B (v i) x = 0) (hv't : ∀ i, ∀ x ∈ T, B (v' i) x = 0)
    {P P' : Submodule R M} (hP : P = Submodule.span R (Set.range v) ⊔ T)
    (hP' : P' = Submodule.span R (Set.range v') ⊔ T) (d : Basis ν R P) (d' : Basis ν' R P') :
    ∃ u : Rˣ, ((B.restrict P).toMatrix d).det * A'.det =
      (u : R) ^ 2 * A.det * ((B.restrict P').toMatrix d').det := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- 1. Split `P = span v ⊔ T` and `P' = span v' ⊔ T` internally and identify them via `φ`.
  have hcmem {X : Matrix ι ι R} (hX : X.det ∈ nonZeroDivisors R) :
      (c • X).det ∈ nonZeroDivisors R := by
    rw [Matrix.det_smul]; exact mul_mem (pow_mem hc _) hX
  have hcA := hcmem hAd; have hcA' := hcmem hA'd
  have hliv : LinearIndependent R v := B.linearIndependent_of_det_mem_nonZeroDivisors (G := c • A)
    (fun i j ↦ by simp [hA]) hcA
  have hliv' : LinearIndependent R v' := B.linearIndependent_of_det_mem_nonZeroDivisors
    (G := c • A') (fun i j ↦ by simp [hA']) hcA'
  let bv := Basis.span hliv; let bv' := Basis.span hliv'
  let eP := prodEquivOfSupOrtho (B := B) (G := c • A) (fun i j ↦ by simp [hA]) hcA hvt hP
  let eP' := prodEquivOfSupOrtho (B := B) (G := c • A') (fun i j ↦ by simp [hA']) hcA' hv't hP'
  let φ : P ≃ₗ[R] P' := supBlockEquiv eP eP' bv bv'
  let d'' := d'.reindex (d'.indexEquiv (d.map φ))
  have hunit : IsUnit (LinearMap.toMatrix d d'' φ.toLinearMap).det :=
    (LinearMap.isUnit_det_toMatrix_iff_bijective d d'' φ.toLinearMap).mpr φ.bijective
  -- 2. Shear `T` to kill `B(T, span v)` and compare `B|_P` with the pullback of `B|_P'` along `φ`.
  have hd'' : ((B.restrict P').toMatrix d'').det = ((B.restrict P').toMatrix d').det :=
    det_toMatrix_reindex _ _ _
  have hdet := congrArg (fun C ↦ (C.toMatrix d).det)
    (comp_orthoShear_eq_smul_comp hA hA' hliv hliv' hvt hv't
      eP (fun _ ↦ prodEquivOfSupOrtho_apply_val ..)
      eP' (fun _ ↦ prodEquivOfSupOrtho_apply_val ..))
  simp only [toMatrix_comp d d, Matrix.det_mul, Matrix.det_transpose, map_smul, Matrix.det_smul,
    det_toMatrix_comp d d'', toMatrix_comp d'' d'', LinearMap.toMatrix_id, mul_one, hd''] at hdet
  -- 3. Compute the determinants of the block-upper shears and adjugate endomorphism.
  have hL₁ := LinearMap.det_toMatrix_conj_blockUpper_mul_pow eP bv d LinearMap.id
    (orthoShear (B := B) (X := A) bv T) (c * A.det)
  have hL₂ := LinearMap.det_toMatrix_conj_blockUpper_mul_pow eP' bv' d'' LinearMap.id
    (orthoShear (B := B) (X := A') bv' T) (c * A'.det)
  have hψ := LinearMap.det_toMatrix_conj_blockUpper_mul_pow eP bv d
    (Matrix.toLin bv bv (A.adjugate * A')) 0 A'.det
  simp only [LinearMap.toMatrix_id, LinearMap.toMatrix_toLin, Matrix.det_one, mul_one] at hL₁ hL₂ hψ
  have hadj : A.det * (A.adjugate * A').det = A.det ^ Fintype.card ι * A'.det := by
    rw [← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.det_smul]
  -- 4. Eliminate the shear/adjugate determinants and cancel `(c * det A * det A') ^ (|ν| + |ι|)`.
  exact ⟨hunit.unit, by
    rw [IsUnit.unit_spec]
    exact cancel_blockUpper_det hc hAd hA'd hdet hL₁ hL₂ hψ hadj⟩

/-- **Exchanging a block of an orthogonal sum.** Let `v` and `v'` be families with Gram matrices
`c * A` and `c * A'`, both left-orthogonal to a family `t`, where `c` is a non-zero-divisor, `A` has
unit determinant, and `A'` has non-zero-divisor determinant. If `u * det A * det A'` is a square,
then so is `u` times the Gram determinants of the spans `P` of `v` and `t` and `P'` of `v'` and
`t`, in any finite bases. -/
theorem isSquare_mul_det_mul_det_of_eq_span {c u : R}
    (hc : c ∈ nonZeroDivisors R) {ι κ ν ν' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {v v' : ι → M} {t : κ → M} {A A' : Matrix ι ι R}
    (hA : ∀ i j, B (v i) (v j) = c * A i j) (hA' : ∀ i j, B (v' i) (v' j) = c * A' i j)
    (hvt : ∀ i j, B (v i) (t j) = 0) (hv't : ∀ i j, B (v' i) (t j) = 0)
    (hAu : IsUnit A.det) (hA'd : A'.det ∈ nonZeroDivisors R) (hu : IsSquare (u * A.det * A'.det))
    {P P' : Submodule R M} (hP : P = Submodule.span R (Set.range (Sum.elim v t)))
    (hP' : P' = Submodule.span R (Set.range (Sum.elim v' t)))
    (d : Basis ν R P) (d' : Basis ν' R P') :
    IsSquare (u * ((B.restrict P).toMatrix d).det * ((B.restrict P').toMatrix d').det) := by
  have horth (w : ι → M) (hwt : ∀ i j, B (w i) (t j) = 0) (i : ι) (x : M)
      (hx : x ∈ Submodule.span R (Set.range t)) : B (w i) x = 0 :=
    LinearMap.mem_ker.mp ((Submodule.span_le (p := LinearMap.ker (B (w i)))).mpr
      (Set.range_subset_iff.mpr (hwt i)) hx)
  rw [Set.Sum.elim_range, Submodule.span_union] at hP hP'
  obtain ⟨r, hr⟩ := exists_det_toMatrix_mul_eq_unit_sq_mul_det_toMatrix_of_eq_sup hc hA hA'
    hAu.mem_nonZeroDivisors hA'd (horth v hvt) (horth v' hv't) hP hP' d d'
  obtain ⟨s, hs⟩ := hu
  let w : Rˣ := r * hAu.unit
  refine ⟨(w⁻¹ : Rˣ) * ((B.restrict P).toMatrix d).det * s, (w.isUnit.pow 2).mul_left_cancel ?_⟩
  have hL : (w : R) ^ 2 * (u * ((B.restrict P).toMatrix d).det *
      ((B.restrict P').toMatrix d').det) = ((B.restrict P).toMatrix d).det ^ 2 * (s * s) := by
    have hw : (w : R) = (r : R) * A.det := by simp [w]
    rw [hw]
    linear_combination u * ((B.restrict P).toMatrix d).det * A.det * hr.symm +
      ((B.restrict P).toMatrix d).det ^ 2 * hs
  have hR : (w : R) ^ 2 * (((w⁻¹ : Rˣ) : R) * ((B.restrict P).toMatrix d).det * s *
      (((w⁻¹ : Rˣ) : R) * ((B.restrict P).toMatrix d).det * s)) =
      ((B.restrict P).toMatrix d).det ^ 2 * (s * s) := by
    calc (w : R) ^ 2 * (((w⁻¹ : Rˣ) : R) * ((B.restrict P).toMatrix d).det * s *
          (((w⁻¹ : Rˣ) : R) * ((B.restrict P).toMatrix d).det * s))
        = ((w : R) * (w⁻¹ : Rˣ)) ^ 2 * (((B.restrict P).toMatrix d).det ^ 2 * (s * s)) := by ring
      _ = ((B.restrict P).toMatrix d).det ^ 2 * (s * s) := by simp
  exact hL.trans hR.symm

end GramFamily

end LinearMap.BilinForm
