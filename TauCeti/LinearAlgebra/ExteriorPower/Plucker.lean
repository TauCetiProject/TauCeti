/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

import TauCeti.Order.Hom.PowersetCard
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.Laplace
import TauCeti.LinearAlgebra.Matrix.Determinant.SumElim
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Plücker coordinates

For a family `x : Fin p → ι → R` of `p` vectors with coordinates in a linearly ordered type `ι`,
its Plücker coordinates are its maximal minors: for each `p`-element subset `s` of `ι`, the
determinant of the `p × p` matrix whose rows are the vectors `x i` restricted to the coordinates
in `s`, listed in increasing order. The subsets are indexed by Mathlib's `Set.powersetCard ι p`,
the index type of the induced basis of the exterior power.

For finite `ι`, the standard basis induces a basis of `⋀[R]^p (ι → R)`. In that basis,
the exterior product `x 0 ∧ ⋯ ∧ x (p - 1)` has these coordinates. For arbitrary `ι`,
a change of the family by a square matrix multiplies all coordinates by its determinant.
Over an integral domain, they vanish identically exactly when the family is linearly dependent.
Plücker coordinates give the point in
projective space attached to a subspace of `K^ι`, and heights of subspaces are heights of these
points.

The Cauchy–Binet formula expresses the determinant of the `p × p` product of two such families
as the sum of products of their Plücker coordinates. Over a commutative star ring, for instance
`ℂ`, applying it to a family and its conjugate writes the Hermitian Gram determinant of the
family as the sum of the squared absolute values of its Plücker coordinates.

Over a field, the Plücker coordinates of complementary orthogonal families are complementary
minors: if `x` and `y` are linearly independent families of `p` and `q` vectors with
`p + q = #ι`, and every `x i` has dot product zero with every `y j`, then, up to a common nonzero
factor and signs, the coordinate of `y` at a `q`-element subset `t` is the coordinate of `x` at
the complement of `t`. This is what makes the height of a subspace equal to the height of its
orthogonal complement.

The determinant identities hold over an arbitrary commutative ring. The comparison with linear
independence holds over an integral domain and the complementary minors over a field, while the
coprimality theorem for saturated submodules holds over a principal ideal domain with a normalized
gcd. The empty family has a single Plücker coordinate, equal to `1`, and a family of more than
`#ι` vectors has none.

## Main definitions

* `TauCeti.plucker x`: the Plücker coordinates of a family `x : Fin p → ι → R`.

## Main results

* `Module.Basis.exteriorPower_repr_ιMulti` gives the Plücker coordinates of a finite family
  in any linearly ordered basis, including an infinite basis.
* `TauCeti.plucker_eq_repr_ιMulti`: the Plücker coordinates are the coordinates of
  `exteriorPower.ιMulti R p x` in the exterior-power basis induced by `Pi.basisFun R ι`.
* `TauCeti.plucker_sum_smul`: replacing the family by its product with a square matrix
  multiplies the Plücker coordinates by the determinant of that matrix.
* `TauCeti.det_mul_transpose_eq_sum_plucker_mul`: the Cauchy–Binet formula.
* `Matrix.det_submatrix_mul_eq_sum`: its form for a minor of a product of matrices.
* `Matrix.det_mul_transpose_eq_sum_plucker_sq`: its Gram-determinant form for a matrix.
* `Matrix.det_mul_diagonal_mul_transpose_eq_sum_plucker_sq`: its weighted form: `det (A diag(d) Aᵀ)`
  is the sum of the squared maximal minors of `A` on the sets `s` of columns, each times the
  product of the weights `d` over `s`.
* `Matrix.plucker_mul_plucker_eq_det_mul_transpose`: the product of the maximal minors of `A` and
  `B` on the columns `s` is `det (A_s B_sᵀ)`, which needs no order on the rows or the columns. For
  `B = A` this is `Matrix.plucker_sq_eq_det_mul_transpose`.
* `Matrix.det_mul_transpose_eq_sum_powersetCard`: the Cauchy–Binet formula in these terms, for
  rows and columns indexed by arbitrary finite types.
* `Matrix.det_mul_transpose_nonneg` and `Matrix.det_mul_transpose_pos_iff`: over a commutative
  ring with a compatible linear order, the Gram determinant of a matrix is nonnegative; over a
  linearly ordered commutative ring, it is positive exactly when the rows are linearly independent.
* `TauCeti.det_mul_conjTranspose_eq_sum_plucker_mul_star`: its Hermitian form.
* `TauCeti.plucker_ne_zero_iff`: over an integral domain, the Plücker coordinates of a family are
  not all zero exactly when the family is linearly independent.
* `TauCeti.exists_plucker_eq_mul_plucker_compl_or_eq_neg`: the Plücker coordinates of
  complementary orthogonal families are complementary minors, up to a common nonzero factor and
  signs.
* `TauCeti.gcd_plucker_eq_one`: the Plücker coordinates of a basis of a saturated submodule of
  `R^ι` over a principal ideal domain are coprime.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), §2.8.
* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Ann. of Math. 177 (2013), §6.1, (6.13).

The proofs use Mathlib's exterior-power basis `Module.Basis.exteriorPower` and its coordinate
formula `exteriorPower.ιMultiDual_apply_ιMulti`, by Sophie Morel and Daniel Morrison. The
statement of `TauCeti.gcd_plucker_eq_one` is adapted from Ralf Stephan's
`Submodule.gcd_plucker_eq_one` in `ArithmeticHeights/RationalLattice.lean` of
[`rwst/Subspace-Theorems`](https://github.com/rwst/Subspace-Theorems/blob/9894a1c4baf805296b249e95575f0e16e8e1afa3/ArithmeticHeights/RationalLattice.lean),
commit `9894a1c4baf805296b249e95575f0e16e8e1afa3` (Apache 2.0); the proof here instead uses a
projection onto the saturated submodule and the Cauchy–Binet formula, so it works over any
principal ideal domain with a normalized gcd.
-/

public section

open Set Set.powersetCard exteriorPower

open scoped Matrix

namespace TauCeti

variable {R S ι : Type*} [CommRing R] [CommRing S] [LinearOrder ι] {p : ℕ}

/-- The Plücker coordinates of a family `x` of `p` vectors in `ι → R`: at a `p`-element subset `s`
of `ι`, the `p × p` minor of the matrix with rows `x i` on the columns in `s`, taken in increasing
order. -/
def plucker (x : Fin p → ι → R) (s : powersetCard ι p) : R :=
  (Matrix.of fun i j ↦ x i (ofFinEmbEquiv.symm s j)).det

/-- The Plücker coordinate at `s` is the minor on the columns in `s`. -/
theorem plucker_apply (x : Fin p → ι → R) (s : powersetCard ι p) :
    plucker x s = (Matrix.of fun i j ↦ x i (ofFinEmbEquiv.symm s j)).det := (rfl)

/-- A maximal minor on any enumeration of its columns is the Plücker coordinate on its sorted
range, multiplied by a permutation sign depending only on the enumeration. -/
theorem _root_.Function.Embedding.exists_perm_forall_det_submatrix_eq_sign_mul_plucker
    (e : Fin p ↪ ι) :
    ∃ σ : Equiv.Perm (Fin p), ∀ A : Matrix (Fin p) ι R, (A.submatrix id e).det =
      (σ.sign : R) * plucker A.row (ofFinEmb p ι e) := by
  set s := ofFinEmb p ι e
  set t := ofFinEmbEquiv.symm s
  obtain ⟨σ, hσ⟩ := (ofFinEmb_eq_iff_exists_perm e t.toEmbedding).mp
    (ofFinEmbEquiv.apply_symm_apply s).symm
  refine ⟨σ, fun A ↦ ?_⟩
  have he : A.submatrix id e = (A.submatrix id t).submatrix id σ := by
    ext i j
    exact congrArg (A i) (congrFun hσ j)
  have hp : (A.submatrix id t).det = plucker A.row s :=
    (plucker_apply A.row s).symm
  rw [he, Matrix.det_permute', hp]

/-- The empty family has Plücker coordinate `1`. -/
@[simp]
theorem plucker_fin_zero (x : Fin 0 → ι → R) (s : powersetCard ι 0) : plucker x s = 1 :=
  Matrix.det_isEmpty

/-- The Plücker coordinate of a single vector at the singleton `{i}` is its `i`-th coordinate. -/
@[simp]
theorem plucker_ofSingleton (x : Fin 1 → ι → R) (i : ι) : plucker x (ofSingleton i) = x 0 i := by
  simp only [plucker_apply, Matrix.det_fin_one, Matrix.of_apply, ofFinEmbEquiv_symm_ofSingleton]

/-- Plücker coordinates commute with ring homomorphisms applied to all coordinates. -/
theorem plucker_map (f : R →+* S) (x : Fin p → ι → R) (s : powersetCard ι p) :
    plucker (fun i k ↦ f (x i k)) s = f (plucker x s) := by
  rw [plucker_apply, plucker_apply, f.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp

/-- The maximal minors of a matrix with a ring homomorphism applied to all entries are the
images of the maximal minors of the matrix. -/
theorem _root_.Matrix.plucker_row_map (f : R →+* S) (A : Matrix (Fin p) ι R) :
    plucker (A.map f).row = f ∘ plucker A.row :=
  funext fun s ↦ plucker_map f A.row s

/-- Replacing a family by its product with a square matrix `A` multiplies its Plücker
coordinates by `det A`. -/
theorem plucker_sum_smul (A : Matrix (Fin p) (Fin p) R) (x : Fin p → ι → R)
    (s : powersetCard ι p) :
    plucker (fun i ↦ ∑ k, A i k • x k) s = A.det * plucker x s := by
  rw [plucker_apply, plucker_apply, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

/-- The determinant of a change of basis relates the Plücker coordinates after every
linear transformation, including singular transformations. -/
theorem exists_plucker_eq_smul {v w : Fin p → ι → R}
    (h : range w ⊆ Submodule.span R (range v)) :
    ∃ c : R, ∀ T : (ι → R) →ₗ[R] (ι → R), plucker (T ∘ w) = c • plucker (T ∘ v) := by
  choose coeff hcoeff using fun i ↦ (Submodule.mem_span_range_iff_exists_fun R).mp
    (h (mem_range_self i))
  let B := Matrix.of coeff
  refine ⟨B.det, fun T ↦ ?_⟩
  have he : T ∘ w = fun i ↦ ∑ j, B i j • (T ∘ v) j := by
    funext i
    simp only [Function.comp_apply, ← hcoeff i, map_sum, map_smul, B, Matrix.of_apply]
  rw [he]
  funext s
  exact plucker_sum_smul B (T ∘ v) s

/-- Applying row operations separately to two concatenated families scales their
maximal minors by the product of the two determinants. -/
theorem _root_.Matrix.plucker_append_mul {q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    (x : Matrix (Fin p) ι R) (y : Matrix (Fin q) ι R) (s) :
    plucker (Fin.append (A * x).row (B * y).row) s =
      A.det * B.det * plucker (Fin.append x.row y.row) s := by
  let C := (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hC : C * Matrix.of (Fin.append x.row y.row) =
      Matrix.of (Fin.append (A * x).row (B * y).row) := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i <;>
      simp [C, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv]
  have hd : C.det = A.det * B.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  have hf : (C * Matrix.of (Fin.append x.row y.row)).row =
      fun i ↦ ∑ k, C i k • Fin.append x.row y.row k := by
    ext i j
    simp [Matrix.mul_apply]
  have h := plucker_sum_smul C (Fin.append x.row y.row) s
  rw [← hf, hC, hd] at h
  exact h

/-- Subtracting combinations of a first row block from a second block leaves
all maximal minors of their concatenation unchanged. -/
theorem _root_.Matrix.plucker_append_sub_mul {q : ℕ} (x : Matrix (Fin p) ι R)
    (y : Matrix (Fin q) ι R) (C : Matrix (Fin q) (Fin p) R) (s) :
    plucker (Fin.append x.row (y - C * x).row) s =
      plucker (Fin.append x.row y.row) s := by
  let L := (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 (-C)
    (1 : Matrix (Fin q) (Fin q) R)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  have hL : L * Matrix.of (Fin.append x.row y.row) =
      Matrix.of (Fin.append x.row (y - C * x).row) := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i <;>
      simp [L, Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp finSumFinEquiv,
        sub_eq_add_neg, add_comm]
  have hd : L.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
    simp
  have hf : (L * Matrix.of (Fin.append x.row y.row)).row =
      fun i ↦ ∑ k, L i k • Fin.append x.row y.row k := by
    ext i j
    simp [Matrix.mul_apply]
  have h := plucker_sum_smul L (Fin.append x.row y.row) s
  rwa [← hf, hL, hd, one_mul] at h

/-- In any ordered basis, each coordinate of an exterior product is the corresponding
Plücker coordinate of the family. The basis can be infinite. -/
theorem _root_.Module.Basis.exteriorPower_repr_ιMulti {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (v : Fin p → M) (s : powersetCard ι p) :
    (b.exteriorPower p).repr (ιMulti R p v) s = plucker (fun i j ↦ b.repr (v i) j) s := by
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti, plucker_apply]
  simp only [Module.Basis.coord_apply]

/-- The Plücker coordinates of `x` are the coordinates of the exterior product of `x` in the basis
of `⋀[R]^p (ι → R)` induced by the standard basis of `ι → R`. -/
theorem plucker_eq_repr_ιMulti [Finite ι] (x : Fin p → ι → R) (s : powersetCard ι p) :
    plucker x s = ((Pi.basisFun R ι).exteriorPower p).repr (ιMulti R p x) s := by
  simp only [Module.Basis.exteriorPower_repr_ιMulti, Pi.basisFun_repr]

/-- The basis vector of `⋀[R]^p (ι → R)` at `s` pairs with the exterior product of `p` linear
forms to give the minor of their coefficient matrix on the coordinates in `s`. -/
private theorem pairingDual_ιMulti_exteriorPower_basisFun [Fintype ι]
    (y : Fin p → ι → R) (s : powersetCard ι p) :
    pairingDual R (ι → R) p (ιMulti R p fun j ↦ Fintype.linearCombination R (y j))
        ((Pi.basisFun R ι).exteriorPower p s) = plucker y s := by
  classical
  rw [basis_apply, ιMulti_family, pairingDual_ιMulti_ιMulti, plucker_apply,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Fintype.linearCombination_apply, Pi.single_apply]

/-- **The Cauchy–Binet formula.** The determinant of the `p × p` matrix of pairwise products
`∑ₖ x i k * y j k` is the sum over the `p`-element subsets `s` of `ι` of the products of the
Plücker coordinates of `x` and `y` at `s`. For `p > #ι` both sides vanish. -/
theorem det_mul_transpose_eq_sum_plucker_mul [Fintype ι] (x y : Fin p → ι → R) :
    (Matrix.of x * (Matrix.of y).transpose).det = ∑ s, plucker x s * plucker y s := by
  classical
  set b := (Pi.basisFun R ι).exteriorPower p
  set φ := pairingDual R (ι → R) p (ιMulti R p fun j ↦ Fintype.linearCombination R (y j))
  have h : (Matrix.of x * (Matrix.of y).transpose).det = φ (ιMulti R p x) := by
    rw [pairingDual_ιMulti_ιMulti]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp [Matrix.mul_apply, Fintype.linearCombination_apply]
  rw [h, ← b.sum_repr (ιMulti R p x), map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, pairingDual_ιMulti_exteriorPower_basisFun, ← plucker_eq_repr_ιMulti, smul_eq_mul]

/-- **The Cauchy–Binet formula for a minor of a product**: the minor of `A * B` on the rows `row`
and the columns `col` is the sum, over the `r`-subsets `T` of the middle index type listed in
increasing order, of the minor of `A` on the rows `row` and the columns `T` times the minor of `B`
on the rows `T` and the columns `col`. -/
theorem _root_.Matrix.det_submatrix_mul_eq_sum {α β : Type*} [Fintype ι] (A : Matrix α ι R)
    (B : Matrix ι β R) {r : ℕ} (row : Fin r → α) (col : Fin r → β) :
    ((A * B).submatrix row col).det = ∑ T : powersetCard ι r,
      (A.submatrix row (ofFinEmbEquiv.symm T)).det *
        (B.submatrix (ofFinEmbEquiv.symm T) col).det := by
  -- The slices `A.submatrix row id` and `B.submatrix id col` are the families `x` and `yᵀ`.
  let x : Fin r → ι → R := fun i k ↦ A (row i) k
  let y : Fin r → ι → R := fun j k ↦ B k (col j)
  have hAB : (A * B).submatrix row col = Matrix.of x * (Matrix.of y).transpose :=
    Matrix.submatrix_mul A B row id col Function.bijective_id
  rw [hAB, det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  -- Both factors are the minors by definition, the second after transposing.
  rw [plucker_apply, plucker_apply,
    ← Matrix.det_transpose (Matrix.of fun j i ↦ y j (ofFinEmbEquiv.symm T i))]
  rfl

/-- **The Cauchy–Binet formula for a Gram determinant.** The determinant of `A Aᵀ` is the sum of
the squares of the maximal minors of `A`, the Plücker coordinates of its rows. -/
theorem _root_.Matrix.det_mul_transpose_eq_sum_plucker_sq [Fintype ι] (A : Matrix (Fin p) ι R) :
    (A * A.transpose).det = ∑ s, plucker A.row s ^ 2 := by
  have hA : Matrix.of A.row = A := by ext; simp only [Matrix.of_apply, Matrix.row_apply]
  simpa [sq, hA] using det_mul_transpose_eq_sum_plucker_mul A.row A.row

/-- The product of the maximal minors of `A` and `B` on a set `s` of columns is the determinant
`det (A_s B_sᵀ)`, where `A_s` and `B_s` consist of the columns of `A` and `B` in `s`. The right side
involves neither the enumeration `r` of the rows nor the order on the columns. -/
theorem _root_.Matrix.plucker_mul_plucker_eq_det_mul_transpose {m : Type*} [Fintype m]
    [DecidableEq m] (A B : Matrix m ι R) (r : Fin p ≃ m) (s : powersetCard ι p) :
    plucker (A.submatrix r id).row s * plucker (B.submatrix r id).row s =
      (A.submatrix id (fun e : (s : Finset ι) ↦ (e : ι)) *
        (B.submatrix id (fun e : (s : Finset ι) ↦ (e : ι)))ᵀ).det := by
  let c : Fin p ≃ (s : Finset ι) := ((s : Finset ι).orderIsoOfFin s.property).toEquiv
  have hc (C : Matrix m ι R) :
      (Matrix.of fun i j ↦ (C.submatrix r id).row i (ofFinEmbEquiv.symm s j)) =
        (C.submatrix id (fun e : (s : Finset ι) ↦ (e : ι))).submatrix r c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.row_apply, Matrix.submatrix_apply, id_eq,
      ofFinEmbEquiv_symm_apply]
    exact congrArg (C (r i)) (Finset.coe_orderIsoOfFin_apply _ _ _).symm
  rw [plucker_apply, plucker_apply, hc, hc]
  nth_rw 2 [← Matrix.det_transpose]
  rw [← Matrix.det_mul, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.det_submatrix_equiv_self]

/-- The square of the maximal minor of `A` on a set `s` of columns is the Gram determinant
`det (A_s A_sᵀ)`, where `A_s` consists of the columns of `A` in `s`. The right side involves
neither the enumeration `r` of the rows nor the order on the columns. -/
theorem _root_.Matrix.plucker_sq_eq_det_mul_transpose {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m ι R) (r : Fin p ≃ m) (s : powersetCard ι p) :
    plucker (A.submatrix r id).row s ^ 2 =
      (A.submatrix id (fun e : (s : Finset ι) ↦ (e : ι)) *
        (A.submatrix id (fun e : (s : Finset ι) ↦ (e : ι)))ᵀ).det := by
  rw [sq, Matrix.plucker_mul_plucker_eq_det_mul_transpose]

/-- A sum over the `p`-element sets of columns weighted by products of maximal minors of `A` and
`B`, in terms of the determinants `det (A_s B_sᵀ)`. The right side involves neither the enumeration
`r` of the rows nor the order on the columns. -/
theorem _root_.Matrix.sum_plucker_mul_plucker_mul_eq_sum_powersetCard {m : Type*} [Fintype m]
    [DecidableEq m] [Fintype ι] (A B : Matrix m ι R) (r : Fin p ≃ m) (f : Finset ι → R) :
    ∑ s : powersetCard ι p,
        plucker (A.submatrix r id).row s * plucker (B.submatrix r id).row s * f s =
      ∑ s ∈ Finset.powersetCard p Finset.univ,
        (A.submatrix id (fun e : s ↦ (e : ι)) *
          (B.submatrix id (fun e : s ↦ (e : ι)))ᵀ).det * f s := by
  rw [← sum_eq_sum_powersetCard_univ]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.plucker_mul_plucker_eq_det_mul_transpose]

/-- A sum over the `p`-element sets of columns weighted by squared maximal minors, in terms of Gram
determinants. The right side involves neither the enumeration `r` of the rows nor the order on the
columns. -/
theorem _root_.Matrix.sum_plucker_sq_mul_eq_sum_powersetCard {m : Type*} [Fintype m]
    [DecidableEq m] [Fintype ι] (A : Matrix m ι R) (r : Fin p ≃ m) (f : Finset ι → R) :
    ∑ s : powersetCard ι p, plucker (A.submatrix r id).row s ^ 2 * f s =
      ∑ B ∈ Finset.powersetCard p Finset.univ,
        (A.submatrix id (fun e : B ↦ (e : ι)) *
          (A.submatrix id (fun e : B ↦ (e : ι)))ᵀ).det * f B := by
  simp_rw [sq, Matrix.sum_plucker_mul_plucker_mul_eq_sum_powersetCard]

/-- **The Cauchy–Binet formula**, for rows and columns indexed by arbitrary finite types:
`det (A Bᵀ)` is the sum of the determinants `det (A_s B_sᵀ)` over the sets `s` of as many columns as
there are rows, where `A_s` and `B_s` consist of the columns of `A` and `B` in `s`. For `B = A` it
expresses the Gram determinant `det (A Aᵀ)` through the Gram determinants `det (A_s A_sᵀ)`. -/
theorem _root_.Matrix.det_mul_transpose_eq_sum_powersetCard {m E : Type*} [Fintype m]
    [DecidableEq m] [Fintype E] (A B : Matrix m E R) :
    (A * Bᵀ).det = ∑ s ∈ Finset.powersetCard (Fintype.card m) (Finset.univ : Finset E),
      (A.submatrix id (fun e : s ↦ (e : E)) * (B.submatrix id (fun e : s ↦ (e : E)))ᵀ).det := by
  let := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  let r := (Fintype.equivFin m).symm
  have hof (C : Matrix m E R) : Matrix.of (C.submatrix r id).row = C.submatrix r id := by
    ext; simp only [Matrix.of_apply, Matrix.row_apply]
  have h := Matrix.sum_plucker_mul_plucker_mul_eq_sum_powersetCard A B r fun _ ↦ 1
  simp only [mul_one] at h
  rw [← h, ← det_mul_transpose_eq_sum_plucker_mul, hof, hof, Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.det_submatrix_equiv_self]

/-- Scaling the columns of a matrix by `d` multiplies its maximal minor on the columns `s` by the
product of the scalars `d i` over `i ∈ s`. -/
theorem _root_.Matrix.plucker_row_mul_diagonal [Fintype ι] (A : Matrix (Fin p) ι R) (d : ι → R)
    (s : powersetCard ι p) :
    plucker (A * Matrix.diagonal d).row s = plucker A.row s * ∏ i ∈ (s : Finset ι), d i := by
  rw [plucker_apply, plucker_apply, mul_comm, ← prod_comp_ofFinEmbEquiv_symm s d,
    ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

/-- **The weighted Cauchy–Binet formula.** For weights `d` on the columns of `A` and `B`, the
determinant of `A diag(d) Bᵀ` is the sum over the `p`-element subsets `s` of the columns of the
product of the maximal minors of `A` and `B` on `s` and of the weights over `s`. -/
theorem _root_.Matrix.det_mul_diagonal_mul_transpose_eq_sum_plucker_mul [Fintype ι]
    (A B : Matrix (Fin p) ι R) (d : ι → R) :
    (A * Matrix.diagonal d * B.transpose).det =
      ∑ s, plucker A.row s * plucker B.row s * ∏ i ∈ (s : Finset ι), d i := by
  have hof (C : Matrix (Fin p) ι R) : Matrix.of C.row = C := by
    ext; simp only [Matrix.of_apply, Matrix.row_apply]
  have h := det_mul_transpose_eq_sum_plucker_mul (A * Matrix.diagonal d).row B.row
  rw [hof, hof] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.plucker_row_mul_diagonal]
  ring

/-- **The weighted Cauchy–Binet formula for a Gram determinant.** For weights `d` on the columns of
`A`, the determinant of `A diag(d) Aᵀ` is the sum over the `p`-element subsets `s` of the columns of
the squared maximal minor of `A` on `s` times the product of the weights over `s`. -/
theorem _root_.Matrix.det_mul_diagonal_mul_transpose_eq_sum_plucker_sq [Fintype ι]
    (A : Matrix (Fin p) ι R) (d : ι → R) :
    (A * Matrix.diagonal d * A.transpose).det =
      ∑ s, plucker A.row s ^ 2 * ∏ i ∈ (s : Finset ι), d i := by
  simp_rw [Matrix.det_mul_diagonal_mul_transpose_eq_sum_plucker_mul, sq]

/-- Over a commutative ring with a compatible linear order, the Gram determinant `det (A * Aᵀ)` of
the rows of a matrix is nonnegative: by the Cauchy–Binet formula it is a sum of squares. -/
theorem _root_.Matrix.det_mul_transpose_nonneg {R m n : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n R) :
    0 ≤ (A * A.transpose).det := by
  -- Reindex the rows and columns by `Fin`, where the Cauchy–Binet formula applies.
  set e := Fintype.equivFin m
  set f := Fintype.equivFin n
  set B := A.submatrix e.symm f.symm
  have h : A * A.transpose = (B * B.transpose).submatrix e e := by
    simp [B, Matrix.transpose_submatrix]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_mul_transpose_eq_sum_plucker_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Over a linearly ordered commutative ring, the Gram determinant `det (A * Aᵀ)` of the rows of a
matrix is positive exactly when the rows are linearly independent. -/
theorem _root_.Matrix.det_mul_transpose_pos_iff {R m n : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype m] [DecidableEq m] [Fintype n] {A : Matrix m n R} :
    0 < (A * A.transpose).det ↔ LinearIndependent R A.row := by
  rw [← Matrix.det_mul_transpose_ne_zero_iff, (Matrix.det_mul_transpose_nonneg A).lt_iff_ne',
    ne_eq]

/-- **The Cauchy–Binet formula, Hermitian form.** Over a commutative star ring, the determinant
of the Hermitian Gram matrix `∑ₖ x i k * star (x j k)` of a family is the sum of the products of
its Plücker coordinates with their conjugates. -/
theorem det_mul_conjTranspose_eq_sum_plucker_mul_star [StarRing R] [Fintype ι]
    (x : Fin p → ι → R) :
    (Matrix.of x * (Matrix.of x).conjTranspose).det = ∑ s, plucker x s * star (plucker x s) := by
  have hx : (Matrix.of x).conjTranspose =
      (Matrix.of fun i k ↦ starRingEnd R (x i k)).transpose := by
    ext
    simp [starRingEnd_apply]
  rw [hx, det_mul_transpose_eq_sum_plucker_mul]
  simp_rw [plucker_map, starRingEnd_apply]

/-- Over an integral domain, the Plücker coordinates of a family are not all zero exactly when
it is linearly independent. -/
theorem plucker_ne_zero_iff [IsDomain R] (x : Fin p → ι → R) :
    plucker x ≠ 0 ↔ LinearIndependent R x := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    rw [plucker_apply] at hs
    have he : (LinearMap.funLeft R R (ofFinEmbEquiv.symm s)) ∘ x =
        (Matrix.of fun i j ↦ x i (ofFinEmbEquiv.symm s j)).row := by
      funext i j
      rw [Function.comp_apply, LinearMap.funLeft_apply, Matrix.row_apply, Matrix.of_apply]
    apply LinearIndependent.of_comp (LinearMap.funLeft R R (ofFinEmbEquiv.symm s))
    rw [he]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hs
  · intro hx
    obtain ⟨e, he⟩ := LinearIndependent.exists_det_submatrix_ne_zero (A := Matrix.of x)
      (by simpa only [Matrix.row_of] using hx)
    obtain ⟨σ, hσ⟩ := e.exists_perm_forall_det_submatrix_eq_sign_mul_plucker (R := R)
    refine Function.ne_iff.2 ⟨ofFinEmb p ι e, ?_⟩
    intro h
    exact he (by simp [hσ (Matrix.of x), h])

section Field

variable {K : Type*} [Field K]

/-! ### Complementary minors -/

variable [Fintype ι] {q : ℕ}

/-- The Plücker coordinate of `y` at `t` is the determinant of the pairings of `y` with the
standard basis vectors at the elements of `t`. -/
private theorem plucker_eq_det_mul_transpose_single (y : Fin q → ι → K) (t : powersetCard ι q) :
    plucker y t = (Matrix.of y *
      (Matrix.of fun j ↦ Pi.single (ofFinEmbEquiv.symm t j) (1 : K)).transpose).det := by
  rw [plucker_apply]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Pi.single_apply, Function.swap]

/-- Against any identification `e` of the index types, the determinant of `x` followed by the
standard basis vectors at the elements of `t` is, up to sign, the Plücker coordinate of `x` at the
complement of `t`. -/
private theorem exists_det_sumElim_single_eq (hm : p + q = Fintype.card ι)
    (e : Fin p ⊕ Fin q ≃ ι) (x : Fin p → ι → K) (t : powersetCard ι q) :
    ∃ ε : ℤˣ, (Matrix.of fun a b ↦
        Sum.elim x (fun j ↦ Pi.single (ofFinEmbEquiv.symm t j) (1 : K)) a (e b)).det =
      ((ε : ℤ) : K) * plucker x (compl hm t) := by
  set f := ofFinEmbEquiv.symm (compl hm t)
  set g := ofFinEmbEquiv.symm t
  have hfg : ∀ i j, f i ≠ g j := fun i j h ↦ by
    have h₁ := (mem_range_ofFinEmbEquiv_symm_iff_mem (compl hm t) (f i)).1 ⟨i, rfl⟩
    have h₂ := (mem_range_ofFinEmbEquiv_symm_iff_mem t (g j)).1 ⟨j, rfl⟩
    exact mem_compl.1 h₁ (h ▸ h₂)
  have hσ : Function.Bijective (Sum.elim g f) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨g.injective.sumElim f.injective fun j i h ↦ hfg i j h.symm, by simp [hm, add_comm]⟩
  -- Transposing and listing the unit columns first puts this in the shape of the
  -- complementary-minor formula for block-column determinants.
  refine ⟨Equiv.Perm.sign ((Equiv.ofBijective _ hσ).symm.trans
    (e.symm.trans (Equiv.sumComm _ _)).symm), ?_⟩
  have h : (Matrix.of fun a b ↦ Sum.elim x (fun j ↦ Pi.single (g j) (1 : K)) a (e b)) =
      (((Matrix.fromCols ((1 : Matrix ι ι K).submatrix id g) (Matrix.of x).transpose).submatrix
        id (e.symm.trans (Equiv.sumComm _ _))).submatrix e e).transpose := by
    ext a b
    rcases a with i | j <;> simp [Pi.single_apply, Matrix.one_apply]
  rw [h, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromCols_one_submatrix_eq_sign_smul_det_submatrix _ hσ, Units.smul_def,
    zsmul_eq_mul, plucker_apply, ← Matrix.det_transpose]
  refine congrArg (_ * ·) (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
  simp [f]

/-- **Complementary minors.** Let `x` and `y` be linearly independent families of `p` and `q`
vectors in `K^ι`, with `p + q = #ι`, such that every `x i` has dot product zero with every `y j`;
so `y` is a basis of the orthogonal complement of the span of `x`. Then, up to a common nonzero
factor `c` and signs, the Plücker coordinate of `y` at a `q`-element subset `t` of `ι` is the
Plücker coordinate of `x` at the complement of `t`. -/
theorem exists_plucker_eq_mul_plucker_compl_or_eq_neg (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ t : powersetCard ι q,
      plucker y t = c * plucker x (compl hm t) ∨ plucker y t = -(c * plucker x (compl hm t)) := by
  have hsurj : Function.Surjective (Matrix.of y).mulVec := hy.mulVec_surjective
  choose w hw using fun j ↦ hsurj (Pi.single j 1)
  -- The vectors orthogonal to every `y j` are the span of `x`, by counting dimensions.
  have hker := (Matrix.ker_mulVecLin_eq_span_of_dotProduct_eq_zero (A := Matrix.of y)
    (by simpa only [Fintype.card_fin] using hm) hx (by rwa [Matrix.row_of])
    (by simpa only [Matrix.row_of] using hxy)).le
  obtain ⟨e⟩ : Nonempty (Fin p ⊕ Fin q ≃ ι) := ⟨Fintype.equivOfCardEq (by simp [hm])⟩
  set D := (Matrix.of fun a b ↦ Sum.elim x w a (e b)).det
  have key : ∀ t, ∃ ε : ℤˣ, plucker y t * D = ((ε : ℤ) : K) * plucker x (compl hm t) := by
    intro t
    obtain ⟨ε, hε⟩ := exists_det_sumElim_single_eq hm e x t
    exact ⟨ε, by
      rw [plucker_eq_det_mul_transpose_single, ← Matrix.det_sumElim_eq_det_mul e hker hw, hε]⟩
  -- Some Plücker coordinate of `x` is nonzero, so `D` is nonzero.
  have hD : D ≠ 0 := by
    obtain ⟨s, hs⟩ : ∃ s, plucker x s ≠ 0 := Function.ne_iff.1 ((plucker_ne_zero_iff x).2 hx)
    obtain ⟨ε, hε⟩ := key ((compl hm).symm s)
    rw [Equiv.apply_symm_apply] at hε
    rintro h
    rw [h, mul_zero, eq_comm, mul_eq_zero] at hε
    exact hε.elim (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) hs
  refine ⟨D⁻¹, inv_ne_zero hD, fun t ↦ ?_⟩
  obtain ⟨ε, hε⟩ := key t
  rw [← eq_mul_inv_iff_mul_eq₀ hD] at hε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left
    rw [hε]
    simp [mul_comm]
  · right
    rw [hε]
    simp [mul_comm]

end Field

/-- **The Plücker coordinates of a saturated basis over a PID are coprime.** Let `N` be a
saturated submodule of `R^ι`: it contains every `z` of which it contains a nonzero multiple. Then
the Plücker coordinates of any basis of `N` have normalized greatest common divisor `1`. -/
theorem gcd_plucker_eq_one [IsDomain R] [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    [Fintype ι] {N : Submodule R (ι → R)}
    (hN : ∀ (c : R) (z : ι → R), c ≠ 0 → c • z ∈ N → z ∈ N) (b : Module.Basis (Fin p) R N) :
    Finset.univ.gcd (plucker fun i ↦ (b i : ι → R)) = 1 := by
  classical
  -- Saturation makes the finitely generated quotient torsion-free, hence free over the PID.
  have : Module.IsTorsionFree R ((ι → R) ⧸ N) :=
    Submodule.isTorsionFree_quotient_iff.mpr fun c z hc ↦ hN c z hc.ne_zero
  obtain ⟨P, hP⟩ := N.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  let π := b.repr.toLinearMap ∘ₗ N.projectionOnto P hP
  let y : Fin p → ι → R := fun i j ↦ π (Pi.single j 1) i
  have hπ (v : ι → R) (i : Fin p) : π v i = ∑ j, v j * y i j := by
    conv_lhs => rw [← (Pi.basisFun R ι).sum_repr v]
    simp [y]
  -- The projected basis coordinates give a right inverse to the matrix of basis vectors.
  have hxy : Matrix.of (fun i ↦ (b i : ι → R)) * (Matrix.of y).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [π, Matrix.one_apply, Finsupp.single_apply, eq_comm] using (hπ (b i) j).symm
  -- Cauchy–Binet expresses 1 as a linear combination of the maximal minors.
  have hdvd : Finset.univ.gcd (plucker fun i ↦ (b i : ι → R)) ∣ (1 : R) := by
    rw [← Matrix.det_one (n := Fin p), ← hxy, det_mul_transpose_eq_sum_plucker_mul]
    exact Finset.dvd_sum fun s hs ↦ dvd_mul_of_dvd_left (Finset.gcd_dvd hs) _
  simpa only [Finset.normalize_gcd] using normalize_eq_one.mpr (isUnit_of_dvd_one hdvd)

end TauCeti
