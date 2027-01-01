/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Schur matrices

Let `R` be a commutative ring, `μ` a Young diagram and `z` an `N' × N` matrix over `R`. Replacing
the `N' × n` matrix of variables by the `N' × n` matrix `z * y`, `y` the `N × n` matrix of
variables (`Matrix.mvPolynomialMulLeft`), acts on the rows and commutes with the column operations,
so it maps the dual Weyl module `∇_R(d)` in `N'` rows into the one in `N` rows
(`TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`).
Expanding the image of a standard bideterminant in the standard basis gives the **Schur matrix**
`TauCeti.DualWeylModule.schurMatrix μ z`, with rows indexed by the semistandard tableaux of shape
`μ` in `N'` letters and columns by those in `N` letters:

`b_T(z * y) = ∑ U, schurMatrix μ z T U • b_U(y)`,

`b_T` the bideterminant of the tableau `T`
(`TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant`).
The coefficients are unique, since the standard bideterminants are linearly independent over every
ring, and they do not depend on the number `n ≥ μ.colLen 0` of columns of the matrix of variables.
Uniqueness gives everything else: base change, `S(g * z) = S(g) * S(z)` by substituting twice,
and the action of diagonal matrices, under which the standard bideterminants are weight vectors
(`TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant`).

For `N' = N` the Schur matrices form a representation of `GL_N(R)` on `R^{BoundedSSYT N μ}`. Read
a vector `v` as the linear functional `λ` on `∇_R(μ)` with `λ(b_U) = v U`. Then `S(g) *ᵥ v` is the
functional `f ↦ λ(f(g * y))`: `S(g)` acts on the linear functionals by precomposition with the
substitution `f ↦ f(g * y)`, a right action on `∇_R(μ)`, so that `g ↦ S(g)` is a left action on
the functionals. For instance `S(g)` moves the evaluation at a matrix `y`, whose vector `ev_y`
holds the values of the standard bideterminants at `y`, to the evaluation at `g * y`:
`S(g) *ᵥ ev_y = ev_{g * y}`. The character of the representation is the Schur polynomial.

A shape may have columns of the full height `N`, and its tableaux in `N` letters hold
`0, …, N - 1` in these columns. Let `ν` be a shape `μ` with `d` columns of height `N` prepended,
both with at most `N` rows. Deleting these columns (`TauCeti.BoundedSSYT.fullColumnsEquiv`, written
`e`) turns the bideterminant of a tableau of shape `ν` into `Δ(y) ^ d` times that of a tableau of
shape `μ`, `Δ(y)` the minor of `y` on all rows and the first `N` columns
(`TauCeti.DualWeylModule.bideterminant_ssytFilling_eq_pow_mul`). So the matrix
`S(z) = (schurMatrix ν z).submatrix id e.symm` is the unique matrix of the expansion
`b_T(z * y) = Δ(y) ^ d * ∑ U, S(z) T U • b_U(y)` over the tableaux `U` of the shape `μ` left after
deleting the first `d` full columns (`TauCeti.DualWeylModule.submatrix_schurMatrix_eq_iff`); `μ`
has no full column only when `d` is the number of full columns of `ν`. Evaluated at a matrix `y`
with leading `N × N` block `y₀`, this reads `det y₀ ^ d • (S(z) *ᵥ ev_y) = ev_{z * y}`, the two
evaluation vectors being those of `μ` and `ν`. For square `g` the Schur matrix of `ν` is
`det g ^ d` times that of `μ` (`TauCeti.DualWeylModule.schurMatrix_eq_det_pow_smul_submatrix`), so
that `S(z * g) = det g ^ d • (S(z) * schurMatrix μ g)`
(`TauCeti.DualWeylModule.submatrix_schurMatrix_mul_eq_det_pow_smul`). A shape with a column taller
than `N` has no tableau in `N` letters, and then `b_T(z * y) = 0`.

## Main definitions

* `TauCeti.DualWeylModule.schurMatrix μ z`: the Schur matrix of `z`.
* `TauCeti.DualWeylModule.schurMatrixHom μ` and `TauCeti.DualWeylModule.schurRep μ e`: the Schur
  matrices of square matrices as a monoid homomorphism, and the representation
  `g ↦ det g ^ e • schurMatrix μ g` of `GL_N(R)`.

## Main results

* `TauCeti.DualWeylModule.schurMatrix_apply`: the entries are the coordinates in the standard
  basis.
* `TauCeti.DualWeylModule.schurMatrix_eq_iff`: the Schur matrix is the unique matrix of
  coefficients of the expansion.
* `TauCeti.DualWeylModule.schurMatrix_map` and
  `TauCeti.DualWeylModule.map_schurMatrix_mvPolynomialX`: base change for `schurMatrix`; its
  entries are polynomials with integer coefficients in the entries of `z`, the same over every
  ring.
* `TauCeti.DualWeylModule.schurRep_map`: base change for the determinant-twisted representation
  `schurRep`.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix`: `S(z)ᴴ = S(z.map star)ᵀ` over a
  commutative star ring.
* `TauCeti.DualWeylModule.continuous_schurMatrix` and
  `TauCeti.DualWeylModule.continuous_coe_schurRep_comp`: continuity of `schurMatrix` over a
  topological ring and of `schurRep` along continuous families in `GL_N(K)` over a topological
  field `K` with continuous inversion.
* `TauCeti.DualWeylModule.schurMatrix_one`, `TauCeti.DualWeylModule.schurMatrix_mul` and
  `TauCeti.DualWeylModule.schurMatrix_smul`: `S(1) = 1`, `S(g * z) = S(g) * S(z)` for rectangular
  matrices, and `S(t • z) = t ^ |μ| • S(z)`.
* `TauCeti.DualWeylModule.schurMatrix_bot` and `TauCeti.DualWeylModule.schurRep_bot_zero`: the Schur
  matrices of the empty diagram are the identity, and its untwisted representation is trivial.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector` and
  `TauCeti.DualWeylModule.kroneckerPi_schurMatrix_mulVec_prod_evalVector`:
  `S(z) *ᵥ ev_y = ev_{z * y}` and its multi-place Kronecker-product lift.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single`: if the columns
  of `g` in `S` are those of the identity matrix and `δ` is supported on rows in `S`, then `S(g)`
  fixes the vector of the `δ`-coefficients of the standard bideterminants.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_single_highestWeight`: `S(z)` sends the
  highest-weight basis vector to the evaluation vector `ev_z`.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector_one_of_blockTriangular`: upper-triangular
  matrices act on `evalVector μ hμ 1` by the weight `μ.rowLen`.
* `TauCeti.DualWeylModule.schurMatrix_diagonal`: a diagonal matrix acts diagonally, by the monomial
  of the content of each tableau.
* `TauCeti.DualWeylModule.trace_schurMatrix_diagonal` and
  `TauCeti.DualWeylModule.trace_schurMatrix_diagonal_mul_det`: the character is the Schur
  polynomial, and Weyl's character formula in the cross-multiplied form: the character times the
  alternant `det (x_a ^ (N - 1 - b))` is the alternant `det (x_a ^ (μ.rowLen b + N - 1 - b))`.
* `TauCeti.DualWeylModule.trace_schurMatrix_eq_of_mul_eq_mul`: the character is a class function.
* `TauCeti.DualWeylModule.trace_schurMatrix_eq_eval_of_mul_eq_mul_diagonal` and
  `TauCeti.DualWeylModule.trace_schurMatrix_mul_det_of_mul_eq_mul_diagonal`: the same two formulas
  at a conjugate `P * diagonal x * P⁻¹` of a diagonal matrix, the second for `μ` with at most `N`
  rows.
* `TauCeti.DualWeylModule.schurMatrix_eq_det_pow_smul_submatrix`,
  `TauCeti.DualWeylModule.submatrix_schurMatrix_eq_iff`,
  `TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant_eq_pow_mul`,
  `TauCeti.DualWeylModule.det_pow_smul_submatrix_schurMatrix_mulVec_evalVector`,
  `TauCeti.DualWeylModule.submatrix_schurMatrix_mul_eq_det_pow_smul` and
  `prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector` (in
  `TauCeti.DualWeylModule`): full columns split off as powers of the determinant (single-place and
  multi-place).

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
* K. Akin, D. A. Buchsbaum, J. Weyman, *Schur functors and Schur complexes*, Adv. Math. **44**
  (1982), 207-278.

The definition of the Schur matrix as the unique coefficients of the expansion, and the proofs of
its properties from that uniqueness, follow the method of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/GLn/SchurModule/SchurMatrix.lean` (`New.schur`, `New.schur_map`, `New.schur_mul_left`,
`New.schur_diagonal`, `New.weyl_character`, `New.schur_mulVec_weylEval`), where it is set up for
the semi-invariants of a Borel subgroup and a basis that is not identified with the semistandard
tableaux. `schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single` is adapted and generalized from
`New.schur_mulVec_coeff_nablaBasis` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean` of the
same repository, at revision `72fead1`; here it holds over every commutative ring.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

/-! ### The Schur matrix -/

section SchurMatrix

variable {R : Type*} [CommRing R] {N N' N'' n : ℕ} (μ : YoungDiagram)

/-- The **Schur matrix** of an `N' × N` matrix `z` for the Young diagram `μ`: the matrix of the
coefficients of the expansion `b_T(z * y) = ∑ U, schurMatrix μ z T U • b_U(y)` of the standard
bideterminant of a tableau `T` in `N'` letters, at `z * y`, in the standard bideterminants of the
tableaux `U` in `N` letters (`TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant`). It is
read off in the matrix of variables with `μ.colLen 0` columns; by
`TauCeti.DualWeylModule.schurMatrix_eq_iff` any number `n ≥ μ.colLen 0` of columns gives the same
matrix. -/
noncomputable def schurMatrix (z : Matrix (Fin N') (Fin N) R) :
    Matrix (BoundedSSYT N' μ) (BoundedSSYT N μ) R :=
  Matrix.of fun T U => (standardBasis R N (n := μ.colLen 0) le_rfl).repr
    ⟨mvPolynomialMulLeft z (bideterminant R μ le_rfl (ssytFilling T)),
      mvPolynomialMulLeft_mem_dualWeylModule z (bideterminant_mem_dualWeylModule R μ le_rfl _)⟩ U

/-- **The entries of the Schur matrix are coordinates in the standard basis.** The entry of the
Schur matrix of `z` at the tableaux `T` and `U` is the coordinate at `b_U` of `b_T(z * y)` in the
standard basis of the dual Weyl module of the `N × μ.colLen 0` matrix of variables `y`. -/
theorem schurMatrix_apply (z : Matrix (Fin N') (Fin N) R) (T : BoundedSSYT N' μ)
    (U : BoundedSSYT N μ) :
    schurMatrix μ z T U = (standardBasis R N (n := μ.colLen 0) le_rfl).repr
      ⟨mvPolynomialMulLeft z (bideterminant R μ le_rfl (ssytFilling T)),
        mvPolynomialMulLeft_mem_dualWeylModule z (bideterminant_mem_dualWeylModule R μ le_rfl _)⟩
      U :=
  (rfl)

/-- The expansion that defines the Schur matrix, in the matrix of variables with `μ.colLen 0`
columns. -/
private theorem mvPolynomialMulLeft_bideterminant_colLen (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' μ) :
    mvPolynomialMulLeft z (bideterminant R μ le_rfl (ssytFilling T)) =
      ∑ U, schurMatrix μ z T U • bideterminant R μ (le_refl (μ.colLen 0)) (ssytFilling U) := by
  simp only [schurMatrix_apply]
  exact (sum_standardBasis_repr_smul le_rfl _).symm

/-- **The Schur matrix expands the substituted bideterminants.** For a tableau `T` of shape `μ` in
`N'` letters and the `N × n` matrix of variables `y`, `n ≥ μ.colLen 0`:
`b_T(z * y) = ∑ U, schurMatrix μ z T U • b_U(y)`, the sum running over the tableaux of shape `μ`
in `N` letters. -/
theorem mvPolynomialMulLeft_bideterminant (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' μ) :
    mvPolynomialMulLeft z (bideterminant R μ hμ (ssytFilling T)) =
      ∑ U, schurMatrix μ z T U • bideterminant R μ hμ (ssytFilling U) := by
  rw [← rename_bideterminant R μ le_rfl hμ, mvPolynomialMulLeft_rename,
    mvPolynomialMulLeft_bideterminant_colLen, map_sum]
  simp only [map_smul, rename_bideterminant]

/-- **Uniqueness of the Schur matrix.** For any number `n ≥ μ.colLen 0` of columns of the matrix of
variables, the Schur matrix of `z` is the only matrix `A` with `b_T(z * y) = ∑ U, A T U • b_U(y)`
for every tableau `T`. -/
theorem schurMatrix_eq_iff (hμ : μ.colLen 0 ≤ n) {z : Matrix (Fin N') (Fin N) R}
    {A : Matrix (BoundedSSYT N' μ) (BoundedSSYT N μ) R} :
    schurMatrix μ z = A ↔ ∀ T, mvPolynomialMulLeft z (bideterminant R μ hμ (ssytFilling T)) =
      ∑ U, A T U • bideterminant R μ hμ (ssytFilling U) := by
  refine ⟨fun h T => h ▸ mvPolynomialMulLeft_bideterminant μ hμ z T, fun h => ?_⟩
  exact matrix_eq_of_sum_smul_bideterminant_eq hμ fun T =>
    (mvPolynomialMulLeft_bideterminant μ hμ z T).symm.trans (h T)

/-! ### Base change and continuity -/

/-- **Base change.** The Schur matrix commutes with every homomorphism of commutative rings
`φ : R → S`, applied entrywise. -/
theorem schurMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ (z.map φ) = (schurMatrix μ z).map φ := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  have h := congrArg (MvPolynomial.map φ) (mvPolynomialMulLeft_bideterminant μ le_rfl z T)
  rw [map_mvPolynomialMulLeft, map_bideterminant, map_sum] at h
  simpa only [smul_eq_C_mul, map_mul, map_C, map_bideterminant, Matrix.map_apply] using h

/-- The conjugate transpose of a Schur matrix is the transpose of the Schur matrix of the
entrywise conjugate matrix, over every commutative star ring `R`. -/
theorem conjTranspose_schurMatrix [StarRing R] (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ z)ᴴ = (schurMatrix μ (z.map star))ᵀ := by
  have h : (schurMatrix μ z).map (starRingEnd R) = schurMatrix μ (z.map (starRingEnd R)) :=
    (schurMatrix_map μ (starRingEnd R) z).symm
  have hstar : (starRingEnd R : R → R) = star := funext starRingEnd_apply
  rw [hstar] at h
  rw [← Matrix.transpose_transpose (schurMatrix μ z)ᴴ, Matrix.conjTranspose_transpose, h]

/-- **The entries of a Schur matrix are integer polynomials in the entries of the matrix.** The
Schur matrix of `z` is obtained from the Schur matrix of the generic `N' × N` matrix over
`ℤ[x_{b,a}]` by evaluating its entries at `x_{b,a} = z b a`. -/
theorem map_schurMatrix_mvPolynomialX (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ (mvPolynomialX (Fin N') (Fin N) ℤ)).map (aeval fun p => z p.1 p.2) =
      schurMatrix μ z := by
  have h := schurMatrix_map μ (aeval (R := ℤ) fun p : Fin N' × Fin N => z p.1 p.2).toRingHom
    (mvPolynomialX (Fin N') (Fin N) ℤ)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [← h]
  congr 1
  ext b a
  simp

/-- **Continuity.** Over a topological ring the Schur matrix depends continuously on the matrix:
its entries are polynomials in the entries of `z`. -/
theorem continuous_schurMatrix [TopologicalSpace R] [IsTopologicalSemiring R] :
    Continuous (schurMatrix (R := R) (N := N) (N' := N') μ) := by
  have h : schurMatrix (R := R) (N := N) (N' := N') μ = fun z =>
      (schurMatrix μ (mvPolynomialX (Fin N') (Fin N) ℤ)).map (aeval fun p => z p.1 p.2) :=
    funext fun z => (map_schurMatrix_mvPolynomialX μ z).symm
  rw [h]
  refine continuous_pi fun T => continuous_pi fun U => ?_
  simp only [Matrix.map_apply, aeval_def, eval₂_eq_eval_map]
  exact (continuous_eval _).comp
    (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

/-! ### Multiplicativity -/

/-- The Schur matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem schurMatrix_one [DecidableEq (BoundedSSYT N μ)] :
    schurMatrix μ (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  simp [Matrix.one_apply, ite_smul]

/-- **Multiplicativity.** For rectangular matrices `g` (`N'' × N'`) and `z` (`N' × N`), the Schur
matrix of `g * z` is the product of the Schur matrices: substituting `z * y` into
`b_T(g * y') = ∑ U, S(g) T U • b_U(y')` gives `b_T(g * z * y)`. -/
@[simp]
theorem schurMatrix_mul (g : Matrix (Fin N'') (Fin N') R) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ (g * z) = schurMatrix μ g * schurMatrix μ z := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  rw [mvPolynomialMulLeft_mul, AlgHom.comp_apply, mvPolynomialMulLeft_bideterminant μ le_rfl g,
    map_sum]
  simp only [map_smul, mvPolynomialMulLeft_bideterminant μ le_rfl z, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_smul]

/-- The Schur matrices of square matrices, as a monoid homomorphism
`Matrix (Fin N) (Fin N) R →* Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R`. -/
noncomputable def schurMatrixHom [DecidableEq (BoundedSSYT N μ)] :
    Matrix (Fin N) (Fin N) R →* Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R where
  toFun := schurMatrix μ
  map_one' := schurMatrix_one μ
  map_mul' := schurMatrix_mul μ

@[simp]
theorem schurMatrixHom_apply [DecidableEq (BoundedSSYT N μ)] (g : Matrix (Fin N) (Fin N) R) :
    schurMatrixHom μ g = schurMatrix μ g :=
  (rfl)
/-- The **representation of weight `(μ, e)`** of `GL_N(R)`, `e ∈ ℤ`: the Schur matrices twisted
by a power of the determinant, `g ↦ det g ^ e • schurMatrix μ g`. -/
noncomputable def schurRep [DecidableEq (BoundedSSYT N μ)] (e : ℤ) :
    GL (Fin N) R →* GL (BoundedSSYT N μ) R :=
  MonoidHom.toHomUnits
    { toFun g := ((GeneralLinearGroup.det g ^ e : Rˣ) : R) • schurMatrix μ (g : Matrix _ _ R)
      map_one' := by simp
      map_mul' g h := by
        simp only [map_mul, mul_zpow, Units.val_mul, schurMatrix_mul, smul_mul_smul_comm] }

@[simp]
theorem coe_schurRep_apply [DecidableEq (BoundedSSYT N μ)] (e : ℤ) (g : GL (Fin N) R) :
    (schurRep μ e g : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) =
      ((GeneralLinearGroup.det g ^ e : Rˣ) : R) • schurMatrix μ (g : Matrix (Fin N) (Fin N) R) :=
  (rfl)

/-- Base change of `schurRep` along any ring homomorphism `φ : R →+* S`. -/
theorem schurRep_map {S : Type*} [CommRing S] [DecidableEq (BoundedSSYT N μ)]
    (φ : R →+* S) (e : ℤ) (g : GL (Fin N) R) :
    schurRep μ e (GeneralLinearGroup.map φ g) = GeneralLinearGroup.map φ (schurRep μ e g) := by
  have hg : (GeneralLinearGroup.map φ g : Matrix (Fin N) (Fin N) S) =
      (g : Matrix (Fin N) (Fin N) R).map φ := by
    ext i j
    simp only [GeneralLinearGroup.map_apply, Matrix.map_apply]
  have hdet : ((GeneralLinearGroup.det (GeneralLinearGroup.map φ g) ^ e : Sˣ) : S) =
      φ ((GeneralLinearGroup.det g ^ e : Rˣ) : R) := by
    rw [GeneralLinearGroup.map_det, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  ext i j
  simp only [coe_schurRep_apply, GeneralLinearGroup.map_apply, hg, hdet, schurMatrix_map,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]

/-- **Continuity of `schurRep`.** Over a topological field `K` with continuous inversion, if a
family of invertible matrices `g : X → GL (Fin N) K` varies continuously in
`Matrix (Fin N) (Fin N) K`, then so does `x ↦ (schurRep μ e (g x) : Matrix _ _ K)`. -/
theorem continuous_coe_schurRep_comp {X K : Type*} [TopologicalSpace X] [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) {g : X → GL (Fin N) K}
    (hg : Continuous fun x ↦ (g x : Matrix (Fin N) (Fin N) K)) :
    Continuous fun x ↦ (schurRep μ e (g x) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) K) := by
  have hdet : Continuous fun x ↦ ((g x : Matrix (Fin N) (Fin N) K).det) ^ e :=
    hg.matrix_det.zpow₀ e fun x ↦ Or.inl (Matrix.GeneralLinearGroup.det_ne_zero (g x))
  have hmat : Continuous fun x ↦ schurMatrix μ (g x : Matrix (Fin N) (Fin N) K) :=
    (continuous_schurMatrix (R := K) (N := N) (N' := N) (μ := μ)).comp hg
  have h : (fun x ↦ (schurRep μ e (g x) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) K)) =
      fun x ↦ ((g x : Matrix (Fin N) (Fin N) K).det) ^ e •
        schurMatrix μ (g x : Matrix (Fin N) (Fin N) K) := by
    funext x
    simp [coe_schurRep_apply]
  rw [h]
  exact hdet.smul hmat

/-! ### Evaluation vectors -/

/-- **The Schur matrix acts on evaluation vectors**: `S(z) *ᵥ ev_y = ev_{z * y}`. -/
theorem schurMatrix_mulVec_evalVector (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (y : Matrix (Fin N) (Fin n) R) :
    schurMatrix μ z *ᵥ evalVector μ hμ y = evalVector μ hμ (z * y) := by
  ext T
  rw [evalVector_apply, ← eval_mvPolynomialMulLeft, mvPolynomialMulLeft_bideterminant μ hμ,
    map_sum]
  simp [mulVec, dotProduct, smul_eval]

/-- Over any commutative ring `R`, if `g` agrees with the identity matrix on columns in `S` and
`δ` is supported on rows in `S`, then `schurMatrix μ g` fixes the vector of `δ`-coefficients of
the standard bideterminants. -/
theorem schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single (hμ : μ.colLen 0 ≤ n)
    {S : Set (Fin N)} {δ : Fin N × Fin n →₀ ℕ} (hδ : ∀ p ∈ δ.support, p.1 ∈ S)
    {g : Matrix (Fin N) (Fin N) R} (hg : ∀ a ∈ S, ∀ b : Fin N, g b a = if b = a then 1 else 0) :
    schurMatrix μ g *ᵥ (fun T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ) =
      fun T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ := by
  ext T
  have hact := congrArg (fun P ↦ P.coeff δ) (mvPolynomialMulLeft_bideterminant μ hμ g T)
  rw [coeff_mvPolynomialMulLeft_eq_of_support_subset hg hδ, coeff_sum] at hact
  simpa [mulVec, dotProduct, smul_eq_C_mul, coeff_C_mul] using hact.symm

/-- The Schur matrix of `z` sends the highest-weight basis vector to the evaluation vector at `z`:
the highest-weight basis vector is `ev_1`, and `S(z) *ᵥ ev_1 = ev_z`. -/
theorem schurMatrix_mulVec_single_highestWeight [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ N) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ z *ᵥ Pi.single (BoundedSSYT.highestWeight μ hμ) 1 = evalVector μ hμ z := by
  rw [← evalVector_one_eq_single_highestWeight, schurMatrix_mulVec_evalVector, Matrix.mul_one]

/-- **Multi-place evaluation identity (without full columns):** `kroneckerPi` of rectangular Schur
matrices acts on a pure tensor of evaluation vectors by left-multiplying each array `y τ` by `z τ`.
-/
theorem kroneckerPi_schurMatrix_mulVec_prod_evalVector
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ
        (fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) (y τ) (j τ)) =
      fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) (z τ * y τ) (j τ) := by
  rw [Matrix.kroneckerPi_mulVec_prod]
  funext j
  exact Finset.prod_congr rfl fun τ _ ↦
    congrFun (schurMatrix_mulVec_evalVector (μ τ) (hμ τ) (z τ) (y τ)) (j τ)

/-- Upper-triangular matrices act on the identity evaluation vector `evalVector μ hμ 1` by the
weight `μ.rowLen`. -/
theorem schurMatrix_mulVec_evalVector_one_of_blockTriangular (hμ : μ.colLen 0 ≤ N)
    {B : Matrix (Fin N) (Fin N) R} (hB : B.BlockTriangular id) :
    schurMatrix μ B *ᵥ evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R) =
      (∏ a : Fin N, B a a ^ μ.rowLen a) • evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R) := by
  rw [schurMatrix_mulVec_evalVector, Matrix.mul_one, evalVector_of_blockTriangular hμ hB]

/-- Right multiplication by an upper triangular matrix scales evaluation vectors by the
character of their column degrees. -/
theorem evalVector_mul_of_isUpperTriangular (hμ : μ.colLen 0 ≤ n)
    (Y : Matrix (Fin N) (Fin n) R) {B : Matrix (Fin n) (Fin n) R}
    (hB : B.IsUpperTriangular) :
    evalVector μ hμ (Y * B) =
      (∏ i : Fin n, B i i ^ μ.rowLen i) • evalVector μ hμ Y := by
  calc
    evalVector μ hμ (Y * B) =
        schurMatrix μ Y *ᵥ (schurMatrix μ B *ᵥ evalVector μ hμ 1) := by
      simp only [schurMatrix_mulVec_evalVector, Matrix.mul_one]
    _ = (∏ i : Fin n, B i i ^ μ.rowLen i) • evalVector μ hμ Y := by
      rw [schurMatrix_mulVec_evalVector_one_of_blockTriangular μ hμ hB, mulVec_smul,
        schurMatrix_mulVec_evalVector, Matrix.mul_one]

/-! ### Diagonal matrices and the character -/

/-- **Diagonal matrices act diagonally.** The Schur matrix of `diagonal x` is diagonal, with entry
`∏ a, x a ^ c_a` at the tableau `U`, `c_a` the number of entries of `U` equal to `a`. -/
theorem schurMatrix_diagonal [DecidableEq (BoundedSSYT N μ)] (x : Fin N → R) :
    schurMatrix μ (diagonal x) = diagonal fun U => ∏ a, x a ^ BoundedSSYT.weight U a := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  rw [mvPolynomialMulLeft_diagonal_bideterminant]
  simp [diagonal_apply, ite_smul, BoundedSSYT.weight_apply]

/-- Scaling just row `j` acts diagonally on the Schur coordinates, with eigenvalue
`z ^ T.weight j` on the tableau `T`. -/
theorem schurMatrix_diagonal_update [DecidableEq (BoundedSSYT N μ)] (j : Fin N) (z : R) :
    schurMatrix μ (diagonal (Function.update 1 j z)) =
      diagonal fun T : BoundedSSYT N μ ↦ z ^ T.weight j := by
  rw [schurMatrix_diagonal]
  congr 1
  funext T
  simp [Function.update_apply]

/-- **Homogeneity.** The Schur matrix of `t • z` is `t ^ |μ|` times that of `z`, `|μ|` the number
of cells of `μ`. -/
@[simp]
theorem schurMatrix_smul (t : R) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ (t • z) = t ^ μ.card • schurMatrix μ z := by
  classical
  rw [smul_eq_diagonal_mul, schurMatrix_mul, schurMatrix_diagonal]
  ext T U
  simp only [diagonal_mul, Finset.prod_pow_eq_pow_sum, BoundedSSYT.sum_weight, Matrix.smul_apply,
    smul_eq_mul]

/-- The Schur matrix of the empty diagram is the identity, for every square matrix. -/
@[simp]
theorem schurMatrix_bot [DecidableEq (BoundedSSYT N ⊥)] (g : Matrix (Fin N) (Fin N) R) :
    schurMatrix ⊥ g = 1 := by
  have h (z : Matrix (Fin N) (Fin N) R) : schurMatrix ⊥ (0 : Matrix (Fin N) (Fin N) R) =
      schurMatrix ⊥ z := by
    simpa [YoungDiagram.card] using schurMatrix_smul ⊥ 0 z
  rw [← h g, h 1, schurMatrix_one]

/-- The untwisted Schur representation of the empty diagram is trivial. -/
@[simp]
theorem schurRep_bot_zero [DecidableEq (BoundedSSYT N ⊥)] (g : GL (Fin N) R) :
    schurRep ⊥ 0 g = 1 :=
  Units.ext (by simp)

/-- **The character is the Schur polynomial.** The trace of the Schur matrix of `diagonal x` is the
Schur polynomial of `μ` in `N` variables evaluated at `x`. -/
theorem trace_schurMatrix_diagonal (x : Fin N → R) :
    trace (schurMatrix μ (diagonal x)) = eval x (diagramSchurPoly N R μ) := by
  classical
  rw [schurMatrix_diagonal, trace_diagonal, eval_diagramSchurPoly]

/-- **Weyl's character formula.** For a Young diagram `μ` with at most `N` rows, the trace of the
Schur matrix of `diagonal x` times the alternant `det (x a ^ (N - 1 - b))` is the alternant
`det (x a ^ (μ.rowLen b + N - 1 - b))`. -/
theorem trace_schurMatrix_diagonal_mul_det (hμ : μ.colLen 0 ≤ N) (x : Fin N → R) :
    trace (schurMatrix μ (diagonal x)) * det (of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ))) =
      det (of fun a b : Fin N => x a ^ (μ.rowLen b + (N - 1 - b))) := by
  have h := congrArg (eval x) (diagramSchurPoly_mul_alternant (R := R) N μ hμ)
  rw [map_mul, eval_alternant, eval_alternant] at h
  simp only [YoungDiagram.betaNumber_def] at h
  rw [trace_schurMatrix_diagonal, h]

/-! ### The character at conjugates of diagonal matrices -/

/-- **The character is a class function.** If `A * P = P * B` for an invertible `P`, the Schur
matrices of `A` and `B` have the same trace. -/
theorem trace_schurMatrix_eq_of_mul_eq_mul {A B : Matrix (Fin N) (Fin N) R} {P : GL (Fin N) R}
    (h : A * P = P * B) : trace (schurMatrix μ A) = trace (schurMatrix μ B) := by
  classical
  have hc := trace_units_conj' (Units.map (schurMatrixHom μ) P) (schurMatrix μ A)
  rw [Units.coe_map_inv, Units.coe_map, schurMatrixHom_apply, schurMatrixHom_apply] at hc
  rw [(Units.eq_inv_mul_iff_mul_eq P).2 h.symm, ← mul_assoc, schurMatrix_mul, schurMatrix_mul, hc]

/-- **The character at a conjugate of a diagonal matrix.** If `A * P = P * diagonal x` for an
invertible `P`, the trace of the Schur matrix of `A` is the Schur polynomial of `μ` evaluated at
`x`. -/
theorem trace_schurMatrix_eq_eval_of_mul_eq_mul_diagonal {A : Matrix (Fin N) (Fin N) R}
    {P : GL (Fin N) R} {x : Fin N → R} (h : A * P = P * diagonal x) :
    trace (schurMatrix μ A) = eval x (diagramSchurPoly N R μ) := by
  rw [trace_schurMatrix_eq_of_mul_eq_mul μ h, trace_schurMatrix_diagonal]

/-- **Weyl's character formula at a conjugate of a diagonal matrix.** If `A * P = P * diagonal x`
for an invertible `P` and `μ` has at most `N` rows, the trace of the Schur matrix of `A` times the
alternant `det (x a ^ (N - 1 - b))` is the alternant `det (x a ^ (μ.rowLen b + N - 1 - b))`. -/
theorem trace_schurMatrix_mul_det_of_mul_eq_mul_diagonal (hμ : μ.colLen 0 ≤ N)
    {A : Matrix (Fin N) (Fin N) R} {P : GL (Fin N) R} {x : Fin N → R}
    (h : A * P = P * diagonal x) :
    trace (schurMatrix μ A) * det (of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ))) =
      det (of fun a b : Fin N => x a ^ (μ.rowLen b + (N - 1 - b))) := by
  rw [trace_schurMatrix_eq_of_mul_eq_mul μ h, trace_schurMatrix_diagonal_mul_det μ hμ]

end SchurMatrix

/-! ### Full columns -/

section FullColumns

variable {R : Type*} [CommRing R] {N N' n d : ℕ} {μ ν : YoungDiagram}

variable (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
include hμ hν h

/-- **Uniqueness of the Schur matrix with the full columns split off.** Let `ν` be `μ` with `d`
columns of the full height `N` prepended, both with at most `N` rows, `e` deleting the full
columns, and `N ≤ n`. For an `N' × N` matrix `z`, `(schurMatrix ν z).submatrix id e.symm` is the
only matrix `A` with `b_T(z * y) = Δ(y) ^ d * ∑ U, A T U • b_U(y)` for every tableau `T` of shape
`ν` in `N'` letters, the sum running over the tableaux `U` of shape `μ` in `N` letters and `Δ(y)`
the minor of `y` on all rows and the first `N` columns. -/
theorem submatrix_schurMatrix_eq_iff (hN : N ≤ n) {z : Matrix (Fin N') (Fin N) R}
    {A : Matrix (BoundedSSYT N' ν) (BoundedSSYT N μ) R} :
    (schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm = A ↔
      ∀ T, mvPolynomialMulLeft z (bideterminant R ν (hν.trans hN) (ssytFilling T)) =
        mvPolynomialMinor R id (Fin.castLE hN) ^ d *
          ∑ U, A T U • bideterminant R μ (hμ.trans hN) (ssytFilling U) := by
  -- Multiplied by `Δ ^ d`, the standard bideterminants of shape `μ` are those of shape `ν`, so the
  -- expansion is the defining expansion of the Schur matrix of `ν`.
  have hA (T : BoundedSSYT N' ν) : mvPolynomialMinor R id (Fin.castLE hN) ^ d *
      ∑ U, A T U • bideterminant R μ (hμ.trans hN) (ssytFilling U) =
        ∑ V, A.submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h) T V •
          bideterminant R ν (hν.trans hN) (ssytFilling V) := by
    rw [Finset.mul_sum, ← (BoundedSSYT.fullColumnsEquiv hμ hν h).sum_comp]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, submatrix_apply, id, mul_smul_comm]
  simp only [hA, ← schurMatrix_eq_iff ν (hν.trans hN)]
  constructor
  · rintro rfl
    ext T V
    simp
  · intro hS
    ext T U
    simp [hS]

/-- **Schur matrices of rectangular matrices with the full columns split off.** Let `ν` be `μ` with
`d` columns of the full height `N` prepended, both with at most `N` rows, and `N ≤ n`. For an
`N' × N` matrix `z` and a tableau `T` of shape `ν` in `N'` letters,
`b_T(z * y) = Δ(y) ^ d * ∑ U, schurMatrix ν z T (e⁻¹ U) • b_U(y)`, the sum running over the tableaux
`U` of shape `μ` in `N` letters, `e` deleting the full columns and `Δ(y)` the minor of `y` on all
rows and the first `N` columns. -/
theorem mvPolynomialMulLeft_bideterminant_eq_pow_mul (hN : N ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' ν) :
    mvPolynomialMulLeft z (bideterminant R ν (hν.trans hN) (ssytFilling T)) =
      mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        ∑ U, schurMatrix ν z T ((BoundedSSYT.fullColumnsEquiv hμ hν h).symm U) •
          bideterminant R μ (hμ.trans hN) (ssytFilling U) := by
  simpa only [submatrix_apply, id] using (submatrix_schurMatrix_eq_iff hμ hν h hN).mp rfl T

/-- **The full columns of a Schur matrix.** Let `ν` be `μ` with `d` columns of the full height `N`
prepended, both with at most `N` rows. The Schur matrix of an `N × N` matrix `g` for `ν` is
`det g ^ d` times its Schur matrix for `μ`, the tableaux being matched by deleting the full columns
(`TauCeti.BoundedSSYT.fullColumnsEquiv`). -/
theorem schurMatrix_eq_det_pow_smul_submatrix (g : Matrix (Fin N) (Fin N) R) :
    schurMatrix ν g = g.det ^ d • (schurMatrix μ g).submatrix
      (BoundedSSYT.fullColumnsEquiv hμ hν h) (BoundedSSYT.fullColumnsEquiv hμ hν h) := by
  -- Substituting `g * y` multiplies `Δ(y)` by `det g`, so the expansion of `b_T(g * y)` along
  -- `Δ(y) ^ d` has the coefficients `det g ^ d • schurMatrix μ g`.
  have key := (submatrix_schurMatrix_eq_iff hμ hν h le_rfl (z := g)
    (A := (g.det ^ d • schurMatrix μ g).submatrix (BoundedSSYT.fullColumnsEquiv hμ hν h) id)).mpr
      fun T => by
        rw [bideterminant_ssytFilling_eq_pow_mul hμ hν h le_rfl, map_mul, map_pow,
          mvPolynomialMulLeft_mvPolynomialMinor, mvPolynomialMulLeft_bideterminant μ]
        simp only [submatrix_apply, id, Matrix.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul,
          map_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ => by ring
  ext T V
  simpa using congrFun (congrFun key T) (BoundedSSYT.fullColumnsEquiv hμ hν h V)

/-- **Evaluation vectors with the full columns split off.** Let `ν` be `μ` with `d` columns of the
full height `N` prepended, both with at most `N` rows, `e` deleting the full columns, and
`S(z) = (schurMatrix ν z).submatrix id e.symm`. For `N ≤ n`, an `N' × N` matrix `z` and an
`N × n` matrix `y` with leading `N × N` block `y₀`, `det y₀ ^ d • (S(z) *ᵥ ev_μ(y)) = ev_ν(z * y)`,
`ev_μ` and `ev_ν` the evaluation vectors of the shapes `μ` and `ν`. -/
theorem det_pow_smul_submatrix_schurMatrix_mulVec_evalVector (hN : N ≤ n)
    (z : Matrix (Fin N') (Fin N) R) (y : Matrix (Fin N) (Fin n) R) :
    (y.submatrix id (Fin.castLE hN)).det ^ d •
        ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ
          evalVector μ (hμ.trans hN) y) =
      evalVector ν (hν.trans hN) (z * y) := by
  have hΔ : eval (fun p => y p.1 p.2) (mvPolynomialMinor R id (Fin.castLE hN)) =
      (y.submatrix id (Fin.castLE hN)).det := by
    rw [← aeval_eq_eval, aeval_mvPolynomialMinor]
  ext T
  rw [evalVector_apply ν, ← eval_mvPolynomialMulLeft,
    mvPolynomialMulLeft_bideterminant_eq_pow_mul hμ hν h hN, map_mul, map_pow, hΔ, map_sum]
  simp [mulVec, dotProduct, smul_eval]

/-- **Multiplicativity with the full columns split off.** Let `ν` be `μ` with `d` columns of the
full height `N` prepended, both with at most `N` rows, and normalise the Schur matrix of an
`N' × N` matrix `z` as `S(z) = (schurMatrix ν z).submatrix id e.symm`, `e` deleting the full
columns. Then `S(z * g) = det g ^ d • S(z) * schurMatrix μ g` for every `N × N` matrix `g`. -/
theorem submatrix_schurMatrix_mul_eq_det_pow_smul (z : Matrix (Fin N') (Fin N) R)
    (g : Matrix (Fin N) (Fin N) R) :
    (schurMatrix ν (z * g)).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm =
      g.det ^ d • ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *
        schurMatrix μ g) := by
  rw [schurMatrix_mul, schurMatrix_eq_det_pow_smul_submatrix hμ hν h g]
  ext T U
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.mul_apply, id, smul_eq_mul,
    Finset.mul_sum, Equiv.apply_symm_apply]
  rw [← (BoundedSSYT.fullColumnsEquiv hμ hν h).sum_comp]
  refine Finset.sum_congr rfl fun V _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

end FullColumns

/-- **Multi-place evaluation vectors with the full columns split off.** At each place `τ`, let
`ν τ` be `μ τ` with `d τ` columns of the full height `N τ` prepended, both with at most `N τ` rows,
`e τ = BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)` deleting the full columns, and
`S(z τ) = (schurMatrix (ν τ) (z τ)).submatrix id (e τ).symm`. For `N τ ≤ n τ`, `N' τ × N τ`
matrices `z τ` and `N τ × n τ` matrices `y τ` with leading `N τ × N τ` blocks `y_τ₀`,
`(∏ τ, det y_τ₀ ^ d τ) • (kroneckerPi (fun τ ↦ S(z τ)) *ᵥ ev_μ(y)) = ev_ν(z * y)`,
where `ev_μ(y)` and `ev_ν(z * y)` are the pure tensors of evaluation vectors of shapes `μ τ` and
`ν τ`. -/
theorem prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector
    {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' n : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    (∏ τ, ((y τ).submatrix id (Fin.castLE (hN τ))).det ^ d τ) •
        (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
            (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ
          fun j ↦ ∏ τ, evalVector (μ τ) ((hμ τ).trans (hN τ)) (y τ) (j τ)) =
      fun j ↦ ∏ τ, evalVector (ν τ) ((hν τ).trans (hN τ)) (z τ * y τ) (j τ) := by
  rw [Matrix.kroneckerPi_mulVec_prod]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (det_pow_smul_submatrix_schurMatrix_mulVec_evalVector
      (hμ := hμ τ) (hν := hν τ) (h := h τ) (hN τ) (z τ) (y τ)) (j τ)

end DualWeylModule

end TauCeti
