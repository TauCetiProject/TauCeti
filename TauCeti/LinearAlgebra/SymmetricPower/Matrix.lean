/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Data.Sym.Card
import TauCeti.LinearAlgebra.SymmetricPower.Charpoly
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-!
# Symmetric powers of matrices

Let `A` be a matrix over a commutative semiring `R`, with rows indexed by `ι` and columns indexed by
`κ`. Its `n`-th symmetric power is the matrix of `Sym^n A : Sym^n (R^κ) → Sym^n (R^ι)` in the bases
of monomials, which are indexed by the unordered `n`-tuples `Sym κ n` and `Sym ι n`. It is
multiplicative in `A` and commutes
with ring homomorphisms, so its entries are polynomials in those of `A` with natural coefficients
that do not depend on `R`.

## Main definitions

* `Matrix.symmetricPower`: the `n`-th symmetric power of a matrix.

## Main results

* `Matrix.symmetricPower_apply_ofFn`: its entries.
* `Matrix.symmetricPower_apply_eq_coeff_polynomialAction`: for a square matrix, they are the
  coefficients of the monomials with the variables substituted along the matrix.
* `Module.Basis.linearMap_toMatrix_symmetricPower_map`: the matrix of `Sym^n f`, for a linear
  map `f` between free modules, is the symmetric power of the matrix of `f`.
* `Matrix.symmetricPower_one`, `Matrix.symmetricPower_mul`, `Matrix.symmetricPower_map`,
  `Matrix.symmetricPower_smul`: the identity, products, ring homomorphisms and scalar multiples.
* `Matrix.symmetricPower_diagonal`: the symmetric power of a diagonal matrix is diagonal.
* `Matrix.symmetricPower_zero_right`, `Matrix.symmetricPower_one_right`: the exponents `0` and `1`.
* `Matrix.IsEigenvalueEnumeration.symmetricPower`: if the eigenvalues of `A` are the `α i`, those of
  its symmetric power are the products `∏_{i ∈ s} α i`.
* `Matrix.det_symmetricPower`: `det (Sym^n A) = det A ^ (r + n - 1).choose r` for a matrix `A` with
  `r` rows.

## References

* W. Fulton, J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991), §11.1
  and Appendix B.
-/

public section

open Module Polynomial

namespace Matrix

section CommSemiring

variable {R ι κ ν : Type*} [CommSemiring R] [Finite ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  [DecidableEq ν]

/-- **The symmetric power of a matrix** `A`: the matrix of the linear map `Sym^n A` from
`Sym^n (R^κ)` to `Sym^n (R^ι)` in the bases of monomials, indexed by the unordered `n`-tuples of
indices. -/
noncomputable def symmetricPower (A : Matrix ι κ R) (n : ℕ) : Matrix (Sym ι n) (Sym κ n) R :=
  LinearMap.toMatrix ((Pi.basisFun R κ).symmetricPower n) ((Pi.basisFun R ι).symmetricPower n)
    (SymmetricPower.map (ι := Fin n) A.mulVecLin)

variable (A : Matrix ι κ R) (B : Matrix κ ν R) (n : ℕ)

/-- The symmetric power of `A` is the matrix of `Sym^n A` in the bases of monomials. -/
theorem symmetricPower_def : A.symmetricPower n =
    LinearMap.toMatrix ((Pi.basisFun R κ).symmetricPower n) ((Pi.basisFun R ι).symmetricPower n)
      (SymmetricPower.map (ι := Fin n) A.mulVecLin) :=
  (rfl)

/-- **The entries of a symmetric power.** For any ordering `q` of an unordered tuple `t`, the entry
at `(s, t)` is the sum, over the orderings `p` of `s`, of the products of the entries of `A` at
`(p i, q i)`. -/
theorem symmetricPower_apply_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι κ R) (n : ℕ)
    (s : Sym ι n) (q : Fin n → κ) :
    A.symmetricPower n s (Sym.ofFn q) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → ι ↦ Sym.ofFn p = s), ∏ i, A (p i) (q i) := by
  simp [symmetricPower_def, Basis.linearMap_toMatrix_symmetricPower_map_apply_ofFn,
    LinearMap.toMatrix_eq_toMatrix']

/-- **The matrix of `Sym^n f`** in the bases induced by `b` and `c` is the symmetric power of the
matrix of `f` in the bases `b` and `c`. -/
@[simp]
theorem _root_.Module.Basis.linearMap_toMatrix_symmetricPower_map {M N : Type*} [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (b : Basis κ R M) (c : Basis ι R N)
    (f : M →ₗ[R] N) (n : ℕ) :
    LinearMap.toMatrix (b.symmetricPower n) (c.symmetricPower n)
        (SymmetricPower.map (ι := Fin n) f) = (LinearMap.toMatrix b c f).symmetricPower n := by
  classical
  have := Fintype.ofFinite ι
  ext s t
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  rw [b.linearMap_toMatrix_symmetricPower_map_apply_ofFn, symmetricPower_apply_ofFn]

@[simp]
theorem symmetricPower_one : (1 : Matrix κ κ R).symmetricPower n = 1 := by
  rw [symmetricPower_def, mulVecLin_one, SymmetricPower.map_id, LinearMap.toMatrix_id]

@[simp]
theorem symmetricPower_mul :
    (A * B).symmetricPower n = A.symmetricPower n * B.symmetricPower n := by
  simp only [symmetricPower_def]
  rw [mulVecLin_mul, SymmetricPower.map_comp,
    LinearMap.toMatrix_comp _ ((Pi.basisFun R κ).symmetricPower n)]

/-- The symmetric powers of matrices commute with ring homomorphisms. -/
theorem symmetricPower_map {S F : Type*} [CommSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) : (A.map f).symmetricPower n = (A.symmetricPower n).map f := by
  simpa only [symmetricPower_def, RingHom.coe_coe] using
    ((f : R →+* S).map_linearMap_toMatrix_symmetricPower_map (Pi.basisFun R κ) (Pi.basisFun R ι)
      (Pi.basisFun S κ) (Pi.basisFun S ι) A.mulVecLin (A.map f).mulVecLin
      (by simp [LinearMap.toMatrix_eq_toMatrix']) n).symm

@[simp]
theorem symmetricPower_smul (c : R) : (c • A).symmetricPower n = c ^ n • A.symmetricPower n := by
  simp only [symmetricPower_def]
  rw [← toLin'_apply', map_smul, toLin'_apply', SymmetricPower.map_smul_eq_pow_smul, map_smul,
    Fintype.card_fin]

/-- **The symmetric power of a diagonal matrix** is diagonal, and its entry at an unordered tuple is
the product of the entries listed by that tuple. -/
@[simp]
theorem symmetricPower_diagonal (d : κ → R) :
    (diagonal d).symmetricPower n = diagonal fun s : Sym κ n ↦ ((s : Multiset κ).map d).prod := by
  ext s t
  rw [symmetricPower_def, LinearMap.toMatrix_apply,
    Basis.map_symmetricPower_of_apply _ _ d fun i ↦ by simp [← Pi.single_smul],
    map_smul, Basis.repr_self]
  obtain rfl | hst := eq_or_ne s t
  · simp
  · simp [hst]

/-- The zeroth symmetric power of a square matrix is the identity matrix of size one. -/
@[simp]
theorem symmetricPower_zero_right (A : Matrix κ κ R) : A.symmetricPower 0 = 1 := by
  ext s t
  obtain rfl := Subsingleton.elim s (Sym.ofFn Fin.elim0)
  obtain rfl := Subsingleton.elim t (Sym.ofFn Fin.elim0)
  simp [symmetricPower_apply_ofFn, Subsingleton.elim _ (Fin.elim0 : Fin 0 → κ)]

/-- The first symmetric power of a matrix is the matrix itself, up to `Sym.oneEquiv`. -/
@[simp]
theorem symmetricPower_one_right :
    A.symmetricPower 1 = reindex Sym.oneEquiv Sym.oneEquiv A := by
  classical
  have := Fintype.ofFinite ι
  ext s t
  obtain ⟨i, rfl⟩ := Sym.oneEquiv.surjective s
  obtain ⟨j, rfl⟩ := Sym.oneEquiv.surjective t
  rw [← Sym.ofFn_eq_oneEquiv fun _ ↦ j, symmetricPower_apply_ofFn,
    Finset.sum_eq_single_of_mem (fun _ ↦ i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym.ofFn_eq_oneEquiv _⟩)]
  · simp [Sym.ofFn_eq_oneEquiv, -Sym.oneEquiv_apply]
  · intro p hp hne
    rw [Finset.mem_filter, Sym.ofFn_eq_oneEquiv, Sym.oneEquiv.apply_eq_iff_eq] at hp
    exact (hne (funext fun x ↦ Subsingleton.elim x 0 ▸ hp.2)).elim

open TauCeti MvPolynomial in
/-- **The entries of a symmetric power are coefficients of substituted monomials.** The entry at
`(s, t)` of the `d`-th symmetric power of a square matrix `A`, which for `A ∈ GL_n(R)` is a matrix
coefficient of `Symᵈ(Rⁿ)`, is the coefficient of `Xˢ` in `Xᵗ(A)`, the monomial `Xᵗ` with the
standard vectors substituted by their images under `A`, where `Xˢ` and `Xᵗ` are the monomials with
exponent vectors `Multiset.toFinsupp s` and `Multiset.toFinsupp t`. -/
theorem symmetricPower_apply_eq_coeff_polynomialAction {R σ : Type*} [CommSemiring R]
    [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) {d : ℕ} (s t : Sym σ d) :
    A.symmetricPower d s t =
      (polynomialAction A (monomial (Multiset.toFinsupp (t : Multiset σ)) 1)).coeff
        (Multiset.toFinsupp (s : Multiset σ)) := by
  have hX (p : Fin d → σ) :
      monomial (Multiset.toFinsupp (Sym.ofFn p : Multiset σ)) (1 : R) = ∏ i, X (p i) := by
    rw [← prod_map_X_eq_monomial]
    simp [List.prod_ofFn]
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  -- Multiply out `∏ i, ∑ j, A j (q i) * X j`; the terms with the monomial `Xˢ` are those of the
  -- orderings of `s`.
  simp only [symmetricPower_apply_ofFn, hX, map_prod, polynomialAction_X, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib, MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← map_prod, MvPolynomial.coeff_C_mul, ← hX, MvPolynomial.coeff_monomial]
  simp [Multiset.toFinsupp.injective.eq_iff, -Sym.coe_ofFn, eq_comm]

end CommSemiring

/-- **The eigenvalues of a symmetric power.** If the `α i` are the eigenvalues of `A`, with
multiplicity, then those of the `n`-th symmetric power of `A` are the products `∏_{i ∈ s} α i` over
the unordered `n`-tuples `s`. The matrix `A` need not be diagonalizable. -/
theorem IsEigenvalueEnumeration.symmetricPower {R κ : Type*} [CommRing R] [IsDomain R] [Fintype κ]
    [DecidableEq κ] {A : Matrix κ κ R} {α : κ → R} (h : A.IsEigenvalueEnumeration α) (n : ℕ) :
    (A.symmetricPower n).IsEigenvalueEnumeration fun s ↦ ((s : Multiset κ).map α).prod := by
  rw [isEigenvalueEnumeration_iff_charpoly_eq_prod] at h ⊢
  rw [symmetricPower_def, LinearMap.charpoly_toMatrix]
  -- The characteristic polynomials may be compared over the field of fractions of `R`.
  refine Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R)) ?_
  rw [A.mulVecLin.map_charpoly_symmetricPower_map_of_eq_prod
    (fun i ↦ algebraMap R (FractionRing R) (α i))
    (by simp [charpoly_mulVecLin, h, Polynomial.map_prod]) n]
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Polynomial.map_sub, map_X, map_C,
    map_multiset_prod (algebraMap R (FractionRing R)), Multiset.map_map, Function.comp_def]

/-- The determinant of a symmetric power of a matrix over an algebraically closed field. -/
private theorem det_symmetricPower_of_isAlgClosed {K κ : Type*} [Field K] [IsAlgClosed K]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ K) (n : ℕ) :
    (A.symmetricPower n).det =
      A.det ^ (Fintype.card κ + n - 1).choose (Fintype.card κ) := by
  obtain ⟨α, hα⟩ := exists_isEigenvalueEnumeration A
  rw [← (hα.symmetricPower n).prod_eq_det, Sym.prod_prod_map, hα.prod_eq_det]

/-- **The determinant of a symmetric power** of a matrix `A` with `r` rows over a commutative ring
is `det (Sym^n A) = det A ^ (r + n - 1).choose r`. For `r = 2` the exponent is
`n (n + 1) / 2`. -/
@[simp]
theorem det_symmetricPower {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ R) (n : ℕ) :
    (A.symmetricPower n).det =
      A.det ^ (Fintype.card κ + n - 1).choose (Fintype.card κ) := by
  -- The generic matrix over a polynomial ring specializes to `A`, and its coefficient ring embeds
  -- in an algebraically closed field, where both sides are products of eigenvalues.
  let P := MvPolynomial (κ × κ) ℤ
  let K := AlgebraicClosure (FractionRing P)
  let Y := mvPolynomialX κ κ ℤ
  let ι : P →+* K := (algebraMap (FractionRing P) K).comp (algebraMap P _)
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing P) K).injective.comp (IsFractionRing.injective P (FractionRing P))
  have hY : (Y.symmetricPower n).det =
      Y.det ^ (Fintype.card κ + n - 1).choose (Fintype.card κ) := hι <| by
    simp only [map_pow, RingHom.map_det, RingHom.mapMatrix_apply, ← symmetricPower_map,
      det_symmetricPower_of_isAlgClosed]
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : κ × κ ↦ A p.1 p.2) hY
  simp only [map_pow, RingHom.map_det, RingHom.mapMatrix_apply, ← symmetricPower_map] at h
  simpa only [Y, MvPolynomial.coe_eval₂Hom, mvPolynomialX_map_eval₂] using h

/-! ### Matrices of size two

The bijection `(TauCeti.symFinTwoEquiv n).trans Fin.revPerm` lists the monomials of degree `n` in
two variables as `x ^ n, x ^ (n - 1) y, …, y ^ n`, as in `TauCeti.symFinTwoBasis`. -/

/-- **The eigenvalues of a symmetric power of a `2 × 2` matrix** with eigenvalues `α 0` and `α 1`
are `α 0 ^ (n - j) * α 1 ^ j` for `0 ≤ j ≤ n`. -/
theorem IsEigenvalueEnumeration.reindex_symmetricPower_fin_two {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin 2) (Fin 2) R} {α : Fin 2 → R} (h : A.IsEigenvalueEnumeration α) (n : ℕ) :
    (reindex ((TauCeti.symFinTwoEquiv n).trans Fin.revPerm)
      ((TauCeti.symFinTwoEquiv n).trans Fin.revPerm) (A.symmetricPower n)).IsEigenvalueEnumeration
        fun j ↦ α 0 ^ (n - j : ℕ) * α 1 ^ (j : ℕ) := by
  rw [isEigenvalueEnumeration_reindex_iff]
  convert h.symmetricPower n with s
  obtain ⟨j, rfl⟩ := ((TauCeti.symFinTwoEquiv n).trans Fin.revPerm).symm.surjective s
  rw [Function.comp_apply, Equiv.apply_symm_apply,
    TauCeti.prod_map_symFinTwoEquiv_trans_revPerm_symm]

end Matrix
