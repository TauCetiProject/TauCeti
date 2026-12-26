/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Transpose
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic

/-!
# Products of leading principal minors as functions on `GLₙ`

For a partition `c`, let `Δ_c = ∏ₐ Δₐ ^ (cₐ - cₐ₊₁)` be the product of the leading principal
minors `Δₐ` of the generic matrix with weight `c` (`TauCeti.leadingMinorProd`), the highest weight
vector of E. Eischen, M. Harris, J.-S. Li and C. Skinner, Lemma 4.4.8. This file studies it as a
function on `GLₙ` over a commutative ring `R`, together with its twists

```text
F = Δ_c · det ^ e
```

by integer powers of the determinant (`TauCeti.GeneralLinear.leadingMinorFunction`), which extend
the construction from partitions `c` to all weakly decreasing integer vectors `c + e`.

The formulas `Δ_c(x y) = χ_c(x) Δ_c(y)` for a lower triangular `x` and
`Δ_c(x y) = Δ_c(x) χ_c(y)` for an upper triangular `y`, with `χ_c(b) = ∏ⱼ bⱼⱼ ^ cⱼ`, are stated
for the comultiplication of `O(GLₙ)`: they are identities between functions on `GLₙ × GLₙ`, that
is, they hold for points `x` and `y` with coefficients in every commutative `R`-algebra, not only
in `R`. They follow from the multiplicativity of leading principal minors
(`TauCeti.aeval_leadingMinorProd_mul_of_isLowerTriangular` and
`TauCeti.aeval_leadingMinorProd_mul_of_isUpperTriangular`) and from the evaluation of the
comultiplication of a polynomial function at a product of two generic matrices
(`TauCeti.GeneralLinear.map_comul_coordinateRingMap`).

## Main declarations

* `TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular` and
  `TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular`:
  `Δ_c(x y) = χ_c(x) Δ_c(y)` for a lower triangular `x`, and `Δ_c(x y) = Δ_c(x) χ_c(y)` for an
  upper triangular `y`.
* `TauCeti.GeneralLinear.leadingMinorFunction`: the function `F = Δ_c · det ^ e`.
* `TauCeti.GeneralLinear.leadingMinorFunction_mem_range_polynomialCoordinateBialgHom_iff`: over a
  nonzero ring, the function `F` is a polynomial in the matrix entries exactly when its weight
  `c + e` has nonnegative entries; for `e ≥ 0` this holds over every commutative ring
  (`TauCeti.GeneralLinear.leadingMinorFunction_mem_range_polynomialCoordinateBialgHom`).
* `TauCeti.GeneralLinear.determinantGroupLike_zpow_mem_range_polynomialCoordinateBialgHom_iff`:
  over a nonzero ring and for `n ≥ 1`, the function `det ^ e` is a polynomial in the matrix
  entries exactly when `e ≥ 0`, so the inverse of the determinant is not a polynomial.
* `TauCeti.GeneralLinear.counit_leadingMinorFunction` and
  `TauCeti.GeneralLinear.leadingMinorFunction_ne_zero`: `F` takes the value `1` at the identity
  matrix, so it is nonzero over a nonzero ring.
* `TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_leadingMinorFunction`: `F` is invariant
  under transposition, `F(gᵀ) = F(g)`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), Lemma 4.4.8, for the products `Δ_c` of leading principal minors and
  their weight.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.2 to II.2.6.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable (R : Type*) [CommRing R] {n : ℕ}

section Comul

variable {R} {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- **Leading minors at a product with a lower triangular left factor.** Let `f` and `g` be
algebra maps out of the coordinate algebra of `GLₙ`, with the image of the generic matrix under
`f` lower triangular. The image under `f ⊗ g` of the comultiplication of the product `Δ_c` of
leading principal minors is `∏ⱼ f(xⱼⱼ) ^ cⱼ ⊗ g(Δ_c)`: on points with coefficients in every
commutative `R`-algebra, `Δ_c(x y) = χ_c(x) Δ_c(y)` for a lower triangular matrix `x`. -/
theorem map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular
    {f : coordinateHopfAlgebra R n →ₐ[R] A}
    (hf : ((genericMatrix R n).map f).IsLowerTriangular)
    (g : coordinateHopfAlgebra R n →ₐ[R] B) (m : Fin n → ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) =
      (∏ j, f (genericMatrix R n j j) ^ leadingMinorWeight m j) ⊗ₜ[R]
        g (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m))) := by
  rw [map_comul_coordinateRingMap, aeval_leadingMinorProd_mul_of_isLowerTriangular
    (hf.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)))]
  -- Pull both tensor inclusions out of the evaluation and out of the product of diagonal entries,
  -- then multiply the two pure tensors, keeping the product collected.
  simp only [Matrix.map_apply, ← MvPolynomial.comp_aeval_apply, aeval_genericMatrix, ← map_pow,
    ← map_prod]
  simp [-map_prod, -map_pow]

/-- **Leading minors at a product with an upper triangular right factor.** Let `f` and `g` be
algebra maps out of the coordinate algebra of `GLₙ`, with the image of the generic matrix under
`g` upper triangular. The image under `f ⊗ g` of the comultiplication of the product `Δ_c` of
leading principal minors is `f(Δ_c) ⊗ ∏ⱼ g(xⱼⱼ) ^ cⱼ`: on points with coefficients in every
commutative `R`-algebra, `Δ_c(x y) = Δ_c(x) χ_c(y)` for an upper triangular matrix `y`. -/
theorem map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular
    (f : coordinateHopfAlgebra R n →ₐ[R] A) {g : coordinateHopfAlgebra R n →ₐ[R] B}
    (hg : ((genericMatrix R n).map g).IsUpperTriangular) (m : Fin n → ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) =
      f (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m))) ⊗ₜ[R]
        ∏ j, g (genericMatrix R n j j) ^ leadingMinorWeight m j := by
  rw [map_comul_coordinateRingMap, aeval_leadingMinorProd_mul_of_isUpperTriangular
    (hg.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)))]
  -- Pull both tensor inclusions out of the evaluation and out of the product of diagonal entries,
  -- then multiply the two pure tensors, keeping the product collected.
  simp only [Matrix.map_apply, ← MvPolynomial.comp_aeval_apply, aeval_genericMatrix, ← map_pow,
    ← map_prod]
  simp [-map_prod, -map_pow]

end Comul

/-! ### The determinant twists -/

/-- The function `g ↦ det(g) ^ e ∏ₐ Δₐ(g) ^ mₐ` on `GLₙ`, where `Δₐ` is the leading principal
minor on the indices `≤ a`: the product of leading principal minors with exponents `m`, times the
power `det ^ e` of the determinant, for an integer `e`. Its weight is the integer vector
`j ↦ ∑_{a ≥ j} mₐ + e`: over every commutative ring it lies in the module induced from the
corresponding character of the lower triangular Borel subgroup, it is a weight vector of this
weight for the upper triangular Borel subgroup, and it is fixed by the upper unitriangular
subgroup. Over a nonzero ring it is nonzero, hence a highest weight vector of the induced
module. -/
noncomputable def leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) : coordinateHopfAlgebra R n :=
  coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) *
    ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
      coordinateHopfAlgebra R n)

/-- The defining formula of `TauCeti.GeneralLinear.leadingMinorFunction`. -/
theorem leadingMinorFunction_def (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) *
        ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) :=
  (rfl)

/-- For `e ≥ 0`, the function `Δ_c · det ^ e` on `GLₙ` is a polynomial in the matrix entries: it
is the restriction of a function on the monoid of `n × n` matrices. -/
theorem leadingMinorFunction_mem_range_polynomialCoordinateBialgHom (m : Fin n → ℕ) {e : ℤ}
    (he : 0 ≤ e) :
    leadingMinorFunction R m e ∈
      LinearMap.range (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap := by
  lift e to ℕ using he
  refine ⟨MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)
    (leadingMinorProd R m * (Matrix.mvPolynomialX (Fin n) (Fin n) R).det ^ e), ?_⟩
  rw [CoalgHom.coe_toLinearMap, BialgHom.toCoalgHom_apply, polynomialCoordinateBialgHom_apply,
    map_mul, map_mul, map_pow, map_pow, leadingMinorFunction_def, zpow_natCast, GroupLike.val_pow,
    determinantGroupLike_val, det_localizedGenericMatrix]

/-- **The function `Δ_c · det ^ e` on `GLₙ` is polynomial exactly when its weight is
nonnegative.** Over a nonzero commutative ring, the product of leading principal minors with
exponents `m`, times the power `det ^ e` of the determinant for an integer `e`, is a polynomial
in the matrix entries if and only if its weight `j ↦ ∑_{a ≥ j} mₐ + e` has nonnegative
entries. -/
theorem leadingMinorFunction_mem_range_polynomialCoordinateBialgHom_iff [Nontrivial R]
    (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ∈
        LinearMap.range (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ↔
      ∀ i, 0 ≤ (leadingMinorWeight m i : ℤ) + e := by
  obtain he | he := le_or_gt 0 e
  · exact iff_of_true (leadingMinorFunction_mem_range_polynomialCoordinateBialgHom R m he)
      fun i ↦ add_nonneg (Int.natCast_nonneg _) he
  obtain ⟨s, rfl⟩ := Int.exists_eq_neg_ofNat he.le
  have hinv : ((determinantGroupLike R n ^ (-(s : ℤ)) : GroupLike R (coordinateHopfAlgebra R n)) :
      coordinateHopfAlgebra R n) * (determinantGroupLike R n : coordinateHopfAlgebra R n) ^ s =
        1 := by
    rw [← GroupLike.val_pow, ← GroupLike.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel,
      GroupLike.val_one]
  -- Clearing the denominator `det ^ s`, the function is polynomial exactly when `det ^ s`
  -- divides the product of leading principal minors in the polynomial ring.
  have hdvd : leadingMinorFunction R m (-(s : ℤ)) ∈
        LinearMap.range (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ↔
      (Matrix.mvPolynomialX (Fin n) (Fin n) R).det ^ s ∣ leadingMinorProd R m := by
    refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨q, hq⟩ ↦
      ⟨MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n) q, ?_⟩⟩
    · obtain ⟨p, rfl⟩ := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective P
      rw [CoalgHom.coe_toLinearMap, BialgHom.toCoalgHom_apply, polynomialCoordinateBialgHom_apply,
        leadingMinorFunction_def] at hP
      refine Dvd.intro_left p (coordinateRingMap_injective R n
        ((coordinateHopfAlgebraAlgEquiv R n).injective ?_))
      rw [map_mul, map_mul, map_pow, map_pow, ← det_localizedGenericMatrix,
        ← determinantGroupLike_val, hP, mul_assoc, hinv, mul_one]
    · rw [CoalgHom.coe_toLinearMap, BialgHom.toCoalgHom_apply, polynomialCoordinateBialgHom_apply,
        leadingMinorFunction_def, hq, map_mul, map_mul, map_pow, map_pow,
        ← det_localizedGenericMatrix, ← determinantGroupLike_val, mul_right_comm, mul_comm (_ ^ s),
        hinv, one_mul]
  rw [hdvd, det_mvPolynomialX_pow_dvd_leadingMinorProd_iff]
  exact forall_congr' fun i ↦ by omega

/-- **The powers of the determinant that are polynomial functions.** Over a nonzero commutative
ring and for `n ≥ 1`, the function `det ^ e` on `GLₙ`, for an integer `e`, is a polynomial in the
matrix entries if and only if `e ≥ 0`: the inverse of the determinant is not a polynomial. -/
theorem determinantGroupLike_zpow_mem_range_polynomialCoordinateBialgHom_iff [Nontrivial R]
    [NeZero n] (e : ℤ) :
    ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
        coordinateHopfAlgebra R n) ∈
        LinearMap.range (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ↔
      0 ≤ e := by
  have h := leadingMinorFunction_mem_range_polynomialCoordinateBialgHom_iff R (0 : Fin n → ℕ) e
  rw [leadingMinorFunction_def, leadingMinorProd_zero, map_one, map_one, one_mul] at h
  rw [h]
  simp

/-- The functions `Δ_c · det ^ e` take the value `1` at the identity matrix. -/
@[simp]
theorem counit_leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) :
    Coalgebra.counit (R := R) (leadingMinorFunction R m e) = 1 := by
  rw [leadingMinorFunction_def, ← Bialgebra.counitAlgHom_apply, map_mul,
    Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
    (GroupLike.isGroupLikeElem_val _).counit_eq_one, mul_one,
    counit_coordinateHopfAlgebraAlgEquiv_coordinateRingMap, eval_leadingMinorProd_one]

/-- Over a nonzero ring, the functions `Δ_c · det ^ e` are nonzero. -/
theorem leadingMinorFunction_ne_zero [Nontrivial R] (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ≠ 0 := fun h ↦
  one_ne_zero ((counit_leadingMinorFunction R m e).symm.trans (by rw [h, map_zero]))

/-- **Leading minors are invariant under transposition.** The function `F = Δ_c · det ^ e` on
`GLₙ`, a product of leading principal minors twisted by a power of the determinant, satisfies
`F(gᵀ) = F(g)`. -/
@[simp]
theorem transposeCoordinateAlgEquiv_leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) :
    transposeCoordinateAlgEquiv R n (leadingMinorFunction R m e) = leadingMinorFunction R m e := by
  -- The product of leading minors is a polynomial in the entries of the generic matrix, which
  -- transposition transposes, and a leading minor of the transpose is the determinant of the
  -- transpose of a leading submatrix.
  rw [leadingMinorFunction_def, map_mul, transposeCoordinateAlgEquiv_determinantGroupLike_zpow,
    ← aeval_genericMatrix, ← AlgEquiv.toAlgHom_apply, MvPolynomial.comp_aeval_apply,
    ← aeval_leadingMinorProd_transpose]
  refine congrArg (fun f ↦ MvPolynomial.aeval f (leadingMinorProd R m) * _) (funext fun ij ↦ ?_)
  exact congrFun (congrFun (map_transposeCoordinateAlgEquiv_genericMatrix R n) ij.1) ij.2

end TauCeti.GeneralLinear
