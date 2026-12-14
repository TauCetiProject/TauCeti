/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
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
(`TauCeti.aeval_leadingMinorProd_mul_mul`) and from the evaluation of the comultiplication of a
polynomial function at a product of two generic matrices
(`TauCeti.GeneralLinear.map_comul_coordinateRingMap`).

## Main declarations

* `TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular` and
  `TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular`:
  `Δ_c(x y) = χ_c(x) Δ_c(y)` for a lower triangular `x`, and `Δ_c(x y) = Δ_c(x) χ_c(y)` for an
  upper triangular `y`.
* `TauCeti.GeneralLinear.leadingMinorFunction`: the function `F = Δ_c · det ^ e`.
* `TauCeti.GeneralLinear.counit_leadingMinorFunction` and
  `TauCeti.GeneralLinear.leadingMinorFunction_ne_zero`: `F` takes the value `1` at the identity
  matrix, so it is nonzero over a nonzero ring.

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
  have h := aeval_leadingMinorProd_mul_mul (R := R)
    (hf.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)))
    (Matrix.blockTriangular_one : (1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)).IsUpperTriangular)
    (((genericMatrix R n).map g).map (Algebra.TensorProduct.includeRight (R := R))) m
  have hdiag : ∏ j, (((genericMatrix R n).map f).map
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)) j j *
        (1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)) j j) ^ leadingMinorWeight m j =
      Algebra.TensorProduct.includeLeft (R := R) (S := R)
        (∏ j, f (genericMatrix R n j j) ^ leadingMinorWeight m j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hZ : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ ((genericMatrix R n).map g).map
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)) ij.1 ij.2)
        (leadingMinorProd R m) = Algebra.TensorProduct.includeRight (R := R) (g
          (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) := by
    rw [Matrix.map_map, ← AlgHom.coe_comp, aeval_map_genericMatrix, AlgHom.comp_apply]
  rw [Matrix.mul_one] at h
  rw [map_comul_coordinateRingMap, h, hdiag, hZ, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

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
  have h := aeval_leadingMinorProd_mul_mul (R := R)
    (Matrix.blockTriangular_one : (1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)).IsLowerTriangular)
    (hg.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)))
    (((genericMatrix R n).map f).map (Algebra.TensorProduct.includeLeft (R := R) (S := R))) m
  have hdiag : ∏ j, ((1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)) j j *
      ((genericMatrix R n).map g).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)) j j) ^
          leadingMinorWeight m j =
      Algebra.TensorProduct.includeRight (R := R)
        (∏ j, g (genericMatrix R n j j) ^ leadingMinorWeight m j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hZ : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ ((genericMatrix R n).map f).map
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)) ij.1 ij.2)
        (leadingMinorProd R m) = Algebra.TensorProduct.includeLeft (R := R) (S := R) (f
          (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) := by
    rw [Matrix.map_map, ← AlgHom.coe_comp, aeval_map_genericMatrix, AlgHom.comp_apply]
  rw [Matrix.one_mul] at h
  rw [map_comul_coordinateRingMap, h, hdiag, hZ, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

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

end TauCeti.GeneralLinear
