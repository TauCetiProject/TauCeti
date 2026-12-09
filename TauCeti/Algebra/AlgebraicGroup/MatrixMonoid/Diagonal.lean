/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Homogeneous

/-!
# The diagonal matrices in the matrix monoid

The diagonal matrices indexed by a finite type `ι` form the commutative monoid `𝔸^ι` under
entrywise multiplication. Its coordinate bialgebra is `R[t_i] = R[ℕ^ι]`, the monoid algebra of
`ι →₀ ℕ` in which every monomial `tᵅ` is group-like. The inclusion `𝔸^ι → M_ι` has coordinate map

`π : Xᵢⱼ ↦ if i = j then tᵢ else 0`,

`TauCeti.MatrixMonoid.diagonalBialgHom`, a morphism of bialgebras in the opposite direction,
pulling coordinate functions on the matrices back to the diagonal matrices. It sends the matrix
monomial `x^s = ∏ Xᵢⱼ^{s(i,j)}` to zero unless `s` is supported on the diagonal, in which case it
sends it to `t^{s₁}`, where `s₁` is the row content of `s` (its pushforward along `Prod.fst`).

Restricted to the homogeneous coordinates of degree `d`, this is the coalgebra morphism
`TauCeti.MatrixMonoid.homogeneousDiagonalCoalgHom`. Corestricting the coaction of a polynomial
representation of degree `d` along it restricts the representation to the diagonal matrices. The
resulting weight spaces are the subject of
`TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WeightIdempotent`.

Everything holds over an arbitrary commutative ring, including an empty index type.

## Main declarations

* `TauCeti.MatrixMonoid.diagonalBialgHom`: the coordinate map of the diagonal matrices.
* `TauCeti.MatrixMonoid.diagonalBialgHom_monomial`: its value on a matrix monomial.
* `TauCeti.MatrixMonoid.homogeneousDiagonalCoalgHom`: its restriction to the homogeneous
  coordinates of degree `d`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Lecture Notes in Math. 830, Chapter 3.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.MatrixMonoid

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The value of the diagonal coordinate map on the matrix-entry coordinate `Xᵢⱼ`. -/
private noncomputable def diagonalEntry (ij : ι × ι) : MonoidAlgebra R (Multiplicative (ι →₀ ℕ)) :=
  if ij.1 = ij.2 then MonoidAlgebra.single (.ofAdd (Finsupp.single ij.1 1)) 1 else 0

/-- The coordinate map of the diagonal matrices, as an algebra map. -/
private noncomputable def diagonalAlgHom :
    coordinateBialgebra R ι →ₐ[R] MonoidAlgebra R (Multiplicative (ι →₀ ℕ)) :=
  (aeval (diagonalEntry R ι)).comp (coordinateBialgebraAlgEquiv R ι).symm.toAlgHom

private theorem diagonalAlgHom_apply (x : CoordinateRing R ι) :
    diagonalAlgHom R ι (coordinateBialgebraAlgEquiv R ι x) = aeval (diagonalEntry R ι) x := by
  simp [diagonalAlgHom]

/-- The coordinate map of the diagonal matrices: pullback of coordinate functions along the
inclusion of the monoid `𝔸^ι` of diagonal matrices, under entrywise multiplication, into the
monoid of matrices. The diagonal coordinate `Xᵢᵢ` goes to the variable `tᵢ` of `R[ℕ^ι]` and the
other coordinates go to `0`. -/
noncomputable def diagonalBialgHom :
    coordinateBialgebra R ι →ₐc[R] MonoidAlgebra R (Multiplicative (ι →₀ ℕ)) :=
  BialgHom.ofAlgHom (diagonalAlgHom R ι)
    (coordinateBialgebra_algHom_ext R ι fun i j ↦ by
      by_cases h : i = j <;> simp [diagonalAlgHom_apply, diagonalEntry, h])
    (coordinateBialgebra_algHom_ext R ι fun i j ↦ by
      by_cases h : i = j <;>
        simp [diagonalAlgHom_apply, diagonalEntry, h, TensorProduct.ite_tmul,
          TensorProduct.tmul_ite])

private theorem diagonalBialgHom_apply (x : CoordinateRing R ι) :
    diagonalBialgHom R ι (coordinateBialgebraAlgEquiv R ι x) = aeval (diagonalEntry R ι) x :=
  diagonalAlgHom_apply R ι x

/-- The diagonal matrices have diagonal coordinates `tᵢ` and off-diagonal coordinates `0`. -/
@[simp]
theorem diagonalBialgHom_X (i j : ι) :
    diagonalBialgHom R ι (coordinateBialgebraAlgEquiv R ι (X (i, j))) =
      if i = j then MonoidAlgebra.single (.ofAdd (Finsupp.single i 1)) 1 else 0 := by
  simp [diagonalBialgHom_apply, diagonalEntry]

/-- The diagonal coordinate map sends the matrix monomial `x^s` to `t^{s₁}`, where `s₁` is the
row content of `s`, if `s` is supported on the diagonal, and to `0` otherwise. -/
@[simp]
theorem diagonalBialgHom_monomial (s : ι × ι →₀ ℕ) :
    diagonalBialgHom R ι (coordinateBialgebraAlgEquiv R ι (monomial s 1)) =
      if ∀ ij ∈ s.support, ij.1 = ij.2 then
        MonoidAlgebra.single (.ofAdd (s.mapDomain Prod.fst)) 1 else 0 := by
  rw [diagonalBialgHom_apply, aeval_monomial, map_one, one_mul, Finsupp.prod]
  split_ifs with h
  · have hij (ij : ι × ι) (hij : ij ∈ s.support) : diagonalEntry R ι ij ^ s ij =
        MonoidAlgebra.single (.ofAdd (Finsupp.single ij.1 (s ij))) 1 := by
      simp [diagonalEntry, h ij hij, MonoidAlgebra.single_pow, ← ofAdd_nsmul]
    rw [Finset.prod_congr rfl hij, MonoidAlgebra.prod_single, Finset.prod_const_one,
      Finsupp.mapDomain, Finsupp.sum, ofAdd_sum]
  · push Not at h
    obtain ⟨ij, hij, hne⟩ := h
    exact Finset.prod_eq_zero hij (by
      simp [diagonalEntry, hne, zero_pow (Finsupp.mem_support_iff.mp hij)])

/-- The coordinate map of the diagonal matrices on the homogeneous coordinates of degree `d`.
Corestricting the coaction of a polynomial representation of degree `d` along this coalgebra map
restricts the representation to the diagonal matrices. -/
noncomputable def homogeneousDiagonalCoalgHom (d : ℕ) :
    (homogeneousSubcoalgebra R ι d).toSubmodule →ₗc[R]
      MonoidAlgebra R (Multiplicative (ι →₀ ℕ)) :=
  letI : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  (diagonalBialgHom R ι).toCoalgHom.comp (homogeneousSubcoalgebra R ι d).subtypeCoalgHom

/-- The restricted diagonal coordinate map is the diagonal coordinate map of the inclusion. -/
@[simp]
theorem homogeneousDiagonalCoalgHom_apply (d : ℕ)
    (x : (homogeneousSubcoalgebra R ι d).toSubmodule) :
    homogeneousDiagonalCoalgHom R ι d x = diagonalBialgHom R ι x := by
  simp [homogeneousDiagonalCoalgHom]

end TauCeti.MatrixMonoid
