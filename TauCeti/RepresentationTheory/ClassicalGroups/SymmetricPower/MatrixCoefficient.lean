/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Matrix
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Data.Finsupp.Multiset

/-!
# Matrix coefficients of the symmetric powers of the standard representation

Let `R` be a commutative semiring. The basis `b = (Pi.basisFun R (Fin n)).symmetricPower d` of
`Symᵈ(Rⁿ)` consists of pure symmetric tensors of standard basis vectors, indexed by unordered
`d`-tuples `s` of indices.
Multiplying out (`TauCeti.symPowerRepEquivPolynomialRep`) sends the basis vector at `s` to the
monomial `Xˢ` with exponent vector `Multiset.toFinsupp s`, so the coordinates of a symmetric tensor
are coefficients of a form. The matrix of `g ∈ GL_n(R)` acting on `Symᵈ(Rⁿ)` is the symmetric power
`Matrix.symmetricPower g d`, so by
`Matrix.symmetricPower_apply_eq_coeff_polynomialAction` the matrix coefficients are the coefficients
of the substituted monomials `Xᵗ(g)`. These are polynomials with natural number coefficients in the
entries of `g`.

Over a topological semiring the matrix depends continuously on `g`
(`Continuous.matrix_symmetricPower`). For commutative rings, a homomorphism `f : R → S` maps the
matrix of `g` on `Symᵈ(Rⁿ)` to the matrix of `f(g)` on `Symᵈ(Sⁿ)` (`Matrix.symmetricPower_map`);
for `ℤ_p → K` this says that `GL_n(ℤ_p)` preserves the lattice `Symᵈ(ℤ_pⁿ)` of `Symᵈ(Kⁿ)`.

## Main results

* `TauCeti.toMatrix_symPowerRep`: the matrix of `g` on the symmetric power is
  `Matrix.symmetricPower g d`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun`: the basis vector at `s`
  multiplies out to the monomial with exponent vector `Multiset.toFinsupp s`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun_symFinTwoEquiv_symm`: in two
  variables, the basis vector with `i` entries `0` multiplies out to the binary monomial
  `x ^ i * y ^ (d - i)`.
* `TauCeti.coeff_symPowerRepEquivPolynomialRep`: the coordinate of a symmetric tensor at `s` is
  the coefficient of that monomial.
-/

public section

open Matrix MvPolynomial
open scoped TensorProduct

namespace TauCeti

variable {R : Type*} [CommSemiring R] {n d : ℕ}

/-- **The matrix of `g ∈ GL_n(R)` acting on `Symᵈ(Rⁿ)`**, in the basis of pure symmetric tensors of
standard basis vectors, is the symmetric power `Matrix.symmetricPower g d`. -/
theorem toMatrix_symPowerRep (g : GL (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g) =
      (g : Matrix (Fin n) (Fin n) R).symmetricPower d := by
  rw [Representation.symmetricPower_apply, stdRep_apply, symmetricPower_def]

/-- The basis vector of `Symᵈ(Rⁿ)` indexed by an unordered `d`-tuple `s` of indices multiplies out
to the monomial with exponent vector `Multiset.toFinsupp s`, the product of the variables listed
by `s`. -/
theorem coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun (s : Sym (Fin n) d) :
    (symPowerRepEquivPolynomialRep R n d ((Pi.basisFun R (Fin n)).symmetricPower d s) :
        MvPolynomial (Fin n) R) =
      monomial (Multiset.toFinsupp (s : Multiset (Fin n))) 1 := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
  simp only [Pi.basisFun_apply, coe_symPowerRepEquivPolynomialRep_tprod_single, Sym.coe_ofFn,
    ← Fin.univ_val_map, ← prod_map_X_eq_monomial, Multiset.map_map, Finset.prod_eq_multiset_prod,
    Function.comp_def]

/-- In two variables, the product of standard basis vectors with `i` entries `0` and `d - i` entries
`1` is the binary monomial `x ^ i * y ^ (d - i)`. -/
theorem coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun_symFinTwoEquiv_symm
    (i : Fin (d + 1)) :
    (symPowerRepEquivPolynomialRep R 2 d
        ((Pi.basisFun R (Fin 2)).symmetricPower d ((symFinTwoEquiv d).symm i)) :
        MvPolynomial (Fin 2) R) =
      polynomialMonomial R d (d - i) := by
  rw [coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun,
    polynomialMonomial_eq_monomial (Nat.sub_le d i), Nat.sub_sub_self i.is_le,
    coe_symFinTwoEquiv_symm_apply, map_add, Multiset.toFinsupp_replicate,
    Multiset.toFinsupp_replicate]

/-- **The coordinates of a symmetric tensor are coefficients of a form.** The coordinate at `s`
of `x ∈ Symᵈ(Rⁿ)` in the basis `(Pi.basisFun R (Fin n)).symmetricPower d` is the coefficient,
in the form that `x` multiplies out to, of the monomial with exponent vector
`Multiset.toFinsupp s`. -/
theorem coeff_symPowerRepEquivPolynomialRep (x : Sym[R]^d(Fin n → R)) (s : Sym (Fin n) d) :
    (symPowerRepEquivPolynomialRep R n d x : MvPolynomial (Fin n) R).coeff
        (Multiset.toFinsupp (s : Multiset (Fin n))) =
      ((Pi.basisFun R (Fin n)).symmetricPower d).repr x s := by
  classical
  let b := (Pi.basisFun R (Fin n)).symmetricPower d
  let L : Sym[R]^d(Fin n → R) →ₗ[R] R := (lcoeff R (Multiset.toFinsupp (s : Multiset (Fin n)))).comp
    ((Submodule.subtype _).comp (symPowerRepEquivPolynomialRep R n d).toLinearMap)
  have hL : L = b.coord s := b.ext fun t ↦ by
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Representation.Equiv.coe_toLinearMap,
      Submodule.coe_subtype, coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun,
      lcoeff_apply, coeff_monomial, Module.Basis.coord_apply, b, Module.Basis.repr_self,
      Finsupp.single_apply, Multiset.toFinsupp.injective.eq_iff, Sym.coe_inj]
  exact LinearMap.congr_fun hL x

end TauCeti
