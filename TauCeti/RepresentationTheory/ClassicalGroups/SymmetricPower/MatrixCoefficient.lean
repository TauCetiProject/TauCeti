/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.Topology.Algebra.MvPolynomial.LinearSubst

/-!
# Matrix coefficients of the symmetric powers of the standard representation

Let `R` be a commutative semiring. The basis `b = (Pi.basisFun R (Fin n)).symmetricPower d` of
`Symᵈ(Rⁿ)` consists of pure symmetric tensors of standard basis vectors, indexed by unordered
`d`-tuples `s` of indices.
Multiplying out (`TauCeti.symPowerRepEquivPolynomialRep`) sends the basis vector at `s` to the
monomial `Xˢ` with exponent vector `Multiset.toFinsupp s`, so the coordinates of a symmetric tensor
are coefficients of a form, and the matrix coefficients of `g ∈ GL_n(R)` acting on `Symᵈ(Rⁿ)` are
the coefficients of the substituted monomials `Xᵗ(g)`. These are polynomials with natural number
coefficients in the entries of `g`.

Over a topological semiring the matrix depends continuously on `g`. For commutative rings, a
homomorphism `f : R → S` maps the matrix of `g` on `Symᵈ(Rⁿ)` to the matrix of `f(g)` on
`Symᵈ(Sⁿ)`; for `ℤ_p → K` this says that `GL_n(ℤ_p)` preserves the lattice `Symᵈ(ℤ_pⁿ)` of
`Symᵈ(Kⁿ)`.

## Main results

* `TauCeti.coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun`: the basis vector at `s`
  multiplies out to the monomial with exponent vector `Multiset.toFinsupp s`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun_symFinTwoEquiv_symm`: in two
  variables, the basis vector with `i` entries `0` multiplies out to the binary monomial
  `x ^ i * y ^ (d - i)`.
* `TauCeti.coeff_symPowerRepEquivPolynomialRep`: the coordinate of a symmetric tensor at `s` is
  the coefficient of that monomial.
* `TauCeti.toMatrix_symPowerRep_apply`: the matrix coefficients of `g` are the coefficients of the
  substituted monomials.
* `TauCeti.toMatrix_symPowerRep_map`: the matrix of `g` on the symmetric power commutes with
  changing the coefficient ring.
* `TauCeti.continuous_toMatrix_symPowerRep`: over a topological semiring the matrix of `g` is
  continuous in `g`.
-/

public section

open Matrix MvPolynomial
open scoped TensorProduct

namespace TauCeti

variable {R : Type*} [CommSemiring R] {n d : ℕ}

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

/-- **The matrix coefficients of a symmetric power are coefficients of substituted monomials.**
In the basis `(Pi.basisFun R (Fin n)).symmetricPower d`, the entry at `(s, t)` of the matrix of
`g` acting on `Symᵈ(Rⁿ)` is the coefficient of `Xˢ` in `Xᵗ(g)`, the monomial `Xᵗ` with the
standard vectors substituted by their images under `g`, where `Xˢ` and `Xᵗ` are the monomials with
exponent vectors `Multiset.toFinsupp s` and `Multiset.toFinsupp t`. -/
theorem toMatrix_symPowerRep_apply (g : GL (Fin n) R) (s t : Sym (Fin n) d) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g) s t =
      (polynomialAction (g : Matrix (Fin n) (Fin n) R)
        (monomial (Multiset.toFinsupp (t : Multiset (Fin n))) 1)).coeff
        (Multiset.toFinsupp (s : Multiset (Fin n))) := by
  rw [LinearMap.toMatrix_apply, ← coeff_symPowerRepEquivPolynomialRep,
    coe_symPowerRepEquivPolynomialRep_symPowerRep,
    coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun]

/-- **Symmetric powers commute with changing the coefficient ring.** For a ring homomorphism
`f : R →+* S` and `g ∈ GL_n(R)`, the matrix of `f(g)` acting on `Symᵈ(Sⁿ)` is the image under `f`
of the matrix of `g` acting on `Symᵈ(Rⁿ)`, in the bases of pure symmetric tensors of standard
basis vectors. The ring hypotheses are those of `Matrix.GeneralLinearGroup.map`. -/
theorem toMatrix_symPowerRep_map {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    (f : R →+* S) (g : GL (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun S (Fin n)).symmetricPower d)
        ((Pi.basisFun S (Fin n)).symmetricPower d)
        (symPowerRep S n d (GeneralLinearGroup.map f g)) =
      (LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g)).map f := by
  rw [Representation.symmetricPower_apply, Representation.symmetricPower_apply]
  symm
  apply f.map_linearMap_toMatrix_symmetricPower_map
  simp only [stdRep_apply, LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
    GeneralLinearGroup.val_map_apply]

/-- **The matrix of a symmetric power is continuous.** Over a topological semiring, the matrix of
`g ∈ GL_n(R)` acting on `Symᵈ(Rⁿ)`, in the basis of pure symmetric tensors of standard basis
vectors, depends continuously on `g`: its entries are polynomials in the entries of `g`. -/
theorem continuous_toMatrix_symPowerRep [TopologicalSpace R] [IsTopologicalSemiring R] :
    Continuous fun g : GL (Fin n) R ↦
      LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g) := by
  refine continuous_pi fun s ↦ continuous_pi fun t ↦ ?_
  simp_rw [toMatrix_symPowerRep_apply, polynomialAction_eq_linearSubst_transpose]
  exact (continuous_coeff_linearSubst _ _).comp Units.continuous_val.matrix_transpose

end TauCeti
