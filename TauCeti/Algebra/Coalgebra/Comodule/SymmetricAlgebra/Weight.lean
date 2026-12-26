/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Weights of polynomial functions on a representation

Let `V` be a comodule over a commutative Hopf algebra `H`, with a finite basis `b`. The polynomial
functions on `V` form the comodule `TauCeti.Comodule.polynomial H b` on `MvPolynomial ι R`, on
which the group acts by `(g • f)(v) = f(g⁻¹ v)`. This file computes its restriction to a
diagonalizable subgroup that acts diagonally in the basis `b`.

The construction commutes with restriction along a morphism of Hopf algebras `φ : H → K`
(`TauCeti.Comodule.corestrict_polynomial`), because `φ` commutes with the antipodes. When
`K = R[G]` is the group algebra of a commutative group and `b i` has weight `wt i`, the coordinate
function `X i` has weight `(wt i)⁻¹`, so the polynomial functions carry the diagonal action of
`TauCeti.ComoduleAlgebra.mvPolynomialWeight` with the inverse weights
(`TauCeti.Comodule.polynomial_ofWeights`): the monomial `X ^ s` is a weight vector of weight
`∏ i, (wt i)⁻¹ ^ s i`. Together these give the weights of the polynomial functions on a
representation of any affine group restricted to a diagonalizable subgroup, for instance of the
symmetric powers of the dual of the standard representation of a classical group restricted to
its diagonal torus (`TauCeti.Comodule.corestrict_polynomial_eq_ofWeights`).

## Main results

* `TauCeti.Comodule.map_comp_polynomialCoact` and `TauCeti.Comodule.corestrict_polynomial`:
  forming polynomial functions commutes with restriction along a morphism of Hopf algebras.
* `TauCeti.Comodule.polynomialCoact_ofWeights` and `TauCeti.Comodule.polynomial_ofWeights`: the
  polynomial functions on a diagonal representation with weights `wt` are the diagonal action on
  the polynomial ring with weights `wt⁻¹`.
* `TauCeti.Comodule.corestrict_polynomial_eq_ofWeights`: if the restriction of `V` along
  `φ : H → R[G]` is diagonal in the basis `b` with weights `wt`, the restriction of the polynomial
  functions is diagonal in the monomial basis, with the monomial weights of `wt⁻¹`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §§2.7 and 2.11.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H K V ι : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommSemiring K] [HopfAlgebra R K] [AddCommMonoid V] [Module R V] [Fintype ι]

/-! ### Restriction along a morphism of Hopf algebras -/

section Corestrict

variable [Comodule R H V]

/-- **The coaction on polynomial functions commutes with restriction.** For a morphism of
commutative Hopf algebras `φ : H → K`, applying `φ` to the coaction of `H` on the polynomial
functions on `V` gives the coaction of `K` on the polynomial functions on the restricted
comodule. -/
theorem map_comp_polynomialCoact (φ : H →ₐc[R] K) (b : Basis ι R V) :
    letI : Comodule R K V := Corestrict φ.toCoalgHom
    (Algebra.TensorProduct.map (AlgHom.id R (MvPolynomial ι R)) (φ : H →ₐ[R] K)).comp
        (polynomialCoact H b) = polynomialCoact K b := by
  let _ : Comodule R K V := Corestrict φ.toCoalgHom
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, polynomialCoact_X, polynomialCoact_X, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, CoalgHom.matrixCoefficient_corestrict]
  exact congrArg (MvPolynomial.X j ⊗ₜ[R] ·) (BialgHomClass.map_antipode φ _)

variable [DecidableEq ι]

/-- **Polynomial functions commute with restriction.** Restricting the comodule of polynomial
functions on `V` along a morphism of commutative Hopf algebras `φ : H → K` gives the comodule of
polynomial functions on the restriction of `V`. -/
theorem corestrict_polynomial (φ : H →ₐc[R] K) (b : Basis ι R V) :
    letI : Comodule R K V := Corestrict φ.toCoalgHom
    letI := polynomial H b
    Corestrict (M := MvPolynomial ι R) φ.toCoalgHom = polynomial K b := by
  let _ : Comodule R K V := Corestrict φ.toCoalgHom
  let _ := polynomial H b
  refine Comodule.ext (LinearMap.ext fun f ↦ ?_)
  rw [corestrict_coact_apply, polynomial_coact_apply, polynomial_coact_apply,
    ← map_comp_polynomialCoact φ b, AlgHom.comp_apply]
  -- `φ` has the same underlying linear map as a coalgebra and as an algebra morphism.
  have hφ : φ.toCoalgHom.toLinearMap = (φ : H →ₐ[R] K).toLinearMap := by
    rw [CoalgHom.toLinearMap_eq_ofClass, BialgHom.toCoalgHom_toLinearMap,
      AlgHom.toLinearMap_eq_coe, BialgHom.toAlgHom_toLinearMap]
  -- On underlying linear maps, `Algebra.TensorProduct.map` is the tensor product of linear maps.
  rw [hφ, ← AlgHom.toLinearMap_apply (Algebra.TensorProduct.map _ _),
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    AlgHom.toLinearMap_id]

end Corestrict

/-! ### Diagonal representations -/

section Weights

variable {G : Type*} [CommGroup G]

open ComoduleAlgebra

/-- On a diagonal representation with weights `wt` in the basis `b`, the coaction on polynomial
functions sends the coordinate function `X i` to `X i ⊗ [(wt i)⁻¹]`: it is the diagonal coaction
on the polynomial ring with the inverse weights. -/
theorem polynomialCoact_ofWeights (b : Basis ι R V) (wt : ι → G) :
    letI : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
    polynomialCoact (MonoidAlgebra R G) b = mvPolynomialWeightCoact fun i ↦ (wt i)⁻¹ := by
  classical
  let _ : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [polynomialCoact_X, mvPolynomialWeightCoact_X, Finset.sum_eq_single i]
  · rw [← coefficientMatrix_apply, coefficientMatrix_ofWeights, Matrix.diagonal_apply_eq,
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
  · intro j _ hji
    rw [← coefficientMatrix_apply, coefficientMatrix_ofWeights,
      Matrix.diagonal_apply_ne _ hji.symm, map_zero, TensorProduct.tmul_zero]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

variable [DecidableEq ι]

/-- **Polynomial functions on a diagonal representation.** If `V` is diagonal in the basis `b`
with weights `wt`, the comodule of polynomial functions on `V` is diagonal in the monomial basis,
and the monomial `X ^ s` has weight `∏ i, (wt i)⁻¹ ^ s i`. -/
theorem polynomial_ofWeights (b : Basis ι R V) (wt : ι → G) :
    letI : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
    polynomial (MonoidAlgebra R G) b =
      ofWeights (MvPolynomial.basisMonomials ι R) (monomialWeight fun i ↦ (wt i)⁻¹) := by
  let _ : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
  refine Comodule.ext ?_
  rw [polynomial_coact, polynomialCoact_ofWeights, ofWeights_basisMonomials_coact]

/-- **Weights of polynomial functions on a restricted representation.** Let `φ : H → R[G]` be a
morphism of commutative Hopf algebras such that the restriction of `V` along `φ` is diagonal in
the basis `b`, with weights `wt`. Then the restriction along `φ` of the polynomial functions on
`V` is diagonal in the monomial basis, and the monomial `X ^ s` has weight
`∏ i, (wt i)⁻¹ ^ s i`. -/
theorem corestrict_polynomial_eq_ofWeights [Comodule R H V] (φ : H →ₐc[R] MonoidAlgebra R G)
    (b : Basis ι R V) (wt : ι → G) (h : Corestrict φ.toCoalgHom = ofWeights b wt) :
    letI := polynomial H b
    Corestrict (M := MvPolynomial ι R) φ.toCoalgHom =
      ofWeights (MvPolynomial.basisMonomials ι R) (monomialWeight fun i ↦ (wt i)⁻¹) := by
  rw [corestrict_polynomial, h, polynomial_ofWeights]

end Weights

end TauCeti.Comodule
