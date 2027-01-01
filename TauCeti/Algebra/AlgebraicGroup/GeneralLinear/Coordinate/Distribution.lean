/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Basis
import TauCeti.RingTheory.Etale.AugmentedQuotient
import TauCeti.RingTheory.Etale.Coordinates.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Identity jets and finite-order distributions of the general linear group

The coordinates `Xᵢⱼ - δᵢⱼ` identify the order-`k` jets at the identity with
polynomials in the centered matrix entries truncated above total degree `k`.
Inverting the determinant induces an isomorphism on these jets because the
determinant is a unit at the identity. The dual of the centered monomial basis
gives the coefficient distributions of order at most `k`.

We use `AlgHom.quotientKerPowEquiv` for invariance of the jets under an étale
coordinate map and `Bialgebra.distributionsEquivDual` for the finite-order duality.
-/

public section

open MvPolynomial WithConv TauCeti.Bialgebra

namespace TauCeti.GeneralLinear

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Substitute the entries of the generic matrix minus the identity for the variables. -/
noncomputable def centeredCoordinateAlgHom :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] coordinateHopfAlgebra R n :=
  aeval fun ij ↦ genericMatrix R n ij.1 ij.2 -
    algebraMap R _ ((1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2)

/-- The centered coordinate map evaluates a polynomial at the entries of the generic matrix
minus the identity. -/
theorem centeredCoordinateAlgHom_apply (p : MvPolynomial (Fin n × Fin n) R) :
    centeredCoordinateAlgHom R n p = aeval (fun ij ↦ genericMatrix R n ij.1 ij.2 -
      algebraMap R _ ((1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2)) p :=
  (rfl)

/-- A variable maps to its matrix entry minus the corresponding entry of the identity. -/
@[simp]
theorem centeredCoordinateAlgHom_X (ij : Fin n × Fin n) :
    centeredCoordinateAlgHom R n (X ij) = genericMatrix R n ij.1 ij.2 -
      algebraMap R _ ((1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2) :=
  aeval_X _ _

private theorem centeredCoordinateAlgHom_formallyEtale :
    @Algebra.FormallyEtale _ _ _ _ (centeredCoordinateAlgHom R n).toRingHom.toAlgebra := by
  suffices (centeredCoordinateAlgHom R n).toRingHom.FormallyEtale from this
  have hloc : (coordinateRingMap R n).toRingHom.FormallyEtale := by
    rw [show (coordinateRingMap R n).toRingHom =
        algebraMap (MatrixMonoid.CoordinateRing R (Fin n)) (CoordinateRing R n) from
          RingHom.ext (coordinateRingMap_apply R n),
      RingHom.formallyEtale_algebraMap]
    exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)))
  have h := (RingHom.Etale.of_bijective
    (f := (coordinateHopfAlgebraAlgEquiv R n : CoordinateRing R n →+* coordinateHopfAlgebra R n))
    (coordinateHopfAlgebraAlgEquiv R n).bijective).formallyEtale
  have hgen : aeval (R := R) (fun ij : Fin n × Fin n ↦ genericMatrix R n ij.1 ij.2) =
      (coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n) :=
    AlgHom.ext (aeval_genericMatrix R n)
  have hgenEtale : (aeval (R := R)
      (fun ij : Fin n × Fin n ↦ genericMatrix R n ij.1 ij.2)).toRingHom.FormallyEtale := by
    rw [hgen]
    exact hloc.comp h
  simpa only [centeredCoordinateAlgHom, Pi.neg_apply, map_neg, sub_eq_add_neg] using
    hgenEtale.aeval_add_algebraMap (fun ij : Fin n × Fin n ↦
      -((1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2))

private theorem ker_counit_comp_centeredCoordinateAlgHom :
    RingHom.ker ((Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n)).comp
      (centeredCoordinateAlgHom R n) : MvPolynomial (Fin n × Fin n) R →+* R) =
      idealOfVars (Fin n × Fin n) R := by
  have h : (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n)).comp
      (centeredCoordinateAlgHom R n) = aeval (0 : Fin n × Fin n → R) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    by_cases hij : i = j <;> simp [hij]
  rw [h, coe_aeval_eq_eval, eval_zero, ker_constantCoeff]

/-- Sending each variable to the corresponding entry of the generic matrix minus the identity
induces an isomorphism from truncated polynomials to the identity jets of `GLₙ`. -/
noncomputable def identityJetEquiv (k : ℕ) :
    (MvPolynomial (Fin n × Fin n) R ⧸ idealOfVars (Fin n × Fin n) R ^ (k + 1)) ≃ₐ[R]
      (coordinateHopfAlgebra R n ⧸ AugmentationIdeal R (coordinateHopfAlgebra R n) ^ (k + 1)) :=
  (Ideal.quotientEquivAlgOfEq R
    (congrArg (· ^ (k + 1)) (ker_counit_comp_centeredCoordinateAlgHom R n).symm)).trans
      ((centeredCoordinateAlgHom R n).quotientKerPowEquiv
        (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n)) k
        (centeredCoordinateAlgHom_formallyEtale R n))

/-- The jet equivalence substitutes the entries of the generic matrix minus the identity. -/
@[simp]
theorem identityJetEquiv_mk (k : ℕ)
    (p : MvPolynomial (Fin n × Fin n) R) :
    identityJetEquiv R n k (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (centeredCoordinateAlgHom R n p) := by
  rw [identityJetEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    AlgHom.quotientKerPowEquiv_apply, AlgHom.quotientKerPowMap_mk]

/-- The centered monomials of total degree at most `k` form a basis of the identity jets of
`GLₙ` of order `k`. -/
noncomputable def identityJetBasis (k : ℕ) :
    Module.Basis {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k} R
      (coordinateHopfAlgebra R n ⧸ AugmentationIdeal R (coordinateHopfAlgebra R n) ^ (k + 1)) :=
  (jetMonomialBasis k).map (identityJetEquiv R n k).toLinearEquiv

/-- The jet basis vector at `d` is the class of the corresponding centered matrix monomial. -/
@[simp]
theorem identityJetBasis_apply (k : ℕ) (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k}) :
    identityJetBasis R n k d =
      Ideal.Quotient.mk _ (centeredCoordinateAlgHom R n (monomial d.val 1)) := by
  simp only [identityJetBasis, Module.Basis.map_apply, jetMonomialBasis_apply,
    AlgEquiv.toLinearEquiv_apply, identityJetEquiv_mk]

/-- The coordinates of a centered polynomial jet are its low-degree coefficients. -/
@[simp]
theorem identityJetBasis_repr_mk (k : ℕ) (p : MvPolynomial (Fin n × Fin n) R)
    (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k}) :
    (identityJetBasis R n k).repr (Ideal.Quotient.mk _ (centeredCoordinateAlgHom R n p)) d =
      p.coeff d.val := by
  rw [← identityJetEquiv_mk]
  simp only [identityJetBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_apply_apply,
    jetMonomialBasis_repr_mk]

/-- Truncating a centered jet basis monomial keeps it if its degree fits the lower order,
and kills it otherwise. -/
@[simp↓]
theorem factorₐ_identityJetBasis {k l : ℕ} (hkl : k ≤ l)
    (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ l}) :
    Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.succ_le_succ hkl))
        (identityJetBasis R n l d) =
      if hd : d.val.degree ≤ k then identityJetBasis R n k ⟨d.val, hd⟩ else 0 := by
  have h := congrArg (identityJetEquiv R n k) (factorₐ_jetMonomialBasis (R := R) hkl d)
  simpa only [identityJetBasis_apply, jetMonomialBasis_apply, Ideal.Quotient.factorₐ_apply_mk,
    identityJetEquiv_mk, apply_dite, map_zero] using h

/-- Identity jets of the general linear group are free over the base ring. -/
instance (k : ℕ) : Module.Free R
    (coordinateHopfAlgebra R n ⧸ AugmentationIdeal R (coordinateHopfAlgebra R n) ^ (k + 1)) :=
  .of_basis (identityJetBasis R n k)

/-- Identity jets of the general linear group are finite over the base ring. -/
instance (k : ℕ) : Module.Finite R
    (coordinateHopfAlgebra R n ⧸ AugmentationIdeal R (coordinateHopfAlgebra R n) ^ (k + 1)) :=
  .of_basis (identityJetBasis R n k)

/-- The rank of the order-`k` identity jets is the number of monomials of degree at most `k`
in `n²` variables. -/
theorem finrank_identityJets [Nontrivial R] (k : ℕ) :
    Module.finrank R
      (coordinateHopfAlgebra R n ⧸ AugmentationIdeal R (coordinateHopfAlgebra R n) ^ (k + 1)) =
      (k + n ^ 2).choose (n ^ 2) := by
  rw [Module.finrank_eq_nat_card_basis (identityJetBasis R n k), Finsupp.card_degree_le_eq_choose]
  simp [pow_two]

/-- The basis of order-at-most-`k` distributions on `GLₙ`, dual to the centered jet monomials. -/
noncomputable def distributionsBasis (k : ℕ) :
    Module.Basis {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k} R
      (distributions R (coordinateHopfAlgebra R n) k) :=
  (identityJetBasis R n k).dualBasis.map
    (distributionsEquivDual R (coordinateHopfAlgebra R n) k).symm

/-- Under jet duality, a coefficient distribution is the corresponding dual basis vector. -/
@[simp]
theorem distributionsEquivDual_distributionsBasis (k : ℕ)
    (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k}) :
    distributionsEquivDual R (coordinateHopfAlgebra R n) k (distributionsBasis R n k d) =
      (identityJetBasis R n k).dualBasis d := by
  simp [distributionsBasis, Module.Basis.map_apply]

/-- A distribution's coordinate at `d` is its value on the corresponding centered monomial. -/
@[simp]
theorem distributionsBasis_repr_apply (k : ℕ)
    (μ : distributions R (coordinateHopfAlgebra R n) k)
    (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k}) :
    (distributionsBasis R n k).repr μ d =
      μ.val.ofConv (centeredCoordinateAlgHom R n (monomial d.val 1)) := by
  simp only [distributionsBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Module.Basis.dualBasis_repr, identityJetBasis_apply,
    distributionsEquivDual_apply_mk]

/-- A coefficient distribution extracts its indexed coefficient from any polynomial in the
centered entries. -/
@[simp]
theorem distributionsBasis_apply_centeredCoordinateAlgHom (k : ℕ)
    (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k})
    (p : MvPolynomial (Fin n × Fin n) R) :
    (distributionsBasis R n k d).val.ofConv (centeredCoordinateAlgHom R n p) =
      p.coeff d.val := by
  rw [← distributionsEquivDual_apply_mk, distributionsEquivDual_distributionsBasis,
    Module.Basis.dualBasis_apply, identityJetBasis_repr_mk]

/-- Order inclusion sends a coefficient distribution to the basis vector with the same
exponent at the higher order. -/
@[simp]
theorem inclusion_distributionsBasis {k l : ℕ} (hkl : k ≤ l)
    (d : {d : (Fin n × Fin n) →₀ ℕ // d.degree ≤ k}) :
    Submodule.inclusion (distributions_mono R (coordinateHopfAlgebra R n) hkl)
        (distributionsBasis R n k d) =
      distributionsBasis R n l ⟨d.val, d.property.trans hkl⟩ := by
  apply (distributionsBasis R n l).repr.injective
  ext e
  simp only [distributionsBasis_repr_apply, Submodule.inclusion_apply,
    distributionsBasis_apply_centeredCoordinateAlgHom]

end TauCeti.GeneralLinear
