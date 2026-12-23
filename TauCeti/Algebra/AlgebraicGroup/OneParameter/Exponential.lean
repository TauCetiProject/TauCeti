/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Exponential homomorphisms from the additive group

Let `G` be an affine monoid over a commutative ring `R` with coordinate bialgebra `H`. A
homomorphism `𝔾ₐ → G` is a bialgebra homomorphism `φ : H →ₐc[R] SymmetricAlgebra R R` in the
opposite direction. Its value at a parameter `t` is the image under `BialgHom.mapDomain φ` of the
point `t` of `𝔾ₐ`, that is, of `AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd t)`.

The polynomial exponential curve `TauCeti.Bialgebra.expPointAt` of a tangent vector `d` with
locally nilpotent invariant vector field is such a homomorphism. This file constructs it and proves
that a homomorphism from `𝔾ₐ` is determined by its value at `1` when `R` has no additive torsion.
So a homomorphism from `𝔾ₐ` through a locally unipotent point `u` is the exponential homomorphism
of `log u`, and its derivative at `0` is `log u`.

## Main declarations

* `TauCeti.Bialgebra.expPointBialgHom`: the homomorphism `t ↦ exp (t d)` from `𝔾ₐ`.
* `TauCeti.Bialgebra.derivationComp_expPointBialgHom`: its derivative at `0` is `d`.
* `BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_one_eq`: a homomorphism from `𝔾ₐ` is determined
  by its value at `1`.
* `BialgHom.derivationComp_eq_logPoint`: the derivative at `0` of a homomorphism from `𝔾ₐ` is the
  logarithm of its value at `1`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open Polynomial WithConv TensorProduct SymmetricAlgebra TauCeti TauCeti.AdditiveGroup

namespace BialgHom

/-- A homomorphism from the additive group takes at a natural number `n` the `n`-th power of its
value at `1`. -/
theorem mapDomain_gaPointsMulEquiv_symm_natCast {R H A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring A] [Algebra R A] (φ : H →ₐc[R] SymmetricAlgebra R R) (n : ℕ) :
    mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (n : A))) =
      mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : A))) ^ n := by
  rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]

/-- **A homomorphism from the additive group is determined by its value at `1`** over a ring
without additive torsion. -/
theorem eq_of_mapDomain_gaPointsMulEquiv_symm_one_eq {R H : Type*} [CommRing R] [HasUniqueDiv R]
    [CommRing H] [Bialgebra R H] {φ ψ : H →ₐc[R] SymmetricAlgebra R R}
    (h : mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : R))) =
      mapDomain ψ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : R)))) : φ = ψ := by
  -- The polynomial curve of a homomorphism has the values of the homomorphism.
  have key (χ : H →ₐc[R] SymmetricAlgebra R R) (t : R) :
      toConv ((aeval t).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) =
        mapDomain χ ((gaPointsMulEquiv (R := R)).symm (.ofAdd t)) := by
    rw [mapDomain_apply, ← AlgHom.comp_assoc]
    congr 2
    ext
    simp
  -- The curve of a homomorphism is additive in the parameter.
  have hadd (χ : H →ₐc[R] SymmetricAlgebra R R) (s t : R) :
      toConv ((aeval (s + t)).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) =
        toConv ((aeval s).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) *
          toConv ((aeval t).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) := by
    simp only [key, ofAdd_add, map_mul]
  have := AlgHom.eq_of_aeval_one_comp_eq _ _ (hadd φ) (hadd ψ)
    (toConv_injective (by rw [key, key, h]))
  ext x
  exact (equivPolynomial (R := R)).injective (AlgHom.congr_fun this x)

end BialgHom

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H] [Algebra ℚ H]
  (d : Derivation R H (CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)

/-- At a primitive element `t` of a bialgebra, the comultiplication of the exponential curve is the
convolution product of its images in the two tensor factors. -/
theorem mapValue_comulAlgHom_expPointAt {A : Type*} [CommRing A] [_root_.Bialgebra R A] {t : A}
    (ht : Coalgebra.comul (R := R) t = t ⊗ₜ[R] 1 + 1 ⊗ₜ[R] t) :
    AlgHom.mapValue (_root_.Bialgebra.comulAlgHom R A) (expPointAt d hd t) =
      AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A) (expPointAt d hd t) *
        AlgHom.mapValue (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)
          (expPointAt d hd t) := by
  simp only [mapValue_expPointAt, ← expPointAt_add, _root_.Bialgebra.comulAlgHom_apply, ht,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

/-- **The exponential homomorphism `t ↦ exp (t d)` from the additive group** of a tangent vector
`d` with locally nilpotent invariant vector field, as a homomorphism of coordinate bialgebras. -/
noncomputable def expPointBialgHom : H →ₐc[R] SymmetricAlgebra R R :=
  BialgHom.ofAlgHom (expPointAt d hd (ι R R 1)).ofConv
    (toConv_injective (by
      rw [← AlgHom.mapValue_apply, mapValue_expPointAt, toConv_counitAlgHom,
        _root_.Bialgebra.counitAlgHom_apply, SymmetricAlgebra.counit_ι, expPointAt_zero]))
    (toConv_injective (by
      -- The generator of the additive group is primitive.
      refine .trans ?_ ((mapValue_comulAlgHom_expPointAt d hd
        (SymmetricAlgebra.comul_ι (R := R) (M := R) 1)).symm.trans (AlgHom.mapValue_apply _ _))
      rw [AlgHom.convMul_def, ← AlgHom.comp_assoc]
      congr 2
      ext <;> simp))

/-- The coordinate map of the exponential homomorphism is the exponential curve at the coordinate
of the additive group. -/
@[simp]
theorem expPointBialgHom_apply (h : H) :
    expPointBialgHom d hd h = aeval (ι R R 1) (expPointPolynomial d hd h) :=
  expPointAt_apply d hd _ h

/-- The value of the exponential homomorphism at `t` is the point `exp (t d)`, in every commutative
value algebra. -/
theorem mapDomain_expPointBialgHom {A : Type*} [CommRing A] [Algebra R A] (t : A) :
    BialgHom.mapDomain (expPointBialgHom d hd) ((gaPointsMulEquiv (R := R)).symm (.ofAdd t)) =
      expPointAt d hd t := by
  apply WithConv.ext
  ext h
  simp only [BialgHom.mapDomain_apply_apply, expPointBialgHom_apply, expPointAt_apply,
    ← aeval_algHom_apply, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd]

/-- The counit of the derivative of a polynomial in the coordinate of the additive group is its
linear coefficient. -/
private theorem counit_aeval_derivative (p : R[X]) :
    Coalgebra.counit (R := R) (aeval (ι R R 1) (derivative p)) = p.coeff 1 := by
  rw [← _root_.Bialgebra.counitAlgHom_apply R, ← aeval_algHom_apply,
    _root_.Bialgebra.counitAlgHom_apply, SymmetricAlgebra.counit_ι, ← coeff_zero_eq_aeval_zero',
    coeff_derivative]
  simp

/-- **The derivative at `0` of the exponential homomorphism of `d` is `d`**: its differential sends
the unit tangent vector of the additive group to `d`. -/
@[simp]
theorem derivationComp_expPointBialgHom :
    derivationComp (expPointBialgHom d hd)
      ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) = d := by
  ext x
  apply (CounitAlgebra.algEquivSelf R H R).injective
  rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, expPointBialgHom_apply,
    Derivation.map_aeval, CounitAlgebra.algEquivSelf_smul, ← gaTangentLinearEquiv_apply,
    LinearEquiv.apply_symm_apply, mul_one, counit_aeval_derivative, Algebra.algebraMap_self_apply,
    coeff_one_expPointPolynomial]

end TauCeti.Bialgebra

namespace BialgHom

open TauCeti.Bialgebra TauCeti.HopfAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Algebra ℚ H]
  {φ : H →ₐc[R] SymmetricAlgebra R R} {u : WithConv (H →ₐ[R] R)}

/-- A homomorphism from the additive group whose value at `1` is a locally unipotent point `u` is
the exponential homomorphism of `log u`. -/
theorem eq_expPointBialgHom_logPoint
    (h : mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : R))) = u)
    (hu : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom u).toLinearMap - 1) ^ n) x = 0) :
    φ = expPointBialgHom (logPoint u hu)
      (exists_iterate_leftInvariantDerivation_logPoint_eq_zero u hu) := by
  have := hasUniqueDiv_of_algebra_rat R H R
  apply eq_of_mapDomain_gaPointsMulEquiv_symm_one_eq
  rw [h, mapDomain_expPointBialgHom, expPointAt_one, expPoint_logPoint, toConv_ofConv]

/-- **The derivative at `0` of a homomorphism from the additive group is the logarithm of its value
at `1`**, when this value is a locally unipotent point. -/
theorem derivationComp_eq_logPoint
    (h : mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : R))) = u)
    (hu : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom u).toLinearMap - 1) ^ n) x = 0) :
    derivationComp φ ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) = logPoint u hu := by
  rw [eq_expPointBialgHom_logPoint h hu, derivationComp_expPointBialgHom]

end BialgHom
