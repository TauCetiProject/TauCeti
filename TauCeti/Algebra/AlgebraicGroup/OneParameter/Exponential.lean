/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Primitive
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Basic
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift

/-!
# Exponential homomorphisms from the additive group

Let `G` be an affine monoid over a commutative ring `R` with coordinate bialgebra `H`, where `H`
is a `ℚ`-algebra throughout. A
homomorphism `𝔾ₐ → G` is a bialgebra homomorphism `φ : H →ₐc[R] SymmetricAlgebra R R` in the
opposite direction. Its value at a parameter `t` is the image under `BialgHom.mapDomain φ` of the
point `t` of `𝔾ₐ`, that is, of `AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd t)`.

The polynomial exponential curve `TauCeti.Bialgebra.expPointAt` of a tangent vector `d` with
locally nilpotent invariant vector field is such a homomorphism. This file constructs it. A
homomorphism from `𝔾ₐ` is determined by its value at `1` when `R` has no additive torsion
(`BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_one_eq`). So, when `G` is an affine group, a
homomorphism from `𝔾ₐ` through a locally unipotent point `u` is the exponential homomorphism
of `log u`, and its derivative at `0` is `log u`. Every homomorphism from `𝔾ₐ` is the exponential
homomorphism of its derivative at `0`, by naturality of the exponential curves.

## Main declarations

* `TauCeti.Bialgebra.expPointBialgHom`: the homomorphism `t ↦ exp (t d)` from `𝔾ₐ`.
* `TauCeti.Bialgebra.derivationComp_expPointBialgHom`: its derivative at `0` is `d`.
* `Bialgebra.IsPrimitiveElem.expPointBialgHom_apply`: its composite with a homomorphism `f : G → 𝔾ₐ`
  is multiplication by `d(f)`.
* `BialgHom.eq_expPointBialgHom_derivationComp`: every homomorphism from `𝔾ₐ` is the exponential
  homomorphism of its derivative at `0`.
* `BialgHom.derivationComp_gaTangentLinearEquiv_symm_one_injective`: so it is determined by this
  derivative.
* `BialgHom.derivationComp_eq_logPoint`: the derivative at `0` of a homomorphism from `𝔾ₐ` is the
  logarithm of its value at `1`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open Polynomial WithConv TensorProduct SymmetricAlgebra TauCeti TauCeti.AdditiveGroup

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H] [Algebra ℚ H]
  (d : Derivation R H (CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)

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

/-- The composite of the exponential homomorphism `t ↦ exp (t d)` with the homomorphism to `𝔾ₐ`
given by a primitive element `f` is the endomorphism `t ↦ d(f) t` of `𝔾ₐ`. -/
theorem _root_.Bialgebra.IsPrimitiveElem.expPointBialgHom_apply {f : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem R f) :
    expPointBialgHom d hd f = ι R R (CounitAlgebra.algEquivSelf R H R (d f)) := by
  rw [TauCeti.Bialgebra.expPointBialgHom_apply, hf.expPointPolynomial_apply, map_mul, aeval_C,
    aeval_X, ← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one]

/-- The value of the exponential homomorphism at `t` is the point `exp (t d)`, in every commutative
value algebra. -/
@[simp↓]
theorem mapDomain_expPointBialgHom {A : Type*} [CommRing A] [Algebra R A] (t : A) :
    BialgHom.mapDomain (expPointBialgHom d hd) ((gaPointsMulEquiv (R := R)).symm (.ofAdd t)) =
      expPointAt d hd t := by
  apply WithConv.ext
  ext h
  simp only [BialgHom.mapDomain_apply_apply, expPointBialgHom_apply, expPointAt_apply,
    ← aeval_algHom_apply, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd]

/-- **The derivative at `0` of the exponential homomorphism of `d` is `d`**: its differential sends
the unit tangent vector of the additive group to `d`. -/
@[simp]
theorem derivationComp_expPointBialgHom :
    derivationComp (expPointBialgHom d hd)
      ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) = d := by
  -- The counit takes the derivative of a polynomial to its linear coefficient.
  have h (p : R[X]) :
      Coalgebra.counit (R := R) (aeval (ι R R 1) (derivative p)) = p.coeff 1 := by
    simp only [SymmetricAlgebra.counit_aeval_ι, coeff_derivative, Nat.cast_zero, zero_add, mul_one]
  ext x
  apply (CounitAlgebra.algEquivSelf R H R).injective
  rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, expPointBialgHom_apply,
    Derivation.map_aeval, CounitAlgebra.algEquivSelf_smul, ← gaTangentLinearEquiv_apply,
    LinearEquiv.apply_symm_apply, mul_one, h, Algebra.algebraMap_self_apply,
    coeff_one_expPointPolynomial]

end TauCeti.Bialgebra

namespace BialgHom

open TauCeti.Bialgebra TauCeti.HopfAlgebra

section Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [Algebra ℚ H]

/-- **A homomorphism from the additive group is the exponential homomorphism of its derivative at
`0`.** The derivative satisfies the nilpotence hypothesis by
`BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero` and
`TauCeti.AdditiveGroup.exists_iterate_leftInvariantDerivation_eq_zero`. -/
theorem eq_expPointBialgHom_derivationComp (φ : H →ₐc[R] SymmetricAlgebra R R)
    (hφ : ∀ x, ∃ n, (leftInvariantDerivation (derivationComp φ
      ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)))^[n] x = 0) :
    φ = expPointBialgHom (derivationComp φ ((gaTangentLinearEquiv (R := R) (B := R)).symm 1))
      hφ := by
  let : Algebra ℚ (SymmetricAlgebra R R) := (φ.toAlgHom.toRingHom.comp (algebraMap ℚ H)).toAlgebra
  let d := (gaTangentLinearEquiv (R := R) (B := R)).symm 1
  have hd := exists_iterate_leftInvariantDerivation_eq_zero d
  -- The exponential homomorphism of the unit tangent vector of `𝔾ₐ` is the identity.
  have hid : expPointBialgHom d hd = .id R _ := by
    refine BialgHom.coe_toAlgHom_injective (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring ?_))
    refine ((isPrimitiveElem_ι (R := R) (1 : R)).expPointBialgHom_apply d hd).trans ?_
    rw [← gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]
    simp
  ext x
  rw [expPointBialgHom_apply, ← φ.expPointPolynomial_comp d hd hφ]
  exact (DFunLike.congr_fun hid (φ x)).symm.trans (expPointBialgHom_apply d hd (φ x))

/-- **A homomorphism from the additive group is determined by its derivative at `0`**, if the
coordinate ring of the target is a `ℚ`-algebra. -/
theorem derivationComp_gaTangentLinearEquiv_symm_one_injective :
    Function.Injective fun φ : H →ₐc[R] SymmetricAlgebra R R ↦
      derivationComp φ ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) := by
  intro φ ψ h
  have hn (χ : H →ₐc[R] SymmetricAlgebra R R) :=
    χ.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _
      (exists_iterate_leftInvariantDerivation_eq_zero
        ((gaTangentLinearEquiv (R := R) (B := R)).symm 1))
  rw [φ.eq_expPointBialgHom_derivationComp (hn φ), ψ.eq_expPointBialgHom_derivationComp (hn ψ)]
  simp only [h]

end Bialgebra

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
