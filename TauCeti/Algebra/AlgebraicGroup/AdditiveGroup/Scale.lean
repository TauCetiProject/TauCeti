/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.OppositeRootRelation
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent

/-!
# Scalar multiplication on the additive group

Multiplication by a scalar `c` of the base ring is an endomorphism of `𝔾ₐ`. This file defines it on
coordinate rings and describes its composite with a homomorphism `x : 𝔾ₐ → G`, that is, the
homomorphism `a ↦ x(c a)`. Rescaling does not change the weight of a torus acting on `x` through
conjugation. If `x` and `y` satisfy the relation of `SL₂`, then so do `a ↦ x(c a)` and
`a ↦ y(c⁻¹ a)`, with the same cocharacter.

## Main definitions

* `TauCeti.AdditiveGroup.gaScale`: multiplication by `c` on `𝔾ₐ`, on coordinate rings.

## Main results

* `TauCeti.AdditiveGroup.gaScale_one` and `TauCeti.AdditiveGroup.gaScale_comp_gaScale`: the identity
  and composites.
* `TauCeti.AdditiveGroup.mapDomain_gaScale`: on points it is multiplication by `c`.
* `TauCeti.AdditiveGroup.coeff_gaScale`: it multiplies the coefficient of `xⁿ` by `cⁿ`. For `n = 1`
  this says that its differential is multiplication by `c`
  (`TauCeti.AdditiveGroup.coeff_one_gaScale`).
* `TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv_comp_map_gaScale`: compatibility with base change.
* `BialgHom.HasConjugationWeight.gaScale_comp`: rescaling preserves the conjugation weight.
* `BialgHom.HasOppositeRootRelation.gaScale_comp`: rescaling two opposite root groups by inverse
  units preserves the relation of `SL₂`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 2.1.
-/

public section

open SymmetricAlgebra WithConv
open scoped TensorProduct

namespace TauCeti.AdditiveGroup

variable {R : Type*} [CommSemiring R]

/-- Multiplication by `c` on `𝔾ₐ`, on coordinate rings. -/
noncomputable def gaScale (c : R) : SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  ofPrimitiveElem (isPrimitiveElem_ι c)

/-- Multiplication by `c` on `𝔾ₐ` pulls the linear function `r` back to `c * r`. -/
@[simp]
theorem gaScale_ι (c r : R) : gaScale c (ι R R r) = ι R R (c * r) := by
  rw [gaScale, ofPrimitiveElem_ι, ← map_smul, smul_eq_mul, mul_comm]

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem gaScale_one : gaScale (1 : R) = BialgHom.id R (SymmetricAlgebra R R) :=
  BialgHom.coe_toAlgHom_injective <| algHom_ext <| LinearMap.ext_ring <| by simp

/-- The composite of the multiplications by `c` and `d` is multiplication by `c * d`. -/
@[simp]
theorem gaScale_comp_gaScale (c d : R) : (gaScale c).comp (gaScale d) = gaScale (c * d) :=
  BialgHom.coe_toAlgHom_injective <| algHom_ext <| LinearMap.ext_ring <| by simp

/-- **On points, `gaScale c` is multiplication by `c`.** The priority is high so that `simp` applies
this before it writes the point as a composite of algebra maps. -/
@[simp high]
theorem mapDomain_gaScale {A : Type*} [CommSemiring A] [Algebra R A] (c : R) (a : A) :
    (gaScale c).mapDomain ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      (gaPointsMulEquiv (R := R)).symm (.ofAdd (algebraMap R A c * a)) := by
  refine (gaPointsMulEquiv (R := R)).injective ?_
  have hc : ι R R c = c • ι R R 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [gaScale, gaPointsMulEquiv_mapDomain_ofPrimitiveElem, MulEquiv.apply_symm_apply, hc, map_smul,
    gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, Algebra.smul_def]

/-- Multiplication by scalars on `𝔾ₐ` commutes with base change. -/
theorem gaScalarTensorBialgEquiv_comp_map_gaScale (S : Type*) [CommSemiring S] [Algebra R S]
    (c : R) : (gaScalarTensorBialgEquiv (k := R) (K := S)).toBialgHom.comp
        (Bialgebra.TensorProduct.map (.id S S) (gaScale c)) =
      (gaScale (algebraMap R S c)).comp
        (gaScalarTensorBialgEquiv (k := R) (K := S)).toBialgHom := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (algHom_ext ?_))
  ext
  simp

/-- Multiplication by `c` on `𝔾ₐ` multiplies the coefficient of `xⁿ` in a function by `cⁿ`. -/
@[simp]
theorem coeff_gaScale (c : R) (n : ℕ) (f : SymmetricAlgebra R R) :
    coeff R n (gaScale c f) = c ^ n * coeff R n f := by
  suffices coeff R n ∘ₗ (gaScale c : SymmetricAlgebra R R →ₗ[R] SymmetricAlgebra R R) =
    c ^ n • coeff R n from LinearMap.congr_fun this f
  refine (monomialBasis R).ext fun m ↦ ?_
  have hc : ι R R c = c • ι R R 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [LinearMap.comp_apply, BialgHom.coe_toLinearMap, LinearMap.smul_apply, monomialBasis_apply,
    map_pow, gaScale_ι, mul_one, hc, smul_pow, map_smul, coeff_pow]
  obtain rfl | h := eq_or_ne m n <;> simp [*]

/-- **The differential of `gaScale c` is multiplication by `c`**: it multiplies the linear
coefficient of a function by `c`. -/
theorem coeff_one_gaScale (c : R) (f : SymmetricAlgebra R R) :
    coeff R 1 (gaScale c f) = c * coeff R 1 f := by
  rw [coeff_gaScale, pow_one]

end TauCeti.AdditiveGroup

namespace BialgHom

open TauCeti TauCeti.AdditiveGroup

/-- If a diagonalizable group acts on `x : 𝔾ₐ → G` through the character `α`, then it acts on
`a ↦ x(c a)` through `α`. -/
theorem HasConjugationWeight.gaScale_comp {R H X : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommMonoid X] {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H →ₐc[R] MonoidAlgebra R X} {α : X} (h : x.HasConjugationWeight π α) (c : R) :
    ((gaScale c).comp x).HasConjugationWeight π α := by
  refine hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  rw [mapDomain_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, mapDomain_gaScale,
    mapDomain_gaScale, h.mapDomain_mul_mapDomain, mul_left_comm]

/-- **Rescaling opposite root groups by inverse units.** If `x` and `y` satisfy the relation of
`SL₂` with the cocharacter `l` and the constant `a`, then so do `u ↦ x(c u)` and `v ↦ y(c⁻¹ v)`. -/
theorem HasOppositeRootRelation.gaScale_comp {R H A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring A] [Algebra R A] {x y : H →ₐc[R] SymmetricAlgebra R R}
    {l : H →ₐc[R] LaurentPolynomial R} {a : A} (h : x.HasOppositeRootRelation y l a) (c : Rˣ) :
    ((gaScale (c : R)).comp x).HasOppositeRootRelation ((gaScale (↑c⁻¹ : R)).comp y) l a := by
  refine hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  have hc : algebraMap R A c * algebraMap R A ↑c⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [mapDomain_comp, MonoidHom.comp_apply, mapDomain_gaScale]
  rw [hasOppositeRootRelation_iff.mp h _ _ p (by
      rw [mul_mul_mul_comm, hc, one_mul, hp]), mul_left_comm, mul_left_comm (↑p⁻¹ : A)]

end BialgHom
