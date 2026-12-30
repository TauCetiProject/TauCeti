/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential

/-!
# Tangent vectors of diagonalizable subgroups

Let `D(X)` be the diagonalizable group with character group `X` over a commutative ring `R`, and let
`D(X) → G` be a homomorphism to an affine group, with coordinate map `π`. The tangent vectors of
`D(X)` at the identity are the additive maps `c : X → R`
(`TauCeti.DiagonalizableGroup.tangentLinearEquiv`), where `c x` is the derivative of the character
`x`. This file studies their images `tangentVector π c` in the Lie algebra of `G`, written as the
dual of the augmentation cotangent space.

These vectors commute, and `tangentVector π c` acts on the adjoint weight space of a character `x`
by the scalar `c x`. When `D(X)` is a closed subgroup, `c` is determined by its vector, and a
rational point normalizing `D(X)` acts on the vectors through its action on the characters.

## Main definitions

* `TauCeti.DiagonalizableGroup.tangentVector`: the tangent vector of `G` given by an additive map on
  the characters.

## Main results

* `TauCeti.DiagonalizableGroup.mem_range_tangentVector_iff`: these vectors form the image of the
  differential of `D(X) → G`.
* `TauCeti.DiagonalizableGroup.tangentVector_injective`: for a closed subgroup, the vector
  determines the additive map.
* `TauCeti.DiagonalizableGroup.dualCotangentMap_tangentVector` and
  `TauCeti.DiagonalizableGroup.tangentVector_mapDomainBialgHom_comp`: naturality in `G` and in `X`.
* `TauCeti.DiagonalizableGroup.lie_tangentVector`: the bracket with a vector of an adjoint weight
  space.
* `TauCeti.DiagonalizableGroup.basePointsRepresentation_inv_tangentVector`: the adjoint action of
  the normalizer.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 12.
-/

public section

open Module

namespace TauCeti.DiagonalizableGroup

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

/-- **The tangent vector of a homomorphism `D(X) → G` with given derivatives of the characters**:
the image in `Lie G` of the tangent vector of `D(X)` that differentiates the character `x` to
`c x`. -/
noncomputable def tangentVector :
    (X →ₗ[ℤ] R) →ₗ[R] Dual R (Bialgebra.CotangentSpace R H) :=
  (Derivation.cotangentLinearEquiv.symm.toLinearMap ∘ₗ derivationComp (B := R) π) ∘ₗ
    (tangentLinearEquiv R X R).symm.toLinearMap

/-- As a derivation, `tangentVector π c` is the differential of `π` at the tangent vector of `D(X)`
given by `c`. -/
@[simp]
theorem cotangentLinearEquiv_tangentVector (c : X →ₗ[ℤ] R) :
    Derivation.cotangentLinearEquiv (B := R) (tangentVector π c) =
      derivationComp (B := R) π ((tangentLinearEquiv R X R).symm c) :=
  LinearEquiv.apply_symm_apply _ _

/-- A vector of `Lie G` is of the form `tangentVector π c` exactly when it is in the image of the
differential of `π`. -/
theorem mem_range_tangentVector_iff {x : Dual R (Bialgebra.CotangentSpace R H)} :
    x ∈ LinearMap.range (tangentVector π) ↔
      ∃ d, derivationComp (B := R) π d = Derivation.cotangentLinearEquiv (B := R) x := by
  simp only [LinearMap.mem_range, (tangentLinearEquiv R X R).symm.surjective.exists,
    ← cotangentLinearEquiv_tangentVector, EmbeddingLike.apply_eq_iff_eq]

/-- For a closed subgroup `D(X)` of `G`, a vector of its Lie algebra is determined by the
derivatives of the characters. -/
theorem tangentVector_injective (hπ : Function.Surjective π) :
    Function.Injective (tangentVector π) := fun c d h ↦
  (tangentLinearEquiv R X R).symm.injective <| derivationComp_injective_of_surjective π hπ <| by
    rw [← cotangentLinearEquiv_tangentVector, h, cotangentLinearEquiv_tangentVector]

/-- **Naturality in the group.** The differential of a homomorphism `Spec H → Spec H'` sends the
tangent vector of `D(X) → Spec H` given by `c` to that of the composite `D(X) → Spec H'`. -/
@[simp]
theorem dualCotangentMap_tangentVector {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    (f : H' →ₐc[R] H) (c : X →ₗ[ℤ] R) :
    Derivation.dualCotangentMap f (tangentVector π c) = tangentVector (π.comp f) c := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H') (B := R)).injective
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, cotangentLinearEquiv_tangentVector,
    cotangentLinearEquiv_tangentVector, derivationComp_comp, LinearMap.comp_apply]

/-- **Naturality in the character group.** The tangent vector of a composite `D(Y) → D(X) → G`,
whose first homomorphism is given by `f : X →+ Y`, is obtained by restricting the derivatives of the
characters along `f`. -/
@[simp]
theorem tangentVector_mapDomainBialgHom_comp {Y : Type*} [AddCommGroup Y] (f : X →+ Y)
    (c : Y →ₗ[ℤ] R) :
    tangentVector ((MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative f)).comp π) c =
      tangentVector π (c ∘ₗ f.toIntLinearMap) := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  rw [cotangentLinearEquiv_tangentVector, cotangentLinearEquiv_tangentVector, derivationComp_comp,
    LinearMap.comp_apply]
  congr 1
  rw [LinearEquiv.eq_symm_apply, tangentLinearEquiv_derivationComp_mapDomainBialgHom,
    LinearEquiv.apply_symm_apply]

/-- The vectors `tangentVector π c` commute, since `D(X)` is commutative. -/
@[simp]
theorem lie_tangentVector_tangentVector (c d : X →ₗ[ℤ] R) :
    ⁅tangentVector π c, tangentVector π d⁆ = 0 := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  rw [Derivation.cotangentLinearEquiv_bracket, cotangentLinearEquiv_tangentVector,
    cotangentLinearEquiv_tangentVector, ← derivationComp_bracket, trivial_lie_zero, map_zero,
    map_zero]

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

attribute [local instance] Derivation.adjointComodule in
/-- **The adjoint action of the normalizer of `D(X)` on its Lie algebra.** If `g` is a rational
point of the normalizer, then `g⁻¹` acts on the Lie algebra of `D(X)` through the action of `g` on
the characters. -/
theorem basePointsRepresentation_inv_tangentVector [ConnectedSpace (PrimeSpectrum R)]
    (hπ : Function.Surjective π) (g : BialgHom.normalizerPoints π hπ) (c : X →ₗ[ℤ] R) :
    Comodule.basePointsRepresentation (H := H) (Dual R (Bialgebra.CotangentSpace R H))
        (g : WithConv (H →ₐ[R] R))⁻¹ (tangentVector π c) =
      tangentVector π (c ∘ₗ (AddMonoidHom.toMultiplicative.symm
        (BialgHom.normalizerCharacterHom π hπ g).toMonoidHom).toIntLinearMap) := by
  set w := AddMonoidHom.toMultiplicative.symm
    (BialgHom.normalizerCharacterHom π hπ g).toMonoidHom with hw
  have hw' : ((MonoidAlgebra.domCongr R R (BialgHom.normalizerCharacterHom π hπ g)).toAlgHom :
      _ →ₐ[R] _) = MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative w) := by
    ext
    simp [hw]
  have h : π.comp (HopfAlgebra.pointConjugationBialgEquiv
      (g : WithConv (H →ₐ[R] R))⁻¹).toBialgHom =
        (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative w)).comp π := by
    refine BialgHom.coe_toAlgHom_injective ?_
    rw [BialgHom.comp_toAlgHom, BialgHom.comp_toAlgHom,
      HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, BialgHom.normalizerCharacterHom_comp π hπ g,
      ← hw']
  rw [← Derivation.dualCotangentMap_pointConjugationBialgEquiv, dualCotangentMap_tangentVector, h,
    tangentVector_mapDomainBialgHom_comp]

section Bracket

universe u

variable {R H : Type u} {X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

/-- `tangentVector π c` acts on the adjoint weight space of the character `x` by the scalar
`c x`. -/
theorem lie_tangentVector (c : X →ₗ[ℤ] R) {x : X} {y : Dual R (Bialgebra.CotangentSpace R H)}
    (hy : y ∈ Derivation.adjointWeightSpace π (.ofAdd x)) :
    ⁅tangentVector π c, y⁆ = c x • y := by
  have h := Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace
    ((tangentLinearEquiv R X R).symm c) hy
  rwa [algEquivSelf_tangentLinearEquiv_symm_single, Derivation.cotangentDualLieEquiv_symm_apply,
    ← cotangentLinearEquiv_tangentVector, LinearEquiv.symm_apply_apply] at h

end Bracket

end TauCeti.DiagonalizableGroup
