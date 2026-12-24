/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation

/-!
# The adjoint action on the kernel of reduction modulo an ideal of square zero

Let `G = Spec H` be an affine group over a commutative ring `k`, and let `I` be an ideal of a
commutative `k`-algebra `R` with `I * I = ⊥`. By
`TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom`, the kernel `G(R)_I` of `G(R) → G(R ⧸ I)`
is the group of `k`-linear maps from the cotangent space at the identity to `I`. This file regards
such a map as an `R`-valued tangent vector, by `TauCeti.HopfAlgebra.congruenceTangentVector`, and
proves that conjugation by a point of `G(R)` on `G(R)_I` is the adjoint action on tangent vectors.

## Main declarations

* `TauCeti.HopfAlgebra.congruenceTangentVector_conjNormal`: the tangent vector of `g x g⁻¹` is
  `Ad(g)` of the tangent vector of `x`.
* `TauCeti.HopfAlgebra.congruenceSubgroupMapOfCotangent_conjNormal`: the homomorphism
  `G'(R)_I → G(R)_I` given by a linear map of cotangent spaces is equivariant for conjugation
  if the linear map is equivariant for the adjoint actions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.7.
-/

public section

open Coalgebra Derivation WithConv

namespace TauCeti.HopfAlgebra

open TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] {I : Ideal R} (hI : I * I ≤ ⊥)

/-- In the convolution algebra, the tangent vector of a point `x` is `x - 1`. -/
theorem toConv_congruenceTangentVector (x : congruenceSubgroup k H I) :
    toConv (congruenceTangentVector hI x : H →ₗ[k] CounitAlgebra k H R) =
      toConv (pointInCounitAlgebra R x.val).ofConv.toLinearMap - 1 := by
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  rw [ofConv_sub, LinearMap.sub_apply, LinearMap.convOne_apply, CounitAlgebra.algebraMap_base,
    ofConv_toConv, ofConv_toConv, AlgHom.toLinearMap_apply, pointInCounitAlgebra_apply]
  exact congruenceTangentVector_apply hI x h

/-- **Conjugation on the kernel of reduction is the adjoint action.** For `I * I = ⊥`, the tangent
vector of the conjugate `g x g⁻¹` of a point `x` over the identity of `G(R ⧸ I)` is `Ad(g)` of the
tangent vector of `x`. -/
theorem congruenceTangentVector_conjNormal (g : WithConv (H →ₐ[k] R))
    (x : congruenceSubgroup k H I) :
    congruenceTangentVector hI (MulAut.conjNormal g x) =
      adDerivation R (pointInCounitAlgebra R g) (congruenceTangentVector hI x) := by
  have hg : toConv (pointInCounitAlgebra R g).ofConv.toLinearMap *
      toConv (pointInCounitAlgebra R g)⁻¹.ofConv.toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]
  suffices h : toConv (congruenceTangentVector hI (MulAut.conjNormal g x) :
        H →ₗ[k] CounitAlgebra k H R) =
      toConv ↑(adDerivation R (pointInCounitAlgebra R g) (congruenceTangentVector hI x)) from
    Derivation.ext fun a ↦ congr($(h).ofConv a)
  rw [toConv_coe_adDerivation, toConv_congruenceTangentVector, toConv_congruenceTangentVector,
    MulAut.conjNormal_apply]
  simp only [map_mul, map_inv, AlgHom.toLinearMap_convMul, mul_sub, sub_mul, mul_one, hg]

section Pullback

variable {H' : Type*} [CommRing H'] [_root_.HopfAlgebra k H']
  (s : CotangentSpace k H →ₗ[k] CotangentSpace k H')

variable [Module.Finite k (CotangentSpace k H')] [Module.Projective k (CotangentSpace k H')]
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]

attribute [local instance] adjointComodule

/-- If the transpose of `s` intertwines the adjoint actions of the points `g'` and `g`, then the
homomorphism intertwines the conjugations by `g'` and `g`. -/
theorem congruenceSubgroupMapOfCotangent_conjNormal (g' : WithConv (H' →ₐ[k] R))
    (g : WithConv (H →ₐ[k] R))
    (hs : ∀ z, s.dualMap.baseChange R
      (Comodule.endOfPoint (Module.Dual k (CotangentSpace k H')) g'.ofConv z) =
        Comodule.endOfPoint (Module.Dual k (CotangentSpace k H)) g.ofConv
          (s.dualMap.baseChange R z))
    (x : congruenceSubgroup k H' I) :
    congruenceSubgroupMapOfCotangent hI s (MulAut.conjNormal g' x) =
      MulAut.conjNormal g (congruenceSubgroupMapOfCotangent hI s x) := by
  apply congruenceTangentVector_injective hI
  obtain ⟨z, hz⟩ := (tangentScalarExtensionEquiv (R := k) (A := H') (B := R)).surjective
    (congruenceTangentVector hI x)
  -- On tensors, pulling back along `s` is `s.dualMap`, and `Ad` is the action of the point.
  have hpull (w : TensorProduct k R (Module.Dual k (CotangentSpace k H'))) :
      cotangentLinearEquiv
          (cotangentLinearEquiv.symm (tangentScalarExtensionEquiv w) ∘ₗ s) =
        tangentScalarExtensionEquiv (s.dualMap.baseChange R w) := by
    rw [LinearMap.tangentScalarExtensionEquiv_baseChange_dualMap]
  have had' : adDerivation R (pointInCounitAlgebra R g') (tangentScalarExtensionEquiv z) =
      tangentScalarExtensionEquiv
        (Comodule.endOfPoint (Module.Dual k (CotangentSpace k H')) g'.ofConv z) := by
    rw [← tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k R)]
  have had (w : TensorProduct k R (Module.Dual k (CotangentSpace k H))) :
      adDerivation R (pointInCounitAlgebra R g) (tangentScalarExtensionEquiv w) =
        tangentScalarExtensionEquiv
          (Comodule.endOfPoint (Module.Dual k (CotangentSpace k H)) g.ofConv w) := by
    rw [← tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k R)]
  rw [congruenceTangentVector_conjNormal, congruenceTangentVector_congruenceSubgroupMapOfCotangent,
    congruenceTangentVector_congruenceSubgroupMapOfCotangent, congruenceTangentVector_conjNormal,
    ← hz, had', hpull, hpull, had, hs]

end Pullback

end TauCeti.HopfAlgebra
