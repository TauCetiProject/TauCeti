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
such a map as an `R`-valued tangent vector and proves that conjugation by a point of `G(R)` on
`G(R)_I` is the adjoint action on tangent vectors.

## Main declarations

* `TauCeti.HopfAlgebra.congruenceTangentVector`: the tangent vector `h ↦ x(h) - ε(h)` of a point `x`
  of `G(R)_I`.
* `TauCeti.HopfAlgebra.congruenceTangentVector_conjNormal`: the tangent vector of `g x g⁻¹` is
  `Ad(g)` of the tangent vector of `x`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.7.
-/

public section

open Coalgebra Derivation WithConv

namespace TauCeti.HopfAlgebra

open TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] {I : Ideal R} (hI : I * I ≤ ⊥)

/-- For `I * I = ⊥`, the `R`-valued tangent vector `h ↦ x(h) - ε(h)` of a point `x` of `G(R)` over
the identity of `G(R ⧸ I)`. -/
noncomputable def congruenceTangentVector (x : congruenceSubgroup k H I) :
    Derivation k H (CounitAlgebra k H R) :=
  cotangentLinearEquiv
    ((I.subtype.restrictScalars k) ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd)

/-- The tangent vector of `x` corresponds to the linear map of `x` on the cotangent space. -/
theorem congruenceTangentVector_def (x : congruenceSubgroup k H I) :
    congruenceTangentVector hI x = cotangentLinearEquiv
      ((I.subtype.restrictScalars k) ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd) :=
  (rfl)

/-- The tangent vector of a point `x` has the value `x(h) - ε(h)` at `h`. -/
@[simp]
theorem congruenceTangentVector_apply (x : congruenceSubgroup k H I) (h : H) :
    congruenceTangentVector hI x h = x.val.ofConv h - algebraMap k R (counit h) := by
  rw [congruenceTangentVector_def, cotangentLinearEquiv_apply_apply]
  exact coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h

/-- A point over the identity is determined by its tangent vector. -/
theorem congruenceTangentVector_injective :
    Function.Injective (congruenceTangentVector (k := k) (H := H) hI) := by
  intro x y hxy
  refine Subtype.ext (ofConv_injective (AlgHom.ext fun h ↦ ?_))
  have h' := DFunLike.congr_fun hxy h
  rw [congruenceTangentVector_apply, congruenceTangentVector_apply] at h'
  exact sub_left_injective h'

/-- In the convolution algebra, the tangent vector of a point `x` is `x - 1`. -/
theorem toConv_congruenceTangentVector (x : congruenceSubgroup k H I) :
    toConv (congruenceTangentVector hI x : H →ₗ[k] CounitAlgebra k H R) =
      toConv (pointInCounitAlgebra R x.val).ofConv.toLinearMap - 1 := by
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  have hx := pointInCounitAlgebra_apply R x.val h
  exact (congruenceTangentVector_apply hI x h).trans
    (congrArg (· - algebraMap k R (counit h)) hx.symm)

/-- **Conjugation on the kernel of reduction is the adjoint action.** For `I * I = ⊥`, the tangent
vector of the conjugate `g x g⁻¹` of a point `x` over the identity of `G(R ⧸ I)` is `Ad(g)` of the
tangent vector of `x`. -/
theorem congruenceTangentVector_conjNormal (g : WithConv (H →ₐ[k] R))
    (x : congruenceSubgroup k H I) :
    congruenceTangentVector hI (MulAut.conjNormal g x) =
      adDerivation R (pointInCounitAlgebra R g) (congruenceTangentVector hI x) := by
  refine Derivation.coe_injective (funext fun h ↦ ?_)
  refine congrArg (fun F : WithConv (H →ₗ[k] CounitAlgebra k H R) ↦ F.ofConv h)
    (?_ : toConv (congruenceTangentVector hI (MulAut.conjNormal g x) :
        H →ₗ[k] CounitAlgebra k H R) =
      toConv (adDerivation R (pointInCounitAlgebra R g) (congruenceTangentVector hI x) :
        H →ₗ[k] CounitAlgebra k H R))
  rw [toConv_coe_adDerivation, toConv_congruenceTangentVector, toConv_congruenceTangentVector,
    mul_sub, sub_mul, mul_one, ← AlgHom.toLinearMap_convMul, ← AlgHom.toLinearMap_convMul,
    ← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne,
    MulAut.conjNormal_apply, map_mul, map_mul, map_inv]

end TauCeti.HopfAlgebra
