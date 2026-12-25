/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal

/-!
# First-order points of an affine group

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, let `B`
be a commutative `R`-algebra and let `s ∈ B` have square zero. A tangent vector `x ∈ Lie(G)(B)`
gives the point `1 + s x` of `G(B)`, `Derivation.firstOrderPoint s hs x`: the specialization at
`ε = s` of the dual-number point `1 + ε x` (`Derivation.dualNumberPoint`). Every coefficient ring
with a square-zero element can thus be used in place of the dual numbers, without a change of
rings.

Sums of tangent vectors go to products of points. The adjoint action and the logarithmic derivative
of a first-order point are

* `Ad (1 + s x) d = d + s ⁅x, d⁆` (`Derivation.adDerivation_firstOrderPoint`);
* `dlog (1 + s x) = (s x)′`, for a derivation `D` of `B` with `s * D s = 0`, where `y ↦ y′` is the
  coefficientwise derivative (`Derivation.pointRightLogDeriv_firstOrderPoint`).

The condition `s * D s = 0` holds if `D s = 0`, and also if `2` is regular in `B`, since
`2 s D s = D (s * s) = 0`.

## Main definitions

* `Derivation.firstOrderPoint`: the point `1 + s x`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.d.
* M. Demazure, P. Gabriel, *Groupes algébriques* (1970), Chapter II, §4.
-/

public section

open TauCeti WithConv TrivSqZeroExt DualNumber

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]
  (s : B) (hs : s * s = 0)

/-- **The first-order point** `1 + s x` of a tangent vector `x`, for `s` of square zero: the image
of the dual-number point `1 + ε x` under `ε ↦ s`. -/
noncomputable def firstOrderPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    WithConv (H →ₐ[R] B) :=
  AlgHom.mapValue (DualNumber.lift ⟨(AlgHom.id R B, s), hs, fun _ ↦ Commute.all _ _⟩)
    x.dualNumberPoint

/-- In the convolution algebra of linear maps `H → B`, the point `1 + s x` is `1 + s • x`. -/
theorem toConv_toLinearMap_firstOrderPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv (firstOrderPoint s hs x).ofConv.toLinearMap =
      1 + s • toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
  rw [firstOrderPoint, toConv_toLinearMap_mapValue_dualNumberPoint, DualNumber.lift_apply_eps]
  congr 2
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The value of `1 + s x` at `a` is `counit a + s x(a)`. -/
@[simp]
theorem firstOrderPoint_apply (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) (a : H) :
    (firstOrderPoint s hs x).ofConv a = algebraMap R B (Coalgebra.counit a) +
      s * Bialgebra.CounitAlgebra.algEquivSelf R H B (x a) := by
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply] using LinearMap.congr_fun
    (congrArg ofConv (toConv_toLinearMap_firstOrderPoint s hs x)) a

/-- The point `1 + s 0` is the identity. -/
@[simp]
theorem firstOrderPoint_zero :
    firstOrderPoint s hs (0 : Derivation R H (Bialgebra.CounitAlgebra R H B)) = 1 := by
  rw [firstOrderPoint, dualNumberPoint_zero, map_one]

/-- **Tangent vectors add as first-order points multiply**:
`1 + s (x + y) = (1 + s x) (1 + s y)`. -/
@[simp]
theorem firstOrderPoint_add (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint s hs (x + y) = firstOrderPoint s hs x * firstOrderPoint s hs y := by
  rw [firstOrderPoint, dualNumberPoint_add, map_mul, firstOrderPoint, firstOrderPoint]

/-- The first-order point of `-x` is the inverse of that of `x`. -/
@[simp]
theorem firstOrderPoint_neg (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint s hs (-x) = (firstOrderPoint s hs x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← firstOrderPoint_add, neg_add_cancel, firstOrderPoint_zero]

/-- First-order points are natural in the coefficient algebra: `φ : B →ₐ[R] C` carries `1 + s x` to
`1 + φ(s) φ(x)`. -/
theorem mapValue_firstOrderPoint {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue φ (firstOrderPoint s hs x) =
      firstOrderPoint (φ s) (by rw [← map_mul, hs, map_zero]) (mapValue φ x) := by
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- First-order points are natural in the group: the homomorphism given by `φ : H' →ₐc[R] H` carries
`1 + s x` to `1 + s dφ(x)`. -/
theorem mapDomain_firstOrderPoint {H' : Type*} [CommRing H'] [HopfAlgebra R H'] (φ : H' →ₐc[R] H)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    BialgHom.mapDomain φ (firstOrderPoint s hs x) = firstOrderPoint s hs (derivationComp φ x) := by
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, firstOrderPoint_apply, firstOrderPoint_apply,
    algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, CoalgHomClass.counit_comp_apply]

/-- The inverse of `1 + s x`, in the convolution algebra, is `1 - s • x`. -/
private theorem toConv_toLinearMap_firstOrderPoint_inv
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((firstOrderPoint s hs x)⁻¹).ofConv.toLinearMap =
      1 - s • toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
  rw [← firstOrderPoint_neg, toConv_toLinearMap_firstOrderPoint, Derivation.coe_neg_linearMap,
    LinearMap.comp_neg, toConv_neg, smul_neg, ← sub_eq_add_neg]

/-- Scalar multiplication of tangent vectors, in the convolution algebra. -/
private theorem toConv_algEquivSelf_comp_smul (b : B)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (↑(b • x) : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      b • toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply] using
    algEquivSelf_derivation_smul_apply b x a

/-- **The adjoint action of a first-order point**: `Ad (1 + s x) d = d + s ⁅x, d⁆`. -/
theorem adDerivation_firstOrderPoint (x d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    adDerivation B
        ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm (firstOrderPoint s hs x)) d =
      d + s • ⁅x, d⁆ := by
  apply toConv_algEquivSelf_comp_injective
  beta_reduce
  rw [toConv_algEquivSelf_comp_adDerivation, toConv_toLinearMap_firstOrderPoint,
    toConv_toLinearMap_firstOrderPoint_inv, Derivation.coe_add_linearMap, LinearMap.comp_add,
    toConv_add, toConv_algEquivSelf_comp_smul, toConv_algEquivSelf_comp_lie]
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    hs, zero_smul, smul_sub]
  abel

/-- **The logarithmic derivative of a first-order point**: `dlog (1 + s x) = (s x)′`, when
`s * D s = 0`. -/
theorem pointRightLogDeriv_firstOrderPoint (D : Derivation R B B) (hD : s * D s = 0)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointRightLogDeriv (firstOrderPoint s hs x) = D.tangentDeriv (s • x) := by
  -- The derivative of the point is `(s x)′`, since `D` kills the counit.
  have h : toConv ((D : B →ₗ[R] B) ∘ₗ (firstOrderPoint s hs x).ofConv.toLinearMap) =
      D s • toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) +
        s • toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          (D.tangentDeriv x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
    refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
    simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply, algEquivSelf_tangentDeriv_apply, add_comm,
      mul_comm]
  apply toConv_algEquivSelf_comp_injective
  beta_reduce
  rw [toConv_algEquivSelf_comp_pointRightLogDeriv, h, toConv_toLinearMap_firstOrderPoint_inv,
    tangentDeriv_smul, Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add,
    toConv_algEquivSelf_comp_smul, toConv_algEquivSelf_comp_smul]
  simp only [add_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hs,
    hD, zero_smul, add_zero, sub_zero]

end Derivation
