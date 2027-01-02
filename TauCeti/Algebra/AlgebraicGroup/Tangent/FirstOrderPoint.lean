/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.ScalarExtension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.FormStabilizer
public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.DualNumber.Iterated
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator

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

Consequently the gauge action of a first-order point on a connection `D + A` is
`gauge (1 + s x) A = A - (s ∇_ad x + D s x)` (`Derivation.pointGauge_firstOrderPoint`). For a second
element `t` of square zero the group commutator is `⁅1 + s x, 1 + t y⁆ = 1 + s t ⁅x, y⁆`
(`Derivation.commutatorElement_firstOrderPoint`).

The condition `s * D s = 0` holds if `D s = 0`, and also if `2` is regular in `B`, since
`2 s D s = D (s * s) = 0`.

If the cotangent space of `G` is finite and projective, with Lie algebra `𝔤`, a tangent vector with
values in `B` is an element `u` of `B ⊗[R] 𝔤`. In these coordinates `Ad (1 + s u) v = v + s ⁅u, v⁆`
and `dlog (1 + s u) = (D ⊗ 𝔤) (s u)`, for `s * D s = 0`, and every invariant form on `𝔤` is
preserved by the first-order points (`Derivation.firstOrderPoint_mem_adjointFormStabilizer`),
without any condition on the components of `G`.

## Main definitions

* `Derivation.firstOrderPoint`: the point `1 + s x`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.d.
* M. Demazure, P. Gabriel, *Groupes algébriques* (1970), Chapter II, §4.
-/

public section

open TauCeti WithConv TrivSqZeroExt DualNumber
open scoped TensorProduct commutatorElement

-- The commutator bracket on the convolution algebra, used by `Derivation.toConvLieHom`.
attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- The points `1 + s x` and `1 + s y` agree exactly when `s x = s y`. -/
theorem firstOrderPoint_eq_iff {x y : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    firstOrderPoint s hs x = firstOrderPoint s hs y ↔ s • x = s • y := by
  simp_rw [← ofConv_injective.eq_iff, AlgHom.ext_iff, Derivation.ext_iff, firstOrderPoint_apply,
    add_right_inj, ← algEquivSelf_derivation_smul_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The point `1 + s 0` is the identity. -/
@[simp]
theorem firstOrderPoint_zero :
    firstOrderPoint s hs (0 : Derivation R H (Bialgebra.CounitAlgebra R H B)) = 1 := by
  rw [firstOrderPoint, dualNumberPoint_zero, map_one]

/-- For the parameter `s = 0` the first-order point is the identity. -/
@[simp]
theorem firstOrderPoint_zero_left (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint 0 (mul_zero 0) x = 1 :=
  ofConv_injective (AlgHom.ext fun a ↦ by
    rw [firstOrderPoint_apply, zero_mul, add_zero, AlgHom.convOne_apply])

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

/-- A scalar can be moved from the tangent vector to the parameter: `1 + s (b x) = 1 + (s b) x`. -/
theorem firstOrderPoint_smul (b : B) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint s hs (b • x) =
      firstOrderPoint (s * b) (by rw [mul_mul_mul_comm, hs, zero_mul]) x := by
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [firstOrderPoint_apply, firstOrderPoint_apply, algEquivSelf_derivation_smul_apply, mul_assoc]

/-- First-order points are natural in the coefficient algebra: `φ : B →ₐ[R] C` carries `1 + s x` to
`1 + φ(s) φ(x)`. -/
theorem mapValue_firstOrderPoint {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue φ (firstOrderPoint s hs x) =
      firstOrderPoint (φ s) (by rw [← map_mul, hs, map_zero]) (mapValue φ x) := by
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- Over the dual numbers and for `s = ε`, the first-order point of a constant tangent vector `x` is
the dual-number point `1 + ε x`. -/
theorem firstOrderPoint_eps_mapValue_inlAlgHom
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint (ε : B[ε]) eps_mul_eps (mapValue (inlAlgHom R B B) x) = x.dualNumberPoint := by
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [firstOrderPoint_apply, mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map]
  ext <;> simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply, algebraMap_eq_inl']

/-- Over two dual numbers and for `s = ε₁ ε₂`, the first-order point of a constant tangent vector
`x` is the image of `1 + ε x` under `ε ↦ ε₁ ε₂`. -/
theorem firstOrderPoint_inl_eps_mul_eps_mapValue_inlAlgHom
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint (inl ε * ε : B[ε][ε]) (by rw [mul_mul_mul_comm, eps_mul_eps, mul_zero])
        (mapValue (inlAlgHom R B[ε] B[ε]) (mapValue (inlAlgHom R B B) x)) =
      AlgHom.mapValue (epsMulEpsAlgHom R B) x.dualNumberPoint := by
  rw [← firstOrderPoint_eps_mapValue_inlAlgHom, mapValue_firstOrderPoint, mapValue_mapValue,
    mapValue_mapValue, epsMulEpsAlgHom_comp_inlAlgHom]
  simp only [epsMulEpsAlgHom_eps]

/-- The automorphism `1 + s d` carries the point `1 + t y` to `(1 + t y) (1 + s t y′)`, for the
derivative `y′` along `d`, when `s * d t = 0`. -/
theorem mapValue_firstOrderAlgEquiv_firstOrderPoint {t : B} (ht : t * t = 0) (d : Derivation R B B)
    (hd : s * d s = 0) (hdt : s * d t = 0) (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue (firstOrderAlgEquiv s hs d hd : B →ₐ[R] B) (firstOrderPoint t ht y) =
      firstOrderPoint t ht y *
        firstOrderPoint (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) (d.tangentDeriv y) := by
  have h : firstOrderAlgEquiv s hs d hd t = t := by simp [hdt]
  simp only [mapValue_firstOrderPoint, AlgEquiv.coe_toAlgHom, h, mapValue_firstOrderAlgEquiv,
    firstOrderPoint_add, firstOrderPoint_smul, mul_comm t s]

/-- The automorphism `1 + s d` fixes the point `1 + t y` when `s * d t = 0` and `s * t = 0`. -/
theorem mapValue_firstOrderAlgEquiv_firstOrderPoint_of_mul_eq_zero {t : B} (ht : t * t = 0)
    (d : Derivation R B B) (hd : s * d s = 0) (hdt : s * d t = 0) (hst : s * t = 0)
    (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue (firstOrderAlgEquiv s hs d hd : B →ₐ[R] B) (firstOrderPoint t ht y) =
      firstOrderPoint t ht y := by
  rw [mapValue_firstOrderAlgEquiv_firstOrderPoint s hs ht d hd hdt]
  simp only [hst, firstOrderPoint_zero_left, mul_one]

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

/-- **The adjoint action of a first-order point**: `Ad (1 + s x) d = d + s ⁅x, d⁆`. -/
theorem adDerivation_firstOrderPoint (x d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    adDerivation B
        ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm (firstOrderPoint s hs x)) d =
      d + s • ⁅x, d⁆ := by
  apply toConvLieHom_injective
  rw [map_add, _root_.map_smul, LieHom.map_lie, LieRing.of_associative_ring_bracket,
    toConvLieHom_apply, toConv_algEquivSelf_comp_adDerivation, toConv_toLinearMap_firstOrderPoint,
    toConv_toLinearMap_firstOrderPoint_inv, ← toConvLieHom_apply, ← toConvLieHom_apply]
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
  apply toConvLieHom_injective
  rw [tangentDeriv_smul, map_add, _root_.map_smul, _root_.map_smul, toConvLieHom_apply,
    toConv_algEquivSelf_comp_pointRightLogDeriv, h, toConv_toLinearMap_firstOrderPoint_inv]
  simp only [← toConvLieHom_apply, add_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, hs, hD, zero_smul, add_zero, sub_zero]

/-- **The gauge action of a first-order point**: `gauge (1 + s x) A = A - (s ∇_ad x + D s x)`, when
`s * D s = 0`. -/
theorem pointGauge_firstOrderPoint (D : Derivation R B B) (hD : s * D s = 0)
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge (firstOrderPoint s hs x) A = A - (s • D.adConnection A x + D s • x) := by
  rw [pointGauge_def, adDerivation_firstOrderPoint, pointRightLogDeriv_firstOrderPoint s hs D hD,
    tangentDeriv_smul, adConnection_apply, smul_add, ← lie_skew A x, smul_neg]
  abel

/-- **The commutator of two first-order points**: `⁅1 + s x, 1 + t y⁆ = 1 + s t ⁅x, y⁆`. -/
theorem commutatorElement_firstOrderPoint {t : B} (ht : t * t = 0)
    (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    ⁅firstOrderPoint s hs x, firstOrderPoint t ht y⁆ =
      firstOrderPoint (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) ⁅x, y⁆ := by
  rw [firstOrderPoint, firstOrderPoint, firstOrderPoint]
  exact commutatorElement_mapValue_dualNumberPoint (by ext; simp) (by ext; simp) (by simp) x y

/-- First-order points for parameters with product zero commute. -/
theorem commute_firstOrderPoint {t : B} (ht : t * t = 0) (hst : s * t = 0)
    (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Commute (firstOrderPoint s hs x) (firstOrderPoint t ht y) := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_firstOrderPoint]
  simp only [hst, firstOrderPoint_zero_left]

section ScalarExtension

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- The adjoint action of a first-order point on `B ⊗[R] 𝔤`: `Ad (1 + s u) v = v + s ⁅u, v⁆`. -/
theorem adjointLieAut_firstOrderPoint (u v : B ⊗[R] 𝔤) :
    adjointLieAut R H B (firstOrderPoint s hs (tangentScalarExtensionEquiv u)) v =
      v + s • ⁅u, v⁆ := by
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).injective
  rw [tangentScalarExtensionEquiv_adjointLieAut, adDerivation_firstOrderPoint, map_add,
    _root_.map_smul, tangentScalarExtensionEquiv_bracket]

/-- The logarithmic derivative of a first-order point in `B ⊗[R] 𝔤`:
`dlog (1 + s u) = (D ⊗ 𝔤) (s u)`, when `s * D s = 0`. -/
theorem scalarExtensionLogDeriv_firstOrderPoint (D : Derivation R B B) (hD : s * D s = 0)
    (u : B ⊗[R] 𝔤) :
    D.scalarExtensionLogDeriv (firstOrderPoint s hs (tangentScalarExtensionEquiv u)) =
      (D : B →ₗ[R] B).rTensor 𝔤 (s • u) := by
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).injective
  rw [tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    pointRightLogDeriv_firstOrderPoint _ _ _ hD, ← Lie.Derivation.ofDerivation_apply,
    tangentScalarExtensionEquiv_ofDerivation, _root_.map_smul tangentScalarExtensionEquiv]

/-- **First-order points preserve every invariant form.** -/
theorem firstOrderPoint_mem_adjointFormStabilizer {Φ : LinearMap.BilinForm R 𝔤}
    (hΦ : Φ.lieInvariant 𝔤) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    firstOrderPoint s hs x ∈ adjointFormStabilizer B Φ := by
  obtain ⟨u, rfl⟩ := (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).surjective x
  refine mem_adjointFormStabilizer_iff.2 fun v w ↦ ?_
  rw [adjointLieAut_firstOrderPoint, adjointLieAut_firstOrderPoint]
  simp only [map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination s * hΦ.baseChange B u v w + Φ.baseChange B ⁅u, v⁆ ⁅u, w⁆ * hs

end ScalarExtension

end Derivation
