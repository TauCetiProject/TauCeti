/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.TransferInstance
public import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.Algebra.Lie.Basic

/-!
# The cotangent-dual model of the tangent Lie algebra

For a commutative bialgebra `H` over `R`, the tangent space at the identity has two models:
counit-valued derivations of `H`, and the linear dual of the augmentation cotangent space
`ker(ε) / ker(ε)²`. The existing linear equivalence between them transports the convolution
commutator to the cotangent-dual model. This file records the resulting Lie algebra structure and
packages the comparison as a Lie equivalence.

## Main declarations

* `Derivation.cotangentDualLieEquiv`: the cotangent dual is canonically the tangent Lie
  algebra of counit-valued derivations.
* `Derivation.derivationCompLieHom_eq_iff`: a homomorphism of Lie algebras is the differential of a
  bialgebra homomorphism in one model if and only if it is in the other.
* `BialgHom.dualCotangentMap_lie`: the differential of a homomorphism preserves the bracket.
* `Derivation.dualCotangentLieEquiv`: the differential of an isomorphism of groups is an isomorphism
  of Lie algebras.
* `LinearMap.toConvLieHom_cotangentLinearEquiv`: in the convolution algebra, the tangent vector
  of a linear map `f` on the cotangent space is `a ↦ f (da)`.
* `Derivation.tangentScalarExtensionLieEquiv`: scalar extension of the cotangent-dual
  Lie algebra agrees with coefficient-valued tangent derivations.
* `Derivation.isNilpotent_ad_tangentScalarExtensionEquiv_iff`: this comparison preserves and
  reflects `ad`-nilpotency over the base ring.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a and item 10.20.

This identifies the fixed module used by the adjoint representation with `Lie(G)`.
-/

public section

open scoped TensorProduct

namespace Derivation

open TauCeti _root_.Coalgebra TensorProduct WithConv

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H]

section Bialgebra

variable [Bialgebra R H]

section Base

/-- The Lie ring structure on the dual augmentation cotangent space, transported from
counit-valued derivations through `cotangentLinearEquiv`. -/
noncomputable instance instLieRingCotangentDual :
    LieRing (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  (cotangentLinearEquiv (R := R) (A := H) (B := R)).toAddEquiv.lieRing

/-- The Lie algebra structure on the dual augmentation cotangent space, transported from
counit-valued derivations through `cotangentLinearEquiv`. -/
noncomputable instance instLieAlgebraCotangentDual :
    LieAlgebra R (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  (cotangentLinearEquiv (R := R) (A := H) (B := R)).lieAlgebra

/-- The canonical Lie equivalence from the dual augmentation cotangent space to the tangent Lie
algebra of counit-valued derivations. -/
noncomputable def cotangentDualLieEquiv :
    LieEquiv R (Module.Dual R (Bialgebra.CotangentSpace R H))
      (Derivation R H (Bialgebra.CounitAlgebra R H R)) :=
  (cotangentLinearEquiv (R := R) (A := H) (B := R)).lieEquiv R

/-- The cotangent-dual Lie equivalence has the existing cotangent linear equivalence as its
underlying map. -/
@[simp]
theorem cotangentDualLieEquiv_apply
    (f : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentDualLieEquiv (R := R) (H := H) f =
      cotangentLinearEquiv (R := R) (A := H) (B := R) f := by
  exact LinearEquiv.lieEquiv_apply _ f

/-- The inverse cotangent-dual Lie equivalence has the inverse cotangent linear equivalence as
its underlying map. -/
@[simp]
theorem cotangentDualLieEquiv_symm_apply
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    (cotangentDualLieEquiv (R := R) (H := H)).symm d =
      (cotangentLinearEquiv (R := R) (A := H) (B := R)).symm d := by
  exact LinearEquiv.lieEquiv_symm_apply _ d

/-- The bracket on the cotangent dual is characterized by transport to the convolution bracket
on counit-valued derivations. -/
@[simp]
theorem cotangentLinearEquiv_bracket
    (f g : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentLinearEquiv (R := R) (A := H) (B := R) ⁅f, g⁆ =
      ⁅cotangentLinearEquiv f, cotangentLinearEquiv g⁆ :=
  (cotangentDualLieEquiv (R := R) (H := H)).map_lie f g

/-- The differential of a bialgebra homomorphism `φ` on counit-valued derivations is the transport
of a homomorphism `θ` of cotangent-dual Lie algebras if and only if the differential of `φ` on the
cotangent duals is `θ`. -/
theorem derivationCompLieHom_eq_iff {H' : Type*} [CommRing H'] [Bialgebra R H'] (φ : H →ₐc[R] H')
    (θ : Module.Dual R (Bialgebra.CotangentSpace R H') →ₗ⁅R⁆
      Module.Dual R (Bialgebra.CotangentSpace R H)) :
    derivationCompLieHom (B := R) φ = cotangentDualLieEquiv.toLieHom.comp
        (θ.comp cotangentDualLieEquiv.symm.toLieHom) ↔
      ∀ x, dualCotangentMap φ x = θ x := by
  rw [LieHom.ext_iff, (cotangentDualLieEquiv (R := R) (H := H')).surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [← (cotangentLinearEquiv (R := R) (A := H) (B := R)).injective.eq_iff,
    cotangentLinearEquiv_dualCotangentMap]
  simp

/-- The differential of a homomorphism of affine monoid schemes preserves the Lie bracket of the
cotangent-dual model. -/
@[simp]
theorem _root_.BialgHom.dualCotangentMap_lie {L : Type*} [CommRing L] [Bialgebra R L]
    (φ : H →ₐc[R] L) (x y : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    dualCotangentMap φ ⁅x, y⁆ = ⁅dualCotangentMap φ x, dualCotangentMap φ y⁆ := by
  apply (cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  simp only [cotangentLinearEquiv_dualCotangentMap, cotangentLinearEquiv_bracket,
    derivationComp_bracket]

variable {L : Type*} [CommRing L] [Bialgebra R L]

/-- The differential of a bialgebra equivalence, as an equivalence of Lie algebras written as duals
of augmentation cotangent spaces. -/
noncomputable def dualCotangentLieEquiv (e : H ≃ₐc[R] L) :
    Module.Dual R (Bialgebra.CotangentSpace R L) ≃ₗ⁅R⁆
      Module.Dual R (Bialgebra.CotangentSpace R H) :=
  { dualCotangentEquiv e with
    map_lie' := fun {x y} ↦ by
      simpa only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
        dualCotangentEquiv_apply] using e.toBialgHom.dualCotangentMap_lie x y }

/-- The equivalence of Lie algebras `dualCotangentLieEquiv e` is the differential of `e`. -/
@[simp]
theorem dualCotangentLieEquiv_apply (e : H ≃ₐc[R] L)
    (x : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    dualCotangentLieEquiv e x = dualCotangentMap e.toBialgHom x :=
  dualCotangentEquiv_apply e x

/-- The inverse of `dualCotangentLieEquiv e` is the differential of `e.symm`. -/
@[simp]
theorem dualCotangentLieEquiv_symm_apply (e : H ≃ₐc[R] L)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (dualCotangentLieEquiv e).symm x = dualCotangentMap e.symm.toBialgHom x :=
  dualCotangentEquiv_symm_apply e x

end Base

section ConvLieHom

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type*} [CommRing B] [Algebra R B]

/-- The element of the convolution algebra attached to the tangent vector of a linear map `f` on
the cotangent space is `a ↦ f (da)`, where `da` is the first-order displacement of `a` from the
identity. -/
theorem _root_.LinearMap.toConvLieHom_cotangentLinearEquiv
    (f : Bialgebra.CotangentSpace R H →ₗ[R] B) :
    toConvLieHom (cotangentLinearEquiv f) = toConv (f ∘ₗ Bialgebra.cotangentMap R H) :=
  WithConv.ext <| LinearMap.ext fun a ↦ by simp

end ConvLieHom

section ScalarExtension

variable {B : Type*} [CommRing B] [Algebra R B]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

private theorem tangentScalarExtensionEquiv_bracket_tmul
    (b c : B) (f g : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := B)
        ⁅b ⊗ₜ[R] f, c ⊗ₜ[R] g⁆ =
      ⁅tangentScalarExtensionEquiv (R := R) (A := H) (B := B) (b ⊗ₜ[R] f),
        tangentScalarExtensionEquiv (R := R) (A := H) (B := B) (c ⊗ₜ[R] g)⁆ := by
  simp only [LieAlgebra.ExtendScalars.bracket_tmul,
    tangentScalarExtensionEquiv_tmul, smul_lie, lie_smul, smul_smul]
  rw [mul_comm c b, cotangentLinearEquiv_bracket, mapValue_lie]

/-- The established scalar-extension equivalence preserves the Lie bracket. -/
@[simp]
theorem tangentScalarExtensionEquiv_bracket
    (x y : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := B) ⁅x, y⁆ =
      ⁅tangentScalarExtensionEquiv (R := R) (A := H) (B := B) x,
        tangentScalarExtensionEquiv (R := R) (A := H) (B := B) y⁆ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
      rw [add_lie x₁ x₂ y, map_add, map_add, add_lie, hx₁, hx₂]
  | tmul b f =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
          rw [lie_add (b ⊗ₜ[R] f) y₁ y₂, map_add, map_add, lie_add, hy₁, hy₂]
      | tmul c g => exact tangentScalarExtensionEquiv_bracket_tmul b c f g

/-- Scalar extension of the cotangent-dual Lie algebra is canonically Lie-equivalent to the
coefficient-valued tangent Lie algebra. -/
noncomputable def tangentScalarExtensionLieEquiv :
    LieEquiv B (B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))
      (Derivation R H (Bialgebra.CounitAlgebra R H B)) :=
  { tangentScalarExtensionEquiv (R := R) (A := H) (B := B) with
    map_lie' := fun {x y} => tangentScalarExtensionEquiv_bracket x y }

/-- The scalar-extension Lie equivalence has the existing scalar-extension linear equivalence as
its underlying map. -/
@[simp]
theorem tangentScalarExtensionLieEquiv_apply
    (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionLieEquiv (R := R) (H := H) (B := B) x =
      tangentScalarExtensionEquiv (R := R) (A := H) (B := B) x := by
  -- A bare `rfl` is rejected by the module export checker because it would expose the
  -- implementation of `tangentScalarExtensionLieEquiv`; no generated equation lemma exists.
  change tangentScalarExtensionEquiv (R := R) (A := H) (B := B) x = _
  rfl

/-- The inverse scalar-extension Lie equivalence has the inverse scalar-extension linear
equivalence as its underlying map. -/
@[simp]
theorem tangentScalarExtensionLieEquiv_symm_apply
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (tangentScalarExtensionLieEquiv (R := R) (H := H) (B := B)).symm d =
      (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).symm d := by
  apply (tangentScalarExtensionLieEquiv (R := R) (H := H) (B := B)).symm_apply_eq.mpr
  rw [tangentScalarExtensionLieEquiv_apply,
    (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).apply_symm_apply]

/-- An element of the scalar extension `B ⊗ 𝔤` is `ad`-nilpotent over the base ring exactly when the
corresponding coefficient-valued tangent vector is. -/
@[simp]
theorem isNilpotent_ad_tangentScalarExtensionEquiv_iff
    {x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)} :
    IsNilpotent (LieAlgebra.ad R _ (tangentScalarExtensionEquiv (R := R) (A := H) (B := B) x)) ↔
      IsNilpotent (LieAlgebra.ad R _ x) := by
  rw [← tangentScalarExtensionLieEquiv_apply, ← LieEquiv.restrictScalars_apply (R := R),
    LieEquiv.isNilpotent_ad_apply_iff]

end ScalarExtension

end Bialgebra

end Derivation
