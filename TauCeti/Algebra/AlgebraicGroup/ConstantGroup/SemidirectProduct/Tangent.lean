/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation

/-!
# The adjoint action of a semidirect product with a finite constant group

Let a finite group `Γ` act on an affine group `G = Spec H` over a commutative ring `R` by
`ρ : Γ →* Aut H`. The constant group `Γ_R` is étale, so the affine group `G ⋊ Γ_R` has the same Lie
algebra `𝔤` as its normal factor `G` (`TauCeti.ConstantGroup.semidirectLieEquiv`). This file
identifies the adjoint action of `G ⋊ Γ_R` on it: the point given by a pair `(g, γ)` in `G(A) ⋊ Γ`
acts on `A ⊗ 𝔤` as `z ↦ Ad(g) (γ • z)`, which is the representation
`TauCeti.CommHopfAlgCat.semidirectAdjoint`.

## Main definitions

* `TauCeti.ConstantGroup.semidirectLieEquiv`: the isomorphism from `A ⊗ 𝔤` to the Lie algebra of
  `G ⋊ Γ_R` with values in `A`.
* `TauCeti.ConstantGroup.semidirectCotangentDualLieEquiv`: the same for `A = R`, with the Lie
  algebra of `G ⋊ Γ_R` as the dual of its cotangent space.

## Main results

* `TauCeti.ConstantGroup.adDerivation_semidirectPoint_semidirectLieEquiv`: the adjoint
  action of the points of `G ⋊ Γ_R` is `TauCeti.CommHopfAlgCat.semidirectAdjoint`. The cases of the
  two factors are `TauCeti.ConstantGroup.adDerivation_semidirectPoint_inl_semidirectLieEquiv` and
  `TauCeti.ConstantGroup.adDerivation_semidirectPoint_inr_semidirectLieEquiv`.
* `TauCeti.ConstantGroup.finite_cotangentSpace_coordinateHopfAlgebra`: over a field, the cotangent
  space of `G ⋊ Γ_R` is finite-dimensional if that of `G` is.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §2.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat SemidirectProduct

universe u

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
  {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H)

attribute [local instance] Derivation.adjointComodule

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {A : Type u} [CommRing A] [Algebra R A]

variable (A) in
/-- **The Lie algebra of a semidirect product with a finite constant group** is the Lie algebra of
the normal factor: the differential of the inclusion of `Spec H` in `Spec H ⋊ Γ_R` is an
isomorphism. -/
noncomputable def semidirectLieEquiv :
    A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ⁅A⁆
      Derivation R (action ρ).coordinateHopfAlgebra
        (Bialgebra.CounitAlgebra R (action ρ).coordinateHopfAlgebra A) :=
  Derivation.tangentScalarExtensionLieEquiv.trans <|
    LieEquiv.ofBijective (derivationCompLieHom (B := A) (action ρ).coordinateInl.hom) <| by
      rw [funext (derivationCompLieHom_apply (B := A) _)]
      exact (action ρ).derivationComp_coordinateInl_bijective A

/-- The isomorphism `semidirectLieEquiv` is the differential of the inclusion of the normal
factor. -/
theorem semidirectLieEquiv_apply (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    semidirectLieEquiv ρ A z = derivationComp (action ρ).coordinateInl.hom
      (Derivation.tangentScalarExtensionEquiv z) := by
  rw [semidirectLieEquiv, LieEquiv.trans_apply, LieEquiv.ofBijective_apply,
    derivationCompLieHom_apply, Derivation.tangentScalarExtensionLieEquiv_apply]

/-- **The adjoint action of the normal factor.** A point `g` of `Spec H` acts on the Lie algebra of
`Spec H ⋊ Γ_R` as `Ad(g)`. -/
theorem adDerivation_semidirectPoint_inl_semidirectLieEquiv (g : WithConv (H →ₐ[R] A))
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R _ A).symm
        (semidirectPoint ρ A (inl g))) (semidirectLieEquiv ρ A z) =
      semidirectLieEquiv ρ A
        (Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv z) := by
  rw [semidirectLieEquiv_apply, semidirectLieEquiv_apply, semidirectPoint_inl,
    ← Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply, ← derivationComp_adDerivation,
    Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv]

/-- **The adjoint action of the acting factor.** The point of `Spec H ⋊ Γ_R` given by an element `γ`
of `Γ` acts on the Lie algebra through the action of `γ` on the Lie algebra of `Spec H`. -/
theorem adDerivation_semidirectPoint_inr_semidirectLieEquiv (γ : Γ)
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R _ A).symm
        (semidirectPoint ρ A (inr γ))) (semidirectLieEquiv ρ A z) =
      semidirectLieEquiv ρ A ((tangentAction ρ γ).baseChange A z) := by
  -- The point is defined over `R`, so conjugation by it is an automorphism of the coordinate
  -- algebra.
  have h : (Bialgebra.CounitAlgebra.pointsMulEquiv R _ A).symm (semidirectPoint ρ A (inr γ)) =
      AlgHom.mapValue (Algebra.ofId R _) (semidirectPoint ρ R (inr γ)) := by
    rw [MulEquiv.symm_apply_eq, Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
      AlgHom.mapValue_mapValue_ofId, mapValue_semidirectPoint_inr]
  rw [semidirectLieEquiv_apply, semidirectLieEquiv_apply, h,
    ← derivationComp_pointConjugationBialgEquiv, ← LinearMap.comp_apply, ← derivationComp_comp,
    coordinateInl_comp_pointConjugationBialgEquiv, derivationComp_comp, LinearMap.comp_apply,
    tangentAction_apply, LinearMap.baseChange_eq_lTensor,
    Derivation.tangentScalarExtensionEquiv_lTensor_dualCotangentMap]

/-- **The adjoint action of a semidirect product.** The point of `Spec H ⋊ Γ_R` with components `g`
and `γ` acts on the Lie algebra as `z ↦ Ad(g) (γ • z)`. -/
theorem adDerivation_semidirectPoint_semidirectLieEquiv
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ)
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R _ A).symm
        (semidirectPoint ρ A x)) (semidirectLieEquiv ρ A z) =
      semidirectLieEquiv ρ A (semidirectAdjoint ρ A x z) := by
  rw [semidirectAdjoint_apply, ← adDerivation_semidirectPoint_inl_semidirectLieEquiv,
    ← adDerivation_semidirectPoint_inr_semidirectLieEquiv]
  simp only [← Derivation.adRepresentation_apply]
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul, inl_left_mul_inr_right]

/-- The Lie algebra of `Spec H ⋊ Γ_R`, as the dual of the cotangent space, is that of `Spec H`. This
is `semidirectLieEquiv` for `A = R`, read on cotangent spaces. -/
noncomputable def semidirectCotangentDualLieEquiv :
    R ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ⁅R⁆
      Module.Dual R (Bialgebra.CotangentSpace R (action ρ).coordinateHopfAlgebra) :=
  (semidirectLieEquiv ρ R).trans Derivation.cotangentDualLieEquiv.symm

/-- The isomorphism `semidirectCotangentDualLieEquiv` in terms of `semidirectLieEquiv`. -/
theorem semidirectCotangentDualLieEquiv_apply
    (z : R ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    semidirectCotangentDualLieEquiv ρ z =
      Derivation.cotangentDualLieEquiv.symm (semidirectLieEquiv ρ R z) :=
  LieEquiv.trans_apply _ _ z

/-- Over a field, the cotangent space of `Spec H ⋊ Γ_k` is finite-dimensional if that of `Spec H`
is. Finite type is not needed. -/
instance finite_cotangentSpace_coordinateHopfAlgebra {k : Type u} [Field k]
    {H : _root_.CommHopfAlgCat.{u} k} [Module.Finite k (Bialgebra.CotangentSpace k H)]
    (ρ : Γ →* Aut H) :
    Module.Finite k (Bialgebra.CotangentSpace k (action ρ).coordinateHopfAlgebra) :=
  (Module.finite_dual_iff k).mp <| .equiv (semidirectCotangentDualLieEquiv ρ).toLinearEquiv

end TauCeti.ConstantGroup
