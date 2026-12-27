/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.RelativeHopfModuleCat.BaseChange
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Picard.Basic

/-!
# Base change of the equivariant Picard group

Let `H` be a commutative bialgebra over `R`, and let `A → A'` be a morphism of commutative
`H`-comodule algebras. Base change of relative Hopf modules is a monoidal functor, so it induces a
homomorphism `EquivariantPic R H A →* EquivariantPic R H A'` of equivariant Picard groups. In
geometric terms, for a Hopf algebra `H`, this is the pullback of linearised invertible sheaves along
the equivariant morphism `Spec A' → Spec A`.

## Main definitions

* `TauCeti.EquivariantPic.baseChange`: the homomorphism induced by base change along `A → A'`.

* `TauCeti.RelativeHopfModuleCat.baseChangeTwistIso`: base change commutes with the twist by a
  group-like element.

## Main statements

* `TauCeti.EquivariantPic.baseChange_self`, `TauCeti.EquivariantPic.baseChange_comp_baseChange`:
  the identity and composition laws.
* `TauCeti.EquivariantPic.toPic_baseChange`: it is compatible with the homomorphism of Picard groups
  when the coaction is forgotten.
* `GroupLike.baseChange_ofGroupLike`: it preserves the classes of the twists by
  group-like elements.

## References

* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, third edition, Springer,
  1994, Chapter 1, §3.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open TauCeti.Comodule TauCeti.IsRelativeHopfModule

namespace TauCeti

universe u v w t t'

namespace RelativeHopfModuleCat

variable {R : Type u} {H : Type v} {A : Type t} (A' : Type t') [CommSemiring R] [CommSemiring H]
  [Bialgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [Ring A'] [Algebra R A']
  [ComoduleAlgebra R H A'] [Algebra A A'] [IsScalarTower R A A'] [IsRelativeHopfModule R H A A']
  (X : RelativeHopfModuleCat.{w} R H A) (χ : GroupLike R H)

/-- The identity of `A' ⊗[A] X`, as an equivalence to the twist of the base change. -/
private noncomputable def twistBaseChangeEquiv :
    A' ⊗[A] X ≃ₗ[A'] twist ((baseChange A A').obj X) χ :=
  -- The underlying module of `(baseChange A A').obj X` is `A' ⊗[A] X`; see `baseChange_obj`.
  twistEquiv ((baseChange A A').obj X) χ

/-- The identity of `A' ⊗[A] X`, as an equivalence from the base change of the twist to the twist of
the base change. -/
private noncomputable def baseChangeTwistEquiv :
    A' ⊗[A] (twist X χ) ≃ₗ[A'] twist ((baseChange A A').obj X) χ :=
  (LinearEquiv.baseChange A A' _ _ (twistEquiv X χ).symm).trans (twistBaseChangeEquiv A' X χ)

private theorem baseChangeTwistEquiv_tmul (a : A') (x : X) :
    baseChangeTwistEquiv A' X χ (a ⊗ₜ[A] twistEquiv X χ x) =
      twistBaseChangeEquiv A' X χ (a ⊗ₜ[A] x) :=
  congrArg (twistBaseChangeEquiv A' X χ) <| (LinearEquiv.baseChange_tmul ..).trans <|
    congrArg (a ⊗ₜ[A] ·) ((twistEquiv X χ).symm_apply_apply x)

/-- Twisting the second factor of a combined coaction twists the combination. -/
private theorem rTensor_comp_tensorCombine_twist :
    ((twistBaseChangeEquiv A' X χ).toLinearMap.restrictScalars R).rTensor H ∘ₗ
        (LinearMap.mulRight R χ.val).lTensor (A' ⊗[A] X) ∘ₗ
          (mapOfCompatibleSMul A R R A' X).rTensor H ∘ₗ tensorCombine =
      ((baseChangeTwistEquiv A' X χ).toLinearMap.restrictScalars R).rTensor H ∘ₗ
        (mapOfCompatibleSMul A R R A' (twist X χ)).rTensor H ∘ₗ tensorCombine ∘ₗ
          (((twistEquiv X χ).toLinearMap.restrictScalars R).rTensor H ∘ₗ
            (LinearMap.mulRight R χ.val).lTensor X).lTensor (A' ⊗[R] H) :=
  TensorProduct.ext_fourfold' fun a h x k ↦ by
    simp only [baseChangeTwistEquiv_tmul, LinearMap.comp_apply, tensorCombine_tmul_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, mapOfCompatibleSMul_tmul,
      LinearMap.restrictScalars_apply, LinearMap.mulRight_apply, LinearEquiv.coe_toLinearMap,
      mul_assoc]

private theorem coact_baseChangeTwistEquiv (z : A' ⊗[A] (twist X χ)) :
    coact (R := R) (C := H) (baseChangeTwistEquiv A' X χ z) =
      ((baseChangeTwistEquiv A' X χ).toLinearMap.restrictScalars R).rTensor H
        (baseTensorCoact R H A A' (twist X χ) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    obtain ⟨x, rfl⟩ := (twistEquiv X χ).surjective t
    -- The coaction on `(baseChange A A').obj X` is `baseTensorCoact`; see `baseChange_obj_coact`.
    have h : coact (R := R) (C := H) (twistBaseChangeEquiv A' X χ (a ⊗ₜ[A] x)) =
        ((twistBaseChangeEquiv A' X χ).toLinearMap.restrictScalars R).rTensor H
          ((LinearMap.mulRight R χ.val).lTensor (A' ⊗[A] X)
            (baseTensorCoact R H A A' X (a ⊗ₜ[A] x))) :=
      coact_twistEquiv ((baseChange A A').obj X) χ _
    rw [baseChangeTwistEquiv_tmul, h, baseTensorCoact_tmul, baseTensorCoact_tmul, coact_twistEquiv]
    exact LinearMap.congr_fun (rTensor_comp_tensorCombine_twist A' X χ) (coact a ⊗ₜ[R] coact x)

/-- **Base change commutes with the twist by a group-like element.** The isomorphism is the identity
of `A' ⊗[A] X` on the underlying modules; see `baseChangeTwistIso_hom_hom_tmul`. -/
noncomputable def baseChangeTwistIso :
    (baseChange A A').obj (twist X χ) ≅ twist ((baseChange A A').obj X) χ :=
  -- The coaction on `(baseChange A A').obj (twist X χ)` is `baseTensorCoact`; see
  -- `baseChange_obj_coact`.
  (baseChangeTwistEquiv A' X χ).toRelativeHopfModuleCatIso
    (X := (baseChange A A').obj (twist X χ))
    (coact_baseChangeTwistEquiv A' X χ)

/-- The isomorphism `baseChangeTwistIso` on pure tensors. -/
@[simp↓]
theorem baseChangeTwistIso_hom_hom_tmul (a : A') (x : X) :
    (baseChangeTwistIso A' X χ).hom.hom (no_index (a ⊗ₜ[A] twistEquiv X χ x)) =
      twistEquiv ((baseChange A A').obj X) χ (a ⊗ₜ[A] x) :=
  (LinearEquiv.toRelativeHopfModuleCatIso_hom_hom_apply ..).trans
    (baseChangeTwistEquiv_tmul A' X χ a x)

end RelativeHopfModuleCat

namespace EquivariantPic

variable {R : Type u} {H : Type v} {A A' : Type w} [CommSemiring R] [CommSemiring H]
  [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

section Bialgebra

variable [Bialgebra R H] [ComoduleAlgebra R H A] [ComoduleAlgebra R H A']
  [IsRelativeHopfModule R H A A']

variable (A A') in
/-- The homomorphism of equivariant Picard groups induced by base change along `A → A'`. -/
noncomputable def baseChange : EquivariantPic R H A →* EquivariantPic R H A' :=
  Units.map (Skeleton.monoidHom (RelativeHopfModuleCat.baseChange.{w} A A'))

/-- The base change of the class of `X` is the class of the base change of `X`. -/
theorem val_baseChange_eq {L : EquivariantPic R H A} {X : RelativeHopfModuleCat.{w} R H A}
    (h : L.val = toSkeleton X) :
    (baseChange A A' L).val = toSkeleton ((RelativeHopfModuleCat.baseChange A A').obj X) := by
  rw [baseChange, Units.coe_map, h]
  exact Skeleton.monoidHom_toSkeleton _ X

/-- The base change of the class given by `e : X ⊗ Y ≅ 𝟙_` is the class given by the base change
of `e`. -/
@[simp]
theorem _root_.CategoryTheory.Iso.baseChange_unitOfTensorIso {X Y : RelativeHopfModuleCat.{w} R H A}
    (e : X ⊗ Y ≅ 𝟙_ _) :
    baseChange A A' (Skeleton.unitOfTensorIso e) = Skeleton.unitOfTensorIso
      (Functor.Monoidal.μIso (RelativeHopfModuleCat.baseChange.{w} A A') X Y ≪≫
        (RelativeHopfModuleCat.baseChange.{w} A A').mapIso e ≪≫
          (Functor.Monoidal.εIso (RelativeHopfModuleCat.baseChange.{w} A A')).symm) :=
  Skeleton.map_monoidHom_unitOfTensorIso _ e

variable (R H A) in
/-- Base change along the identity of `A` is the identity. -/
@[simp]
theorem baseChange_self : baseChange (R := R) (H := H) A A = .id _ := by
  ext1 L
  obtain ⟨X, Y, e, rfl⟩ := Skeleton.exists_unitOfTensorIso_eq L
  rw [e.baseChange_unitOfTensorIso, MonoidHom.id_apply,
    Skeleton.unitOfTensorIso_eq_unitOfTensorIso_iff]
  exact ⟨(RelativeHopfModuleCat.baseChangeId.{w} A).app X⟩

section Comp

variable (A'' : Type w) [CommRing A''] [Algebra R A''] [ComoduleAlgebra R H A''] [Algebra A A'']
  [Algebra A' A''] [IsScalarTower R A' A''] [IsScalarTower A A' A'']
  [IsRelativeHopfModule R H A' A'']

/-- Base change along `A → A'` and then along `A' → A''` is base change along `A → A''`. The
compatibility of `A → A''` with the scalars and with the coactions follows from that of the two
maps. -/
@[simp]
theorem baseChange_baseChange (L : EquivariantPic R H A) :
    haveI := IsScalarTower.to₁₂₄ R A A' A''
    haveI : IsRelativeHopfModule R H A A'' := isRelativeHopfModule_restrictScalars R H A A'' A'
    baseChange A' A'' (baseChange A A' L) = baseChange A A'' L := by
  have := IsScalarTower.to₁₂₄ R A A' A''
  have : IsRelativeHopfModule R H A A'' := isRelativeHopfModule_restrictScalars R H A A'' A'
  obtain ⟨X, Y, e, rfl⟩ := Skeleton.exists_unitOfTensorIso_eq L
  rw [e.baseChange_unitOfTensorIso, Iso.baseChange_unitOfTensorIso,
    e.baseChange_unitOfTensorIso,
    Skeleton.unitOfTensorIso_eq_unitOfTensorIso_iff]
  exact ⟨(RelativeHopfModuleCat.baseChangeComp.{w} A A' A'').app X⟩

variable (R H A A') in
/-- The composition law of base change, as an equality of homomorphisms. -/
theorem baseChange_comp_baseChange :
    haveI := IsScalarTower.to₁₂₄ R A A' A''
    haveI : IsRelativeHopfModule R H A A'' := isRelativeHopfModule_restrictScalars R H A A'' A'
    (baseChange (R := R) (H := H) A' A'').comp (baseChange A A') = baseChange A A'' :=
  MonoidHom.ext fun L ↦ baseChange_baseChange A'' L

end Comp

/-- Forgetting the coaction commutes with base change. -/
@[simp]
theorem toPic_baseChange (L : EquivariantPic R H A) :
    toPic (baseChange A A' L) = CommRing.Pic.mapAlgebra A A' (toPic L) := by
  have h : L.val = toSkeleton L.val.out := (Quotient.out_eq _).symm
  have : Module.Invertible A' ((RelativeHopfModuleCat.baseChange A A').obj L.val.out) :=
    -- The underlying module of the base change is `A' ⊗[A] L.val.out`; see `baseChange_obj`.
    inferInstanceAs (Module.Invertible A' (A' ⊗[A] L.val.out))
  rw [toPic_eq _ (val_baseChange_eq h), toPic_eq L h, CommRing.Pic.mapAlgebra_apply,
    CommRing.Pic.mk_eq_mk_iff]
  -- Here too, the module on the left-hand side is `A' ⊗[A] L.val.out`.
  exact ⟨TensorProduct.AlgebraTensorModule.congr (.refl A' A')
    (CommRing.Pic.mk.linearEquiv A L.val.out).symm⟩

end Bialgebra

section Hopf

variable [HopfAlgebra R H] [ComoduleAlgebra R H A] [ComoduleAlgebra R H A']
  [IsRelativeHopfModule R H A A']

/-- Base change preserves the class of the twist by a group-like element. -/
@[simp]
theorem _root_.GroupLike.baseChange_ofGroupLike (χ : GroupLike R H) :
    baseChange A A' (ofGroupLike χ) = ofGroupLike χ := by
  rw [ofGroupLike_apply, Iso.baseChange_unitOfTensorIso, ofGroupLike_apply,
    Skeleton.unitOfTensorIso_eq_unitOfTensorIso_iff]
  exact ⟨RelativeHopfModuleCat.baseChangeTwistIso A' (𝟙_ _) χ ≪≫
    RelativeHopfModuleCat.twistMapIso (Functor.Monoidal.εIso _).symm χ⟩

end Hopf

end EquivariantPic

end TauCeti
