/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.RelativeHopfModuleCat.BaseChange
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Picard

/-!
# Base change of the equivariant Picard group

Let `H` be a commutative bialgebra over `R`, and let `A → A'` be a morphism of commutative
`H`-comodule algebras. Base change of relative Hopf modules is a monoidal functor, so it induces a
homomorphism `EquivariantPic R H A →* EquivariantPic R H A'` of equivariant Picard groups. In
geometric terms, for a Hopf algebra `H`, this is the pullback of linearised invertible sheaves along
the equivariant morphism `Spec A' → Spec A`.

## Main definitions

* `TauCeti.EquivariantPic.baseChange`: the homomorphism induced by base change along `A → A'`.

## Main statements

* `TauCeti.EquivariantPic.toPic_baseChange`: it is compatible with the homomorphism of Picard groups
  when the coaction is forgotten.
* `TauCeti.EquivariantPic.baseChange_ofGroupLike`: it preserves the classes of the twists by
  group-like elements.

## References

* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, third edition, Springer,
  1994, Chapter 1, §3.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open TauCeti.Comodule TauCeti.IsRelativeHopfModule

namespace TauCeti

universe u v w

variable {R : Type u} {H : Type v} {A A' : Type w} [CommSemiring R] [CommSemiring H]
  [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

namespace RelativeHopfModuleCat

variable [HopfAlgebra R H] [ComoduleAlgebra R H A] [ComoduleAlgebra R H A']
  [IsRelativeHopfModule R H A A']

variable (A') in
/-- Base change commutes with the twist by a group-like element: some isomorphism is the identity on
the underlying modules. -/
private theorem nonempty_baseChange_twist_iso (X : RelativeHopfModuleCat.{w} R H A)
    (χ : GroupLike R H) :
    Nonempty ((baseChange A A').obj (twist X χ) ≅ twist ((baseChange A A').obj X) χ) := by
  -- `g` is the identity of `A' ⊗[A] X`, seen as the twist of the base change.
  let g : A' ⊗[A] X ≃ₗ[A'] twist ((baseChange A A').obj X) χ :=
    twistEquiv ((baseChange A A').obj X) χ
  let f : A' ⊗[A] (twist X χ) ≃ₗ[A'] A' ⊗[A] X :=
    LinearEquiv.baseChange A A' _ _ (twistEquiv X χ).symm
  let e : A' ⊗[A] (twist X χ) ≃ₗ[A'] twist ((baseChange A A').obj X) χ := f.trans g
  have he (b : A') (y : X) : e (b ⊗ₜ[A] twistEquiv X χ y) = g (b ⊗ₜ[A] y) :=
    congrArg g <| (LinearEquiv.baseChange_tmul ..).trans <|
      congrArg (b ⊗ₜ[A] ·) ((twistEquiv X χ).symm_apply_apply y)
  have h (z : A' ⊗[A] (twist X χ)) : coact (R := R) (C := H) (e z) =
      (e.toLinearMap.restrictScalars R).rTensor H (baseTensorCoact R H A A' (twist X χ) z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a t =>
      obtain ⟨x, rfl⟩ := (twistEquiv X χ).surjective t
      let t : X ⊗[R] H →ₗ[R] (twist X χ) ⊗[R] H :=
        ((twistEquiv X χ).toLinearMap.restrictScalars R).rTensor H ∘ₗ
          (LinearMap.mulRight R χ.val).lTensor X
      -- Twisting the second factor of a combined coaction twists the combination.
      have key : (g.toLinearMap.restrictScalars R).rTensor H ∘ₗ
            (LinearMap.mulRight R χ.val).lTensor (A' ⊗[A] X) ∘ₗ
              (mapOfCompatibleSMul A R R A' X).rTensor H ∘ₗ tensorCombine =
          (e.toLinearMap.restrictScalars R).rTensor H ∘ₗ
            (mapOfCompatibleSMul A R R A' (twist X χ)).rTensor H ∘ₗ tensorCombine ∘ₗ
              t.lTensor (A' ⊗[R] H) :=
        TensorProduct.ext_fourfold' fun b h y k ↦ by
          simp only [t, he, LinearMap.comp_apply, tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
            LinearMap.lTensor_tmul, mapOfCompatibleSMul_tmul, LinearMap.restrictScalars_apply,
            LinearMap.mulRight_apply, LinearEquiv.coe_toLinearMap, mul_assoc]
      refine (congrArg (coact (R := R) (C := H)) (he a x)).trans ?_
      refine (coact_twistEquiv ((baseChange A A').obj X) χ _).trans ?_
      refine (congrArg (fun z ↦ (g.toLinearMap.restrictScalars R).rTensor H
        ((LinearMap.mulRight R χ.val).lTensor _ z))
          (baseTensorCoact_tmul (R := R) (H := H) (A := A) a x)).trans ?_
      refine (LinearMap.congr_fun key (coact a ⊗ₜ[R] coact x)).trans ?_
      refine congrArg ((e.toLinearMap.restrictScalars R).rTensor H) ?_
      refine Eq.trans ?_
        (baseTensorCoact_tmul (R := R) (H := H) (A := A) a (twistEquiv X χ x)).symm
      exact congrArg (fun z ↦ (mapOfCompatibleSMul A R R A' (twist X χ)).rTensor H
        (tensorCombine (coact (R := R) (C := H) a ⊗ₜ[R] z))) (coact_twistEquiv X χ x).symm
  -- `isoMk` is applied to objects, so that their instances are found.
  have iso (Y Z : RelativeHopfModuleCat.{w} R H A') (d : Y ≃ₗ[A'] Z)
      (hd : ∀ y, coact (R := R) (C := H) (d y) =
        (d.toLinearMap.restrictScalars R).rTensor H (coact y)) : Nonempty (Y ≅ Z) :=
    ⟨isoMk d hd⟩
  exact iso _ _ e h

end RelativeHopfModuleCat

namespace EquivariantPic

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
    (baseChange A A' L).val = toSkeleton ((RelativeHopfModuleCat.baseChange A A').obj X) :=
  (congrArg (Skeleton.monoidHom (RelativeHopfModuleCat.baseChange.{w} A A')) h).trans
    (Skeleton.monoidHom_toSkeleton _ X)

/-- Forgetting the coaction commutes with base change. -/
@[simp]
theorem toPic_baseChange (L : EquivariantPic R H A) :
    toPic (baseChange A A' L) = CommRing.Pic.mapAlgebra A A' (toPic L) := by
  have h : L.val = toSkeleton L.val.out := (Quotient.out_eq _).symm
  have : Module.Invertible A' ((RelativeHopfModuleCat.baseChange A A').obj L.val.out) :=
    inferInstanceAs (Module.Invertible A' (A' ⊗[A] L.val.out))
  rw [toPic_eq _ (val_baseChange_eq h), toPic_eq L h, CommRing.Pic.mapAlgebra_apply,
    CommRing.Pic.mk_eq_mk_iff]
  exact ⟨TensorProduct.AlgebraTensorModule.congr (.refl A' A')
    (CommRing.Pic.mk.linearEquiv A L.val.out).symm⟩

end Bialgebra

section Hopf

variable [HopfAlgebra R H] [ComoduleAlgebra R H A] [ComoduleAlgebra R H A']
  [IsRelativeHopfModule R H A A']

/-- Base change preserves the class of the twist by a group-like element. -/
@[simp]
theorem baseChange_ofGroupLike (χ : GroupLike R H) :
    baseChange A A' (ofGroupLike χ) = ofGroupLike χ := by
  refine Units.ext ?_
  rw [val_baseChange_eq (X := RelativeHopfModuleCat.twist (𝟙_ _) χ)
      (by rw [ofGroupLike_apply, Skeleton.val_unitOfTensorIso]),
    ofGroupLike_apply, Skeleton.val_unitOfTensorIso, toSkeleton_eq_toSkeleton_iff]
  obtain ⟨e⟩ := RelativeHopfModuleCat.nonempty_baseChange_twist_iso A'
    (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ
  exact ⟨e ≪≫
    RelativeHopfModuleCat.twistMapIso (Functor.Monoidal.εIso _).symm χ⟩

end Hopf

end EquivariantPic

end TauCeti
