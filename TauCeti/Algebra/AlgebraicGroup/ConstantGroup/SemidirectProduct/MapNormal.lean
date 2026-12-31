/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.RestrictActing

/-!
# Change of the normal factor in semidirect products with finite constant groups

Let a finite group `Γ` act on affine groups `Spec H` and `Spec H'` over a commutative ring `R` by
`ρ : Γ →* Aut H` and `ρ' : Γ →* Aut H'`, and let `φ : H' ⟶ H` be the coordinate morphism of a
`Γ`-equivariant homomorphism `f : Spec H → Spec H'`. This file constructs the homomorphism
`Spec H ⋊ Γ_R → Spec H' ⋊ Γ_R`, `(n, γ) ↦ (f n, γ)`, on coordinate Hopf algebras. The change of the
acting group is `TauCeti.ConstantGroup.restrictActing`.

## Main definitions

* `TauCeti.ConstantGroup.mapNormal`: the homomorphism `Spec H ⋊ Γ_R → Spec H' ⋊ Γ_R` on coordinate
  Hopf algebras.

## Main results

* `TauCeti.ConstantGroup.mapNormal_id` and `TauCeti.ConstantGroup.mapNormal_comp_mapNormal`:
  functoriality in the normal factor.
* `TauCeti.ConstantGroup.mapNormal_comp_restrictActing`: compatibility with the change of the acting
  group.
* `TauCeti.ConstantGroup.mapNormal_surjective` and `TauCeti.ConstantGroup.mapNormal_injective`: the
  homomorphism is a closed immersion, or has an injective coordinate morphism, if the homomorphism
  of the normal factors has this property.
* `TauCeti.ConstantGroup.mapDomain_mapNormal_semidirectPoint`: the homomorphism on points.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.6 (semidirect products).
-/

public section

open CategoryTheory

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
variable {H H' H'' : _root_.CommHopfAlgCat.{u} R} {ρ : Γ →* Aut H} {ρ' : Γ →* Aut H'}
  {ρ'' : Γ →* Aut H''}

/-- **Change of the normal factor.** The restriction of functions along the homomorphism
`Spec H ⋊ Γ_R → Spec H' ⋊ Γ_R` that is the identity on `Γ_R` and a given equivariant homomorphism
`Spec H → Spec H'`, with coordinate morphism `φ`, on the normal factors. -/
def mapNormal (φ : H' ⟶ H) (h : ∀ γ, (ρ' γ).asIso.hom ≫ φ = φ ≫ (ρ γ).asIso.hom) :
    (action ρ').coordinateHopfAlgebra ⟶ (action ρ).coordinateHopfAlgebra :=
  GrpObj.Action.coordinateMap (action_hom_comp_of_equivariant h)

variable {φ : H' ⟶ H} (h : ∀ γ, (ρ' γ).asIso.hom ≫ φ = φ ≫ (ρ γ).asIso.hom)

/-- A function on `Spec H' ⋊ Γ_R` is a function from `Γ` to `H'`. Its restriction along `mapNormal`
is the composite with `φ`. -/
theorem semidirectProductAlgEquiv_mapNormal (x : (action ρ').coordinateHopfAlgebra) (γ : Γ) :
    semidirectProductAlgEquiv ρ ((mapNormal φ h).hom x) γ =
      φ.hom (semidirectProductAlgEquiv ρ' x γ) := by
  rw [semidirectProductAlgEquiv_apply, semidirectProductAlgEquiv_apply, mapNormal,
    GrpObj.Action.coordinateAlgEquiv_coordinateMap]
  exact tensorCoordinateRingAlgEquiv_map_algHom R (φ.hom : H' →ₐ[R] H)
    ((action ρ').coordinateAlgEquiv x) γ

/-- The homomorphism `mapNormal` restricts to the given homomorphism of the normal factors. -/
@[reassoc (attr := simp)]
theorem mapNormal_comp_coordinateInl :
    mapNormal φ h ≫ (action ρ).coordinateInl = (action ρ').coordinateInl ≫ φ := by
  rw [mapNormal, GrpObj.Action.coordinateMap_comp_coordinateInl]

/-- The homomorphism `mapNormal` is the identity on the acting group. -/
@[reassoc (attr := simp)]
theorem mapNormal_comp_coordinateInr :
    mapNormal φ h ≫ (action ρ).coordinateInr = (action ρ').coordinateInr := by
  rw [mapNormal, GrpObj.Action.coordinateMap_comp_coordinateInr, Category.comp_id]

/-- The homomorphism `mapNormal` commutes with the projections to the acting group. -/
@[reassoc (attr := simp)]
theorem coordinateRightHom_comp_mapNormal :
    (action ρ').coordinateRightHom ≫ mapNormal φ h = (action ρ).coordinateRightHom := by
  rw [mapNormal, GrpObj.Action.coordinateRightHom_comp_coordinateMap, Category.id_comp]

/-- The identity of the normal factor induces the identity. -/
@[simp]
theorem mapNormal_id :
    mapNormal (𝟙 H) (fun _ ↦ by simp) = 𝟙 (action ρ).coordinateHopfAlgebra := by
  rw [mapNormal, GrpObj.Action.coordinateMap_id]

/-- Changes of the normal factor compose. -/
@[reassoc (attr := simp)]
theorem mapNormal_comp_mapNormal {φ' : H'' ⟶ H'}
    (h' : ∀ γ, (ρ'' γ).asIso.hom ≫ φ' = φ' ≫ (ρ' γ).asIso.hom) :
    mapNormal φ' h' ≫ mapNormal φ h =
      mapNormal (φ' ≫ φ) (fun γ ↦ by rw [reassoc_of% (h' γ), h γ, Category.assoc]) := by
  ext x
  apply (semidirectProductAlgEquiv ρ).injective
  funext γ
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  simp only [semidirectProductAlgEquiv_mapNormal]
  simp

/-- The change of the normal factor commutes with the change of the acting group. -/
@[reassoc]
theorem mapNormal_comp_restrictActing {Δ : Type u} [Finite Δ] [Group Δ] (j : Δ →* Γ) :
    mapNormal φ h ≫ restrictActing ρ j =
      restrictActing ρ' j ≫ mapNormal (ρ := ρ.comp j) (ρ' := ρ'.comp j) φ fun δ ↦ h (j δ) := by
  ext x
  apply (semidirectProductAlgEquiv (ρ.comp j)).injective
  funext δ
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  rw [semidirectProductAlgEquiv_restrictActing, semidirectProductAlgEquiv_mapNormal,
    semidirectProductAlgEquiv_mapNormal, semidirectProductAlgEquiv_restrictActing]

/-- If `Spec H → Spec H'` is a closed immersion, then so is `Spec H ⋊ Γ_R → Spec H' ⋊ Γ_R`. -/
theorem mapNormal_surjective (hφ : Function.Surjective φ.hom) :
    Function.Surjective (mapNormal φ h).hom := fun y ↦ by
  choose g hg using fun γ ↦ hφ (semidirectProductAlgEquiv ρ y γ)
  refine ⟨(semidirectProductAlgEquiv ρ').symm g, (semidirectProductAlgEquiv ρ).injective ?_⟩
  ext γ
  rw [semidirectProductAlgEquiv_mapNormal, AlgEquiv.apply_symm_apply, hg]

/-- If the coordinate morphism of `Spec H → Spec H'` is injective, then so is that of
`Spec H ⋊ Γ_R → Spec H' ⋊ Γ_R`. -/
theorem mapNormal_injective (hφ : Function.Injective φ.hom) :
    Function.Injective (mapNormal φ h).hom := fun x y hxy ↦ by
  apply (semidirectProductAlgEquiv ρ').injective
  ext γ
  apply hφ
  rw [← semidirectProductAlgEquiv_mapNormal h, hxy, semidirectProductAlgEquiv_mapNormal]

/-- On points, `mapNormal` is the homomorphism `(n, γ) ↦ (f n, γ)`, where `f` is the homomorphism
of the normal factors. -/
theorem mapDomain_mapNormal_semidirectPoint {A : Type u} [CommRing A] [Algebra R A]
    (n : WithConv (H →ₐ[R] A)) (γ : Γ) :
    BialgHom.mapDomain (mapNormal φ h).hom (semidirectPoint ρ A ⟨n, γ⟩) =
      semidirectPoint ρ' A ⟨BialgHom.mapDomain φ.hom n, γ⟩ := by
  ext x
  rw [BialgHom.mapDomain_apply_apply, ofConv_semidirectPoint_apply, ofConv_semidirectPoint_apply,
    semidirectProductAlgEquiv_mapNormal, BialgHom.mapDomain_apply_apply]

end

end TauCeti.ConstantGroup
