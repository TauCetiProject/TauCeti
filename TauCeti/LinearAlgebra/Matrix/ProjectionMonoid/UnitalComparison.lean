/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Prod
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic

/-!
# `K₀` through the unitization agrees with `K₀` of a unital algebra

Let `A` be a unital star algebra over a commutative star ring `R`. Following
`TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization`, `K₀(A)` denotes the `K₀`-group of `A`
defined through the forced unitization `A⁺`, the kernel `TauCeti.UnitizationKZero R A` of
`K₀(ε) : K₀(A⁺) → K₀(R)`, where `K₀(A⁺)` and `K₀(R)` are projection `K₀`-groups. Write `K₀ᵖ(A)`
for the projection `K₀`-group `TauCeti.ProjectionKZero A` of `A` itself; this file shows that the
two agree.

The forced unitization splits as `A⁺ ≃⋆ₐ[R] A × R`, `(r, a) ↦ (r • 1 + a, r)`
(`Unitization.prodStarAlgEquiv`), and the augmentation `ε : A⁺ → R` becomes the second projection.
Combined with `K₀` of a product (`TauCeti.ProjectionKZero.prodEquiv`) this gives
`K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)` (`TauCeti.UnitizationKZero.unitalProdEquiv`), under which `K₀(ε)` is the
second projection (`TauCeti.UnitizationKZero.unitalProdEquiv_apply_snd`). So its kernel `K₀(A)` is
`K₀ᵖ(A)` (`TauCeti.UnitizationKZero.unitalEquiv`). This differs from the split decomposition
`TauCeti.UnitizationKZero.prodEquiv : K₀(A⁺) ≃+ K₀(A) × K₀(R)`, which exists for every `A` and
whose first factor is the kernel `K₀(A)` itself rather than `K₀ᵖ(A)`.

## Main definitions

* `TauCeti.UnitizationKZero.unitalProdEquiv`: `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)` for unital `A`.
* `TauCeti.UnitizationKZero.unitalEquiv`: `K₀(A) ≃+ K₀ᵖ(A)` for unital `A`, induced by
  `A⁺ → A`, `(r, a) ↦ r • 1 + a` (`TauCeti.UnitizationKZero.unitalEquiv_apply_eq_map`).
* `TauCeti.UnitizationKZero.ofProjectionKZero`: the homomorphism `K₀ᵖ(A) →+ K₀(A)` induced by
  `A → A⁺`, defined for every `A` and natural in `A`
  (`TauCeti.UnitizationKZero.map_ofProjectionKZero`). For a unital star ring `A` it is inverse to
  `TauCeti.UnitizationKZero.unitalEquiv` (`TauCeti.UnitizationKZero.unitalEquiv_ofProjectionKZero`,
  `TauCeti.UnitizationKZero.ofProjectionKZero_unitalEquiv`,
  `TauCeti.UnitizationKZero.ofProjectionKZero_bijective`).

## Main statements

* `TauCeti.UnitizationKZero.map_eq_map_iff`: for unital `A`, star homomorphisms `A → B` agree on
  `K₀` exactly when their composites with `B → B⁺` agree on `K₀ᵖ`.
* `TauCeti.UnitizationKZero.map_inr`: the homomorphism `K₀(A) → K₀(A⁺)` induced by the inclusion is
  the inclusion of `K₀(A)` in `K₀ᵖ(A⁺)`, up to the identification `K₀ᵖ(A⁺) ≃ K₀(A⁺)`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Definition 5.5.1 and Proposition 5.4.1.
-/

public section

namespace TauCeti

namespace UnitizationKZero

open ProjectionMonoid

section Unital

variable (R A : Type*) [CommSemiring R] [StarRing R] [Ring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- For a unital star algebra `A`, `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)`, where `K₀ᵖ(A)` is the projection
`K₀`-group `TauCeti.ProjectionKZero A`, induced by the splitting `A⁺ ≃⋆ₐ[R] A × R` and `K₀` of a
product. Unlike `TauCeti.UnitizationKZero.prodEquiv`, the first factor is the projection
`K₀`-group of `A`, not the kernel of `K₀(ε)`. -/
noncomputable def unitalProdEquiv :
    ProjectionKZero (Unitization R A) ≃+ ProjectionKZero A × ProjectionKZero R :=
  (ProjectionKZero.mapEquiv (Unitization.prodStarAlgEquiv R A).toStarRingEquiv).trans
    (ProjectionKZero.prodEquiv A R)

/-- `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)` is `K₀` of the splitting followed by `K₀` of the product. -/
theorem unitalProdEquiv_apply (x : ProjectionKZero (Unitization R A)) :
    unitalProdEquiv R A x = ProjectionKZero.prodEquiv A R
      (ProjectionKZero.map (Unitization.prodStarAlgEquiv R A).toStarRingEquiv x) := by
  rw [unitalProdEquiv, AddEquiv.trans_apply, ProjectionKZero.mapEquiv_apply]

/-- The inverse of `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)` is the inverse of `K₀` of the product followed by
`K₀` of the inverse splitting. -/
theorem unitalProdEquiv_symm_apply (y : ProjectionKZero A × ProjectionKZero R) :
    (unitalProdEquiv R A).symm y =
      ProjectionKZero.map (Unitization.prodStarAlgEquiv R A).toStarRingEquiv.symm
        ((ProjectionKZero.prodEquiv A R).symm y) := by
  rw [unitalProdEquiv, AddEquiv.symm_trans_apply, ProjectionKZero.mapEquiv_symm_apply]

/-- Under `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)`, the homomorphism `K₀(ε)` induced by the augmentation is the
second projection. -/
@[simp]
theorem unitalProdEquiv_apply_snd (x : ProjectionKZero (Unitization R A)) :
    (unitalProdEquiv R A x).2 = augmentation R A x := by
  have h : (NonUnitalStarRingHom.snd A R).comp
      (Unitization.prodStarAlgEquiv R A).toStarRingEquiv =
      NonUnitalStarRingHom.ofClass (Unitization.fstStarAlgHom R A) :=
    NonUnitalStarRingHom.ext fun y ↦ (NonUnitalStarRingHom.snd_apply _).trans <|
      (congrArg Prod.snd (Unitization.prodStarAlgEquiv_apply R A y)).trans
        (Unitization.fstStarAlgHom_apply R A y).symm
  rw [augmentation_def, ← h, ProjectionKZero.map_comp, unitalProdEquiv_apply,
    ProjectionKZero.prodEquiv_apply, AddMonoidHom.comp_apply]

/-- **The `K₀`-group of a unital algebra through the unitization**: for unital `A`, the kernel
`K₀(A)` of `K₀(ε) : K₀(A⁺) → K₀(R)` is isomorphic to the projection `K₀`-group `K₀ᵖ(A)`, by the
first component of `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)`. -/
noncomputable def unitalEquiv : UnitizationKZero R A ≃+ ProjectionKZero A where
  toFun x := (unitalProdEquiv R A x).1
  invFun a := ⟨(unitalProdEquiv R A).symm (a, 0), by
    rw [mem_iff, ← unitalProdEquiv_apply_snd, AddEquiv.apply_symm_apply]⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    rw [mem_iff, ← unitalProdEquiv_apply_snd] at hx
    exact Subtype.ext ((unitalProdEquiv R A).symm_apply_eq.2 (Prod.ext rfl hx.symm))
  right_inv a := by simp
  map_add' x y := by simp

/-- The isomorphism `K₀(A) ≃+ K₀ᵖ(A)` is the first component of `K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)`. -/
@[simp]
theorem unitalEquiv_apply (x : UnitizationKZero R A) :
    unitalEquiv R A x = (unitalProdEquiv R A x).1 :=
  (rfl)

/-- The isomorphism `K₀(A) ≃+ K₀ᵖ(A)` is induced by the star homomorphism `A⁺ → A`,
`(r, a) ↦ r • 1 + a`, the unital lift `Unitization.starLift` of the identity of `A`. -/
theorem unitalEquiv_apply_eq_map (x : UnitizationKZero R A) :
    unitalEquiv R A x = ProjectionKZero.map
      (NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarAlgHom.id R A))) x := by
  have h : (NonUnitalStarRingHom.fst A R).comp
      (Unitization.prodStarAlgEquiv R A).toStarRingEquiv =
      NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarAlgHom.id R A)) :=
    NonUnitalStarRingHom.ext fun y ↦ (NonUnitalStarRingHom.fst_apply _).trans <|
      (congrArg Prod.fst (Unitization.prodStarAlgEquiv_apply R A y)).trans (by simp)
  rw [← h, ProjectionKZero.map_comp, unitalEquiv_apply, unitalProdEquiv_apply,
    ProjectionKZero.prodEquiv_apply, AddMonoidHom.comp_apply]

/-- The inverse of `K₀(A) ≃+ K₀ᵖ(A)` sends `a` to the preimage of `(a, 0)` under
`K₀(A⁺) ≃+ K₀ᵖ(A) × K₀(R)`. -/
@[simp]
theorem coe_unitalEquiv_symm_apply (a : ProjectionKZero A) :
    ((unitalEquiv R A).symm a : ProjectionKZero (Unitization R A)) =
      (unitalProdEquiv R A).symm (a, 0) :=
  (rfl)

end Unital

section OfProjectionKZero

variable {R A B : Type*} [CommSemiring R] [StarRing R]
  [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [StarModule R A] [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] [StarModule R B]

variable (R A) in
/-- The homomorphism from the projection `K₀`-group of `A`, the Grothendieck group of the classes
of matrix projections over `A` itself, to `K₀(A)`, induced by the inclusion `A → A⁺`. For a unital
star ring `A` it is an isomorphism (`TauCeti.UnitizationKZero.ofProjectionKZero_bijective`). -/
noncomputable def ofProjectionKZero : ProjectionKZero A →+ UnitizationKZero R A :=
  (ProjectionKZero.map
    (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A))).codRestrict _
    fun x ↦ by
      rw [mem_iff, augmentation_def, ProjectionKZero.map_map,
        ProjectionKZero.map_eq_zero_of_forall_eq_zero, zero_apply]
      intro a
      simp

@[simp]
theorem coe_ofProjectionKZero (x : ProjectionKZero A) :
    (ofProjectionKZero R A x : ProjectionKZero (Unitization R A)) =
      ProjectionKZero.map
        (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A)) x :=
  (rfl)

/-- `TauCeti.UnitizationKZero.ofProjectionKZero` is natural for star homomorphisms, unital or
not. -/
@[simp]
theorem map_ofProjectionKZero (φ : A →⋆ₙₐ[R] B) (x : ProjectionKZero A) :
    map φ (ofProjectionKZero R A x) =
      ofProjectionKZero R B (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ) x) := by
  refine Subtype.ext ?_
  rw [coe_map, coe_ofProjectionKZero, coe_ofProjectionKZero, ProjectionKZero.map_map,
    ProjectionKZero.map_map]
  congr 2
  ext a <;> simp

/-- For unital `A`, `TauCeti.UnitizationKZero.ofProjectionKZero` is a right inverse of
`TauCeti.UnitizationKZero.unitalEquiv`. -/
theorem unitalEquiv_ofProjectionKZero {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] (x : ProjectionKZero A) :
    unitalEquiv R A (ofProjectionKZero R A x) = x := by
  have h : (NonUnitalStarRingHom.ofClass
      (Unitization.starLift (NonUnitalStarAlgHom.id R A))).comp
        (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A)) =
      NonUnitalStarRingHom.id A := by
    ext a
    simp
  rw [unitalEquiv_apply_eq_map, coe_ofProjectionKZero, ProjectionKZero.map_map, h,
    ProjectionKZero.map_id, AddMonoidHom.id_apply]

/-- For unital `A`, `TauCeti.UnitizationKZero.ofProjectionKZero` is a left inverse of
`TauCeti.UnitizationKZero.unitalEquiv`. -/
theorem ofProjectionKZero_unitalEquiv {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] (y : UnitizationKZero R A) :
    ofProjectionKZero R A (unitalEquiv R A y) = y :=
  (unitalEquiv R A).injective (unitalEquiv_ofProjectionKZero _)

/-- The inclusion `A → A⁺` induces on `K₀` the inclusion of `K₀(A)` in the group `K₀ᵖ(A⁺)` of matrix
projections over `A⁺`, followed by the identification of `K₀ᵖ(A⁺)` with `K₀(A⁺)`. -/
@[simp]
theorem map_inr {R A : Type*} [CommRing R] [StarRing R] [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] (x : UnitizationKZero R A) :
    map (Unitization.inrNonUnitalStarAlgHom R A) x =
      ofProjectionKZero R (Unitization R A) (x : ProjectionKZero (Unitization R A)) := by
  have h : (NonUnitalStarRingHom.ofClass
      (Unitization.starLift (NonUnitalStarAlgHom.id R (Unitization R A)))).comp
        (NonUnitalStarRingHom.ofClass
          (Unitization.starMap (Unitization.inrNonUnitalStarAlgHom R A))) =
      NonUnitalStarRingHom.id (Unitization R A) := by
    ext a <;> simp
  refine (unitalEquiv R _).injective ?_
  rw [unitalEquiv_ofProjectionKZero, unitalEquiv_apply_eq_map, coe_map, ProjectionKZero.map_map, h,
    ProjectionKZero.map_id, AddMonoidHom.id_apply]

/-- For unital `A`, the `K₀`-group is the Grothendieck group of matrix projections over `A`. -/
theorem ofProjectionKZero_bijective {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] : Function.Bijective (ofProjectionKZero R A) := by
  convert (unitalEquiv R A).symm.bijective
  ext1 x
  rw [AddEquiv.eq_symm_apply, unitalEquiv_ofProjectionKZero]

/-- Star homomorphisms from a unital star algebra to `B` induce the same map on `K₀` exactly when
their composites with the inclusion of `B` in its unitization induce the same map on `K₀ᵖ`. -/
theorem map_eq_map_iff {U : Type*} [Ring U] [StarRing U] [Algebra R U] [StarModule R U]
    {φ ψ : U →⋆ₙₐ[R] B} :
    map φ = map ψ ↔
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass
          ((Unitization.inrNonUnitalStarAlgHom R B).comp φ)) =
        ProjectionKZero.map (NonUnitalStarRingHom.ofClass
          ((Unitization.inrNonUnitalStarAlgHom R B).comp ψ)) := by
  have h (φ : U →⋆ₙₐ[R] B) (x : ProjectionKZero U) :
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass
        ((Unitization.inrNonUnitalStarAlgHom R B).comp φ)) x =
        map φ (ofProjectionKZero R U x) := by
    have hφ : (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R B)).comp
        (NonUnitalStarRingHom.ofClass φ) =
          NonUnitalStarRingHom.ofClass ((Unitization.inrNonUnitalStarAlgHom R B).comp φ) :=
      NonUnitalStarRingHom.ext fun _ ↦ by simp
    rw [map_ofProjectionKZero, coe_ofProjectionKZero, ProjectionKZero.map_map, hφ]
  refine ⟨fun hφψ ↦ DFunLike.ext _ _ fun x ↦ by rw [h, h, hφψ],
    fun hφψ ↦ DFunLike.ext _ _ fun x ↦ Subtype.ext ?_⟩
  rw [← ofProjectionKZero_unitalEquiv x, ← h, ← h, hφψ]

end OfProjectionKZero

end UnitizationKZero

end TauCeti
