/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Cancellation
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison
import TauCeti.Algebra.Algebra.Unitization

/-!
# Projections of a nonunital algebra in its `K₀`-group, and the scale

Let `A` be a star algebra over a commutative star ring `R`, possibly without unit, with unitization
`A⁺ = Unitization R A` and `K₀(A) = ker (K₀(A⁺) → K₀(R))` (`TauCeti.UnitizationKZero R A`). A matrix
projection over `A` is one over `A⁺` with zero scalar part, so it has a class in `K₀(A)`. This gives
a natural homomorphism `K₀ᵖ(A) → K₀(A)` from the Grothendieck group `TauCeti.ProjectionKZero A` of
the projection monoid `V(A)`, an isomorphism for unital `A` but not in general. The *scale* `Σ(A)`
is the set of classes in `K₀(A)` of the projections of `A` itself.

Two matrix projections over `A` that are equivalent over `A⁺` are equivalent over `A`: if `v`
implements the equivalence, then the entries of `v p` lie in the ideal `A`. So `V(A) → V(A⁺)` is
injective, projection cancellation passes from `A⁺` to `A`, and then `K₀ᵖ(A) → K₀(A)` is injective.

## Main definitions

* `TauCeti.UnitizationKZero.ofProjectionKZero R A`: the homomorphism `K₀ᵖ(A) →+ K₀(A)`.
* `TauCeti.UnitizationKZero.scale R A`: the scale `Σ(A) ⊆ K₀(A)`.

## Main statements

* `TauCeti.ProjectionMonoid.map_inr_injective`: `V(A) → V(A⁺)` is injective.
* `TauCeti.HasProjectionCancellation.of_unitization`: if `A⁺` has projection cancellation, so
  does `A`.
* `TauCeti.UnitizationKZero.ofProjectionKZero_injective`: if `A⁺` has projection cancellation, then
  `K₀ᵖ(A) → K₀(A)` is injective.
* `TauCeti.UnitizationKZero.unitalEquiv_ofProjectionKZero` and
  `TauCeti.UnitizationKZero.mem_scale_iff_unitalEquiv_mem_scale`: for unital `A`, the homomorphism
  is the inverse of `K₀(A) ≃+ K₀ᵖ(A)`, and the scale is `TauCeti.ProjectionKZero.scale A`.
* `TauCeti.UnitizationKZero.map_mem_scale`: star homomorphisms preserve the scale.
* `TauCeti.UnitizationKZero.map_eq_map_iff`: for unital `A`, star homomorphisms `A → B` agree on
  `K₀` exactly when their composites with `B → B⁺` agree on `K₀ᵖ`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Sections 5.5 and 6.3.
* M. Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C⋆-Algebras. Entropy in
  Operator Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer (2002), Section 1.3.
-/

public section

open Matrix Algebra

namespace TauCeti

variable (R A : Type*) [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]

omit [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] in
private theorem mul_inr_mem_range (x : Unitization R A) (a : A) :
    x * Unitization.inrNonUnitalStarAlgHom R A a ∈
      Set.range (Unitization.inrNonUnitalStarAlgHom R A) :=
  ⟨x.fst • a + x.snd * a, (Unitization.mul_inr x a).symm⟩

/-- The homomorphism `V(A) → V(A⁺)` induced by the inclusion of a nonunital star algebra `A` in its
unitization is injective. -/
theorem ProjectionMonoid.map_inr_injective :
    Function.Injective (map (NonUnitalStarRingHom.ofClass
      (Unitization.inrNonUnitalStarAlgHom R A))) :=
  map_injective_of_mul_mem_range Unitization.inr_injective (mul_inr_mem_range R A)

variable {A} in
/-- If the unitization of a nonunital star algebra `A` has projection cancellation, so does `A`. -/
theorem HasProjectionCancellation.of_unitization
    (h : HasProjectionCancellation (Unitization R A)) : HasProjectionCancellation A :=
  h.of_injective_of_mul_mem_range
    (f := NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A))
    Unitization.inr_injective (mul_inr_mem_range R A)

namespace UnitizationKZero

/-- The homomorphism `K₀ᵖ(A) → K₀(A)` from the Grothendieck group of the matrix projections over a
nonunital star algebra `A` to its `K₀`-group, induced by the inclusion of `A` in its
unitization. -/
noncomputable def ofProjectionKZero : ProjectionKZero A →+ UnitizationKZero R A :=
  (ProjectionKZero.map (NonUnitalStarRingHom.ofClass
    (Unitization.inrNonUnitalStarAlgHom R A))).codRestrict _ fun x ↦ by
      have h : (NonUnitalStarRingHom.ofClass (Unitization.fstStarAlgHom R A)).comp
          (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A)) = 0 :=
        NonUnitalStarRingHom.ext fun a ↦ by simp
      rw [mem_iff, augmentation_def, ProjectionKZero.map_map, h,
        ProjectionKZero.map_eq_zero_of_forall_eq_zero NonUnitalStarRingHom.zero_apply,
        zero_apply]

variable {A}

/-- On the underlying elements of `K₀(A⁺)`, the homomorphism `K₀ᵖ(A) → K₀(A)` is induced by the
inclusion of `A` in its unitization. -/
@[simp]
theorem coe_ofProjectionKZero (x : ProjectionKZero A) :
    (ofProjectionKZero R A x : ProjectionKZero (Unitization R A)) =
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass
        (Unitization.inrNonUnitalStarAlgHom R A)) x :=
  (rfl)

/-- If the unitization of `A` has projection cancellation, then `K₀ᵖ(A) → K₀(A)` is injective. -/
theorem ofProjectionKZero_injective (h : HasProjectionCancellation (Unitization R A)) :
    Function.Injective (ofProjectionKZero R A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, l, p, hp, q, hq, rfl⟩ := ProjectionKZero.exists_eq_sub x
  have hx' := congrArg Subtype.val hx
  rw [coe_ofProjectionKZero, map_sub, ProjectionKZero.map_of, ProjectionKZero.map_of,
    ZeroMemClass.coe_zero, sub_eq_zero,
    (hasProjectionCancellation_iff_grothendieckAddGroupOf_injective.1 h).eq_iff,
    (ProjectionMonoid.map_inr_injective R A).eq_iff] at hx'
  rw [hx', sub_self]

variable {R} in
/-- **Naturality.** Star homomorphisms commute with `K₀ᵖ(A) → K₀(A)`. -/
theorem map_ofProjectionKZero {B : Type*} [NonUnitalSemiring B] [StarRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B] (φ : A →⋆ₙₐ[R] B)
    (x : ProjectionKZero A) :
    map φ (ofProjectionKZero R A x) =
      ofProjectionKZero R B (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ) x) := by
  have h : (NonUnitalStarRingHom.ofClass (Unitization.starMap φ)).comp
      (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A)) =
      (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R B)).comp
        (NonUnitalStarRingHom.ofClass φ) :=
    NonUnitalStarRingHom.ext fun a ↦ by simp
  ext
  rw [coe_map, coe_ofProjectionKZero, coe_ofProjectionKZero, ProjectionKZero.map_map,
    ProjectionKZero.map_map, h]

variable (A) in
/-- The **scale** `Σ(A)` of the `K₀`-group of a nonunital star algebra `A`: the classes of the
projections of `A` itself. -/
noncomputable def scale : Set (UnitizationKZero R A) :=
  ofProjectionKZero R A '' ProjectionKZero.scale A

variable {R}

/-- An element of `K₀(A)` lies in the scale exactly when it is the image of an element of the scale
of `K₀ᵖ(A)`. -/
theorem mem_scale_iff {x : UnitizationKZero R A} :
    x ∈ scale R A ↔ ∃ y ∈ ProjectionKZero.scale A, ofProjectionKZero R A y = x :=
  Iff.rfl

/-- An element of the scale of `K₀ᵖ(A)` has image in the scale of `K₀(A)`. -/
theorem ofProjectionKZero_mem_scale {x : ProjectionKZero A} (hx : x ∈ ProjectionKZero.scale A) :
    ofProjectionKZero R A x ∈ scale R A :=
  mem_scale_iff.2 ⟨x, hx, rfl⟩

/-- A star homomorphism, unital or not, maps the scale into the scale. -/
theorem map_mem_scale {B : Type*} [NonUnitalSemiring B] [StarRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B] (φ : A →⋆ₙₐ[R] B)
    {x : UnitizationKZero R A} (hx : x ∈ scale R A) : map φ x ∈ scale R B := by
  obtain ⟨y, hy, rfl⟩ := mem_scale_iff.1 hx
  rw [map_ofProjectionKZero]
  exact ofProjectionKZero_mem_scale (ProjectionKZero.map_mem_scale _ hy)

section Unital

variable (R) {U : Type*} [Ring U] [StarRing U] [Algebra R U] [StarModule R U]

-- Not `@[simp]`: `TauCeti.UnitizationKZero.unitalEquiv_apply` rewrites the left-hand side.
/-- For a unital star algebra `A`, the homomorphism `K₀ᵖ(A) → K₀(A)` is inverse to
`TauCeti.UnitizationKZero.unitalEquiv`. -/
theorem unitalEquiv_ofProjectionKZero (x : ProjectionKZero U) :
    unitalEquiv R U (ofProjectionKZero R U x) = x := by
  have h : (NonUnitalStarRingHom.ofClass
      (Unitization.starLift (NonUnitalStarAlgHom.id R U))).comp
      (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R U)) =
      NonUnitalStarRingHom.id U :=
    NonUnitalStarRingHom.ext fun a ↦ by simp
  rw [unitalEquiv_apply_eq_map, coe_ofProjectionKZero, ProjectionKZero.map_map, h,
    ProjectionKZero.map_id, AddMonoidHom.id_apply]

/-- For a unital star algebra `A`, the homomorphism `K₀ᵖ(A) → K₀(A)` is the inverse of
`TauCeti.UnitizationKZero.unitalEquiv`. -/
theorem ofProjectionKZero_unitalEquiv (x : UnitizationKZero R U) :
    ofProjectionKZero R U (unitalEquiv R U x) = x :=
  (unitalEquiv R U).injective (unitalEquiv_ofProjectionKZero R _)

variable {R}

/-- For a unital star algebra, `K₀(A) ≃+ K₀ᵖ(A)` identifies the scale of `K₀(A)` with that of
`K₀ᵖ(A)`. -/
theorem mem_scale_iff_unitalEquiv_mem_scale {x : UnitizationKZero R U} :
    x ∈ scale R U ↔ unitalEquiv R U x ∈ ProjectionKZero.scale U := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_scale_iff.1 hx
    rwa [unitalEquiv_ofProjectionKZero]
  · exact mem_scale_iff.2 ⟨_, hx, ofProjectionKZero_unitalEquiv R x⟩

variable {B : Type*} [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] [StarModule R B]

/-- Star homomorphisms from a unital star algebra to `B` induce the same map on `K₀` exactly when
their composites with the inclusion of `B` in its unitization induce the same map on `K₀ᵖ`. -/
theorem map_eq_map_iff {φ ψ : U →⋆ₙₐ[R] B} :
    map φ = map ψ ↔
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass
          ((Unitization.inrNonUnitalStarAlgHom R B).comp φ)) =
        ProjectionKZero.map (NonUnitalStarRingHom.ofClass
          ((Unitization.inrNonUnitalStarAlgHom R B).comp ψ)) := by
  have h (φ : U →⋆ₙₐ[R] B) (x : ProjectionKZero U) :
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass
        ((Unitization.inrNonUnitalStarAlgHom R B).comp φ)) x =
        map φ (ofProjectionKZero R U x) := by
    rw [map_ofProjectionKZero, coe_ofProjectionKZero, ProjectionKZero.map_map]
    rfl
  refine ⟨fun hφψ ↦ DFunLike.ext _ _ fun x ↦ by rw [h, h, hφψ],
    fun hφψ ↦ DFunLike.ext _ _ fun x ↦ Subtype.ext ?_⟩
  rw [← ofProjectionKZero_unitalEquiv R x, ← h, ← h, hφψ]

end Unital

end UnitizationKZero

end TauCeti
