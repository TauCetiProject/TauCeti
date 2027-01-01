/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Augmented differential graded algebras

An augmentation of a differential graded algebra `A` over `R` is a morphism of DG algebras from
`A` to the ground ring, placed in degree zero with zero differential.  Its kernel is the reduced
augmentation ideal.  It is homogeneous, stable under the differential and multiplication from
either side, and the unit section splits the underlying module as
`A ≃ R × ker ε`.

This is the input used by the reduced bar construction: tensor words are formed from the
augmentation ideal rather than from the unit-containing algebra.

## Main definitions

* `TauCeti.DGAlgAugmentation`: a DG algebra morphism from `A` to the trivially graded base ring.
* `TauCeti.DGAlgAugmentation.augmentationIdeal`: the homogeneous kernel of an augmentation.
* `TauCeti.DGAlgAugmentation.twoSidedIdeal`: the same kernel as a two-sided ideal of `A`.
* `TauCeti.DGAlgAugmentation.splitLinearEquiv`: the canonical linear splitting
  `A ≃ R × ker ε`.
* `TauCeti.IsDGAlgebra.unitHom`: the canonical unit morphism from the trivially graded base.

## Main results

* `TauCeti.DGAlgAugmentation.cohomologyMap_bijective_iff`: an augmentation is a
  quasi-isomorphism exactly when the unit morphism is.
* `TauCeti.DGAlgAugmentation.bijective_cohomologyMap_iff_forall`: an augmentation is a
  quasi-isomorphism exactly when every cycle in its kernel is a boundary.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.5 (augmentations and the
  passage to the kernel) and Section 3.6 (the bar construction, applied to that kernel).
-/

public section

namespace TauCeti

universe uR uA

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- An augmentation of a differential graded algebra over `R` is a DG algebra morphism to `R`,
where the ground ring is concentrated in degree zero and has zero differential. -/
abbrev DGAlgAugmentation (h : IsDGAlgebra 𝒜 d) :=
  DGAlgHom h (isDGAlgebra_trivialGrading R)

namespace IsDGAlgebra

/-- The canonical unit morphism from the trivially graded ground ring into a differential graded
algebra. -/
noncomputable def unitHom (h : IsDGAlgebra 𝒜 d) :
    DGAlgHom (isDGAlgebra_trivialGrading R) h where
  toGradedAlgHom :=
    { toAlgHom := Algebra.ofId R A
      map_mem := by
        intro p r hr
        rcases (mem_trivialGrading_iff R R).mp hr with rfl | rfl
        · -- Normalize the `Algebra.ofId` wrapper to the algebra map used by the grading API.
          change algebraMap R A r ∈ 𝒜 0
          rw [Algebra.algebraMap_eq_smul_one]
          exact (𝒜 0).smul_mem r (SetLike.one_mem_graded 𝒜)
        · simp }
  map_d' r := by simpa using h.map_algebraMap r

@[simp]
theorem unitHom_apply (h : IsDGAlgebra 𝒜 d) (r : R) :
    h.unitHom r = algebraMap R A r := (rfl)

end IsDGAlgebra

namespace DGAlgAugmentation

variable {h : IsDGAlgebra 𝒜 d} (e : DGAlgAugmentation h)

/-- An augmentation restricts to the identity on the image of the ground ring. -/
@[simp]
theorem map_algebraMap (r : R) : e (algebraMap R A r) = r :=
  (e.toGradedAlgHom.commutes r).trans (Algebra.algebraMap_self_apply r)

/-- An augmentation is surjective, since it restricts to the identity on the image of the ground
ring. -/
theorem surjective : Function.Surjective e :=
  fun r => ⟨algebraMap R A r, e.map_algebraMap r⟩

/-- An augmentation annihilates every differential. -/
@[simp]
theorem map_d (a : A) : e (d a) = 0 := by
  simpa using (DGAlgHom.map_d e a).symm

/-- The augmentation ideal, as a homogeneous submodule of the underlying graded module. -/
noncomputable def augmentationIdeal :
    HomogeneousSubmodule (trivialGrading R R) 𝒜 where
  toSubmodule := LinearMap.ker e.toGradedAlgHom.toAlgHom.toLinearMap
  is_homogeneous' := by
    intro p a ha
    rw [LinearMap.mem_ker] at ha ⊢
    -- Unwrap the kernel's linear map so the graded-homomorphism projection lemma applies.
    change e a = 0 at ha
    change e (DirectSum.decompose 𝒜 a p) = 0
    rw [map_directSumDecompose 𝒜 (trivialGrading R R) e, ha,
      DirectSum.decompose_zero]
    rfl

/-- Membership in the augmentation ideal is equivalent to vanishing under the augmentation. -/
@[simp]
theorem mem_augmentationIdeal {a : A} : a ∈ e.augmentationIdeal ↔ e a = 0 :=
  LinearMap.mem_ker

/-- The augmentation ideal, as a two-sided ideal of `A`.  This is the same kernel as
`TauCeti.DGAlgAugmentation.augmentationIdeal`, packaged so that the two-sided ideal lattice,
quotient, and multiplication API applies to it. -/
def twoSidedIdeal : TwoSidedIdeal A :=
  TwoSidedIdeal.ker e

/-- Membership in the two-sided augmentation ideal is equivalent to vanishing under the
augmentation. -/
@[simp]
theorem mem_twoSidedIdeal {a : A} : a ∈ e.twoSidedIdeal ↔ e a = 0 :=
  TwoSidedIdeal.mem_ker e

/-- The two-sided augmentation ideal and its homogeneous submodule view have the same elements. -/
theorem mem_twoSidedIdeal_iff_mem_augmentationIdeal {a : A} :
    a ∈ e.twoSidedIdeal ↔ a ∈ e.augmentationIdeal := by
  rw [mem_twoSidedIdeal, mem_augmentationIdeal]

/-- The augmentation ideal absorbs multiplication on the left. -/
theorem mul_mem_augmentationIdeal_left (a : A) {x : A} (hx : x ∈ e.augmentationIdeal) :
    a * x ∈ e.augmentationIdeal := by
  simpa using e.twoSidedIdeal.mul_mem_left a x (by simpa using hx)

/-- The augmentation ideal absorbs multiplication on the right. -/
theorem mul_mem_augmentationIdeal_right {x : A} (hx : x ∈ e.augmentationIdeal) (a : A) :
    x * a ∈ e.augmentationIdeal := by
  simpa using e.twoSidedIdeal.mul_mem_right x a (by simpa using hx)

/-- The differential of every element lies in the augmentation ideal. -/
theorem map_mem_augmentationIdeal (x : A) :
    d x ∈ e.augmentationIdeal := by
  rw [mem_augmentationIdeal, e.map_d]

/-- The augmentation is a retraction of its canonical unit morphism. -/
@[simp]
theorem comp_unitHom :
    e.comp h.unitHom = DGAlgHom.id (isDGAlgebra_trivialGrading R) := by
  ext r
  simp

/-- An augmentation is a quasi-isomorphism exactly when the unit morphism is, since on cohomology
the augmentation is a retraction of the unit. -/
theorem cohomologyMap_bijective_iff :
    Function.Bijective e.cohomologyMap ↔ Function.Bijective h.unitHom.cohomologyMap := by
  have hinv : Function.LeftInverse e.cohomologyMap h.unitHom.cohomologyMap := fun x ↦ by
    rw [← GradedAlgHom.comp_apply, ← DGAlgHom.cohomologyMap_comp, e.comp_unitHom,
      DGAlgHom.cohomologyMap_id, GradedAlgHom.id_apply]
  exact ⟨fun he ↦ Function.bijective_iff_has_inverse.mpr
      ⟨_, hinv, hinv.rightInverse_of_injective he.1⟩,
    fun hu ↦ Function.bijective_iff_has_inverse.mpr
      ⟨_, hinv.rightInverse_of_surjective hu.2, hinv⟩⟩

/-- **An augmentation is a quasi-isomorphism exactly when its kernel is acyclic**: every cycle on
which it vanishes is a boundary. Surjectivity on cohomology is automatic, since the image of the
unit is a cycle with any prescribed augmentation. -/
theorem bijective_cohomologyMap_iff_forall :
    Function.Bijective e.cohomologyMap ↔ ∀ a, d a = 0 → e a = 0 → a ∈ LinearMap.range d := by
  simp only [DGAlgHom.bijective_cohomologyMap_iff_forall_cycles, h.mem_cycles,
    (isDGAlgebra_trivialGrading R).mem_cycles, LinearMap.range_zero, Submodule.mem_bot,
    sub_eq_zero, LinearMap.zero_apply, forall_const]
  exact ⟨fun H a hda hea ↦ H.2 a hda hea, fun H ↦
    ⟨fun r ↦ ⟨algebraMap R A r, h.map_algebraMap r, e.map_algebraMap r⟩, fun a ↦ H a⟩⟩

/-- Removing the scalar part of an element leaves an element of the augmentation ideal. -/
theorem sub_algebraMap_mem_augmentationIdeal (a : A) :
    a - algebraMap R A (e a) ∈ e.augmentationIdeal := by
  rw [mem_augmentationIdeal, map_sub, e.map_algebraMap, sub_self]

/-- The linear projection from an augmented DG algebra onto its augmentation ideal, subtracting
the scalar part of an element. -/
noncomputable def reducedPart : A →ₗ[R] e.augmentationIdeal.toSubmodule :=
  LinearMap.codRestrict _
    (LinearMap.id - (Algebra.linearMap R A).comp e.toGradedAlgHom.toAlgHom.toLinearMap)
    e.sub_algebraMap_mem_augmentationIdeal

/-- The reduced-part projection subtracts the scalar part of an element. -/
@[simp]
theorem coe_reducedPart (a : A) :
    (e.reducedPart a : A) = a - algebraMap R A (e a) := (rfl)

/-- The reduced-part projection fixes the augmentation ideal pointwise. -/
@[simp]
theorem reducedPart_coe (x : e.augmentationIdeal) :
    e.reducedPart (x : A) = x := by
  apply Subtype.ext
  rw [coe_reducedPart, (mem_augmentationIdeal e).mp x.property, map_zero, sub_zero]

/-- The canonical splitting of an augmented DG algebra into its scalar and reduced parts. -/
noncomputable def splitLinearEquiv : A ≃ₗ[R] R × e.augmentationIdeal :=
  LinearMap.equivProdOfSurjectiveOfIsCompl e.toGradedAlgHom.toAlgHom.toLinearMap e.reducedPart
    (LinearMap.range_eq_top.2 e.surjective) (LinearMap.range_eq_of_proj e.reducedPart_coe)
    (LinearMap.isCompl_of_proj e.reducedPart_coe)

/-- The splitting sends an element to its scalar part and its reduced part. -/
@[simp]
theorem splitLinearEquiv_apply (a : A) :
    e.splitLinearEquiv a = (e a, e.reducedPart a) := (rfl)

/-- The inverse splitting adds the scalar and reduced parts. -/
@[simp]
theorem splitLinearEquiv_symm_apply (x : R × e.augmentationIdeal) :
    e.splitLinearEquiv.symm x = algebraMap R A x.1 + x.2 := by
  have hx : e (x.2 : A) = 0 := (mem_augmentationIdeal e).mp x.2.property
  rw [LinearEquiv.symm_apply_eq, splitLinearEquiv_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [map_add, e.map_algebraMap, hx, add_zero]
  · rw [coe_reducedPart, map_add, e.map_algebraMap, hx, add_zero, add_sub_cancel_left]

/-- An augmentation vanishes on homogeneous elements of nonzero degree. -/
theorem map_eq_zero_of_mem_ne_zero {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (hp : p ≠ 0) : e a = 0 :=
  ((mem_trivialGrading_iff R R).mp (GradedFunLike.map_mem e ha)).resolve_left hp

/-- The reduced-part projection is homogeneous of degree zero for the restricted grading on the
augmentation ideal. -/
theorem isHomogeneous_reducedPart :
    LinearMap.IsHomogeneous e.reducedPart 𝒜
      (fun p ↦ (𝒜 p).comap e.augmentationIdeal.toSubmodule.subtype) 0 :=
  LinearMap.isHomogeneous_def.2 fun p a ha ↦ by
    rw [add_zero, Submodule.mem_comap, Submodule.subtype_apply, coe_reducedPart]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [Algebra.algebraMap_eq_smul_one]
      exact (𝒜 0).sub_mem ha ((𝒜 0).smul_mem _ (SetLike.one_mem_graded 𝒜))
    · rwa [e.map_eq_zero_of_mem_ne_zero ha hp, map_zero, sub_zero]

/-- An augmentation is invariant under any Koszul twist, since it vanishes outside degree zero. -/
@[simp]
theorem map_koszulTwist (q : ℤ) (x : A) :
    e ((InternalGrading.ofDecomposition 𝒜).koszulTwist q x) = e x :=
  (InternalGrading.ofDecomposition 𝒜).map_koszulTwist_of_map_eq_zero
    e.toGradedAlgHom.toAlgHom.toLinearMap.toAddMonoidHom
    (fun _ _ hx hp ↦ by
      rw [InternalGrading.ofDecomposition_piece] at hx
      exact (mem_trivialGrading_iff R R).mp (e.map_mem hx) |>.resolve_left hp) q x

end DGAlgAugmentation

end TauCeti
