/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.LinearAlgebra.Unimodular.Basis
import TauCeti.LinearAlgebra.Projection

/-!
# A module splitting of augmentation

Choosing an index splits the augmentation sequence as modules: subtract the coefficient sum
at that index to project onto the sum-zero submodule. This projection is not generally
equivariant, since the chosen index need not be fixed. It gives a split presentation of the
augmentation module that remains exact after arbitrary extension of scalars. Over a commutative
ring it also shows that every linear form on the augmentation module extends to `R[X]`
(`TauCeti.dualRestrict_augmentationSubrepresentation_surjective`).
-/

public noncomputable section

namespace TauCeti

variable (R : Type*) [Ring R] (G X : Type*) [Monoid G] [MulAction G X]

private theorem isCompl_augmentation_single (x₀ : X) :
    IsCompl (augmentationSubrepresentation R G X).toSubmodule
      (Submodule.span R {MonoidAlgebra.single x₀ 1}) := by
  rw [toSubmodule_augmentationSubrepresentation]
  exact (LinearMap.isCompl_span_singleton_ker (by simp)).symm

/-- Project onto the sum-zero permutation module by subtracting the coefficient sum at `x₀`.
This is a module map, not in general an equivariant map: the chosen index need not be fixed. -/
def augmentationProjection (x₀ : X) : MonoidAlgebra R X →ₗ[R]
    (augmentationSubrepresentation R G X).toSubmodule :=
  Submodule.projectionOnto _ _ (isCompl_augmentation_single R G X x₀)

/-- The projection subtracts the coefficient sum times the basis vector at the chosen index. -/
@[simp]
theorem coe_augmentationProjection (x₀ : X) (v : MonoidAlgebra R X) :
    (augmentationProjection R G X x₀ v : MonoidAlgebra R X) =
      v - (MonoidAlgebra.basis X R).sumCoords v • MonoidAlgebra.single x₀ 1 := by
  -- Quantify over the complement proof so the submodule can be rewritten to the kernel.
  suffices ∀ h : IsCompl (augmentationSubrepresentation R G X).toSubmodule
      (Submodule.span R {MonoidAlgebra.single x₀ 1}),
      (Submodule.projectionOnto _ _ h v : MonoidAlgebra R X) =
        v - (MonoidAlgebra.basis X R).sumCoords v • MonoidAlgebra.single x₀ 1 from
    this (isCompl_augmentation_single R G X x₀)
  rw [toSubmodule_augmentationSubrepresentation]
  intro h
  rw [Submodule.coe_projectionOnto_apply]
  exact Submodule.projection_ker_span_singleton_apply
    (f := (MonoidAlgebra.basis X R).sumCoords) (v := MonoidAlgebra.single x₀ 1) (by simp) h v

/-- The sum-zero projection is a retraction of the augmentation inclusion. -/
@[simp]
theorem augmentationProjection_coe (x₀ : X)
    (v : (augmentationSubrepresentation R G X).toSubmodule) :
    augmentationProjection R G X x₀ v = v :=
  Submodule.projectionOnto_apply_left (isCompl_augmentation_single R G X x₀) v

/-- The kernel of the sum-zero projection consists of the multiples of the chosen basis vector. -/
theorem exact_toSpanSingleton_augmentationProjection (x₀ : X) :
    Function.Exact (LinearMap.toSpanSingleton R _ (MonoidAlgebra.single x₀ 1))
      (augmentationProjection R G X x₀) := by
  rw [LinearMap.exact_iff, augmentationProjection, Submodule.ker_projectionOnto,
    LinearMap.range_toSpanSingleton]

/-- Every sum-zero vector is in the image of the projection. -/
theorem augmentationProjection_surjective (x₀ : X) :
    Function.Surjective (augmentationProjection R G X x₀) :=
  Submodule.projectionOnto_surjective (isCompl_augmentation_single R G X x₀)

variable {G X} in
/-- Every linear form on the augmentation subrepresentation extends to `R[X]`, over any
commutative ring: compose it with the sum-zero projection at any index. -/
theorem dualRestrict_augmentationSubrepresentation_surjective (R : Type*) [CommRing R] :
    Function.Surjective (augmentationSubrepresentation R G X).toSubmodule.dualRestrict := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : Subsingleton (MonoidAlgebra R X) :=
      ⟨fun v w => MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x => hX.elim x)⟩
    exact fun ψ ↦ ⟨0, LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  exact fun ψ ↦ ⟨ψ ∘ₗ augmentationProjection R G X x₀, LinearMap.ext fun v ↦ by
    rw [Submodule.dualRestrict_apply, LinearMap.comp_apply, augmentationProjection_coe]⟩

end TauCeti
