/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.Tangent.Pi.BaseChange
import TauCeti.Geometry.Lie.Adjoint.Pi

/-!
# The adjoint action of a product after scalar extension

The Lie algebra of a finite product identifies with the product of the Lie algebras
even after extending scalars. Under this identification the adjoint action is
coordinatewise. In particular this applies to the complexification of a real Lie algebra.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open Lie

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (A : Type*) [CommRing A] [Algebra 𝕜 A]
  {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) (minSmoothness 𝕜 3) (G i)]

local notation "J" => ModelWithCorners.pi I

/-- The product equivalence intertwines the adjoint actions after scalar extension. -/
@[simp]
theorem Lie.baseChangeGroupLieAlgebraPiEquiv_tangentAd (g : ∀ i, G i)
    (X : A ⊗[𝕜] GroupLieAlgebra J (∀ i, G i)) (i : ι) :
    baseChangeGroupLieAlgebraPiEquiv A I G ((tangentAd (I := J) g).baseChange A X) i =
      (tangentAd (I := I i) (g i)).baseChange A (baseChangeGroupLieAlgebraPiEquiv A I G X i) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    simp only [LieEquiv.baseChange_tmul, baseChangeGroupLieAlgebraPiEquiv_tmul,
      groupLieAlgebraPiEquiv_tangentAd]
  | add X Y hX hY => simp only [map_add, Pi.add_apply, hX, hY]

end

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners ℝ (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) ∞ (G i)]

local notation "J" => ModelWithCorners.pi I

/-- The adjoint action on the `i`-th coordinate depends only on the `i`-th factor. -/
@[simp]
theorem Lie.baseChangeGroupLieAlgebraPiEquiv_complexAd (g : ∀ i, G i)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra J (∀ i, G i)) (i : ι) :
    baseChangeGroupLieAlgebraPiEquiv ℂ I G (complexAd J (∀ i, G i) g X) i =
      complexAd (I i) (G i) (g i) (baseChangeGroupLieAlgebraPiEquiv ℂ I G X i) := by
  rw [complexAd_apply, complexAd_apply, baseChangeGroupLieAlgebraPiEquiv_tangentAd]

end TauCeti
