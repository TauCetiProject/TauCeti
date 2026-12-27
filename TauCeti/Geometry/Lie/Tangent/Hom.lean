/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# The differential of a group homomorphism preserves Lie brackets

The differential of a group homomorphism relates the left-invariant fields
determined by tangent vectors at the identity. Translation allows us to prove
this even when the homomorphism is nowhere differentiable, since Lean then sets
the derivative to zero everywhere. With sufficient smoothness at the identity
the differential also preserves Lie brackets. This gives the bracket identity
for the real Lie functor in `Geometry.Lie.Functor` and for the projections
from a finite product in `Geometry.Lie.Tangent.Pi`.
-/

public section

open Manifold VectorField
open scoped Manifold ContDiff

namespace MonoidHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K]

/-- The differential of a homomorphism relates each left-invariant vector field to the
one determined by its value at the identity. At a point of non-differentiability Lean sets
the derivative to zero, and translation makes the derivative at the identity zero too. -/
theorem mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField
    [ContMDiffMul J 1 K] [ContMDiffMul I 1 G]
    (φ : K →* G) (g : K) (X : GroupLieAlgebra J K) :
    mfderiv J I φ g (mulInvariantVectorField X g) =
      mulInvariantVectorField (φ.groupLieAlgebraMap J I X) (φ g) := by
  -- Translation propagates differentiability from any single point to the whole group.
  have translate {x y : K} (h : MDifferentiableAt J I φ x) : MDifferentiableAt J I φ y := by
    let a := x * y⁻¹
    have ha : a * y = x := inv_mul_cancel_right _ _
    have h' : MDifferentiableAt J I φ (a * y) := by rwa [ha]
    have hc := h'.comp y (mdifferentiableAt_mul_left (I := J) (a := a))
    simpa only [Function.comp_def, map_mul, inv_mul_cancel_left] using
      (mdifferentiableAt_mul_left (I := I) (a := (φ a)⁻¹)).comp y hc
  by_cases hφ : MDifferentiableAt J I φ 1
  · have hd : MDifferentiable J I φ := fun _ ↦ translate hφ
    have heq : (φ : K → G) ∘ (fun y : K ↦ g * y) = (fun z : G ↦ φ g * z) ∘ φ := by
      funext y
      simp
    have h := congrArg (fun L : F →L[𝕜] E ↦ L X)
      (mfderiv_congr (I := J) (I' := I) (x := (1 : K)) heq)
    have hleft := mfderiv_comp (I := J) (I' := J) (I'' := I) (x := (1 : K))
      (g := (φ : K → G)) (f := fun y : K ↦ g * y) (hd _) (mdifferentiableAt_mul_left (a := g))
    have hright := mfderiv_comp (I := J) (I' := I) (I'' := I) (x := (1 : K))
      (g := fun z : G ↦ φ g * z) (f := (φ : K → G)) (mdifferentiableAt_mul_left (a := φ g)) (hd _)
    rw [hleft, hright, mul_one, map_one] at h
    rw [mulInvariantVectorField, mulInvariantVectorField, groupLieAlgebraMap_apply]
    exact h
  · have hg : ¬ MDifferentiableAt J I φ g := fun h ↦ hφ (translate h)
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, zero_apply,
      mulInvariantVectorField, groupLieAlgebraMap_apply, mfderiv_zero_of_not_mdifferentiableAt hφ,
      zero_apply]
    -- Both zero vectors in the source of left translation lie in the model space at one.
    exact (map_zero (mfderiv I I (fun x ↦ φ g * x) 1)).symm

/-- A homomorphism between Lie groups of class `minSmoothness 𝕜 3` modelled on complete spaces
preserves the tangent Lie bracket if it has class `minSmoothness 𝕜 2` at the identity. -/
theorem groupLieAlgebraMap_lie [LieGroup J (minSmoothness 𝕜 3) K]
    [LieGroup I (minSmoothness 𝕜 3) G] [CompleteSpace F] [CompleteSpace E]
    (φ : K →* G) (hφ : ContMDiffAt J I (minSmoothness 𝕜 2) φ 1) (X Y : GroupLieAlgebra J K) :
    φ.groupLieAlgebraMap J I ⁅X, Y⁆ =
      ⁅φ.groupLieAlgebraMap J I X, φ.groupLieAlgebraMap J I Y⁆ := by
  have h13 : (1 : ℕ∞ω) ≤ minSmoothness 𝕜 3 := (by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness
  have h23 : minSmoothness 𝕜 2 ≤ minSmoothness 𝕜 3 := minSmoothness_monotone (by norm_num)
  have : ContMDiffMul J 1 K := .of_le h13
  have : ContMDiffMul I 1 G := .of_le h13
  have : IsManifold J (minSmoothness 𝕜 2) K := .of_le h23
  have : IsManifold I (minSmoothness 𝕜 2) G := .of_le h23
  have h := TauCeti.mfderiv_mlieBracket_of_eventually_related (I := I) (J := J)
    (f := ⇑φ) (y := (1 : K)) hφ le_rfl
    (mdifferentiableAt_mulInvariantVectorField X) (mdifferentiableAt_mulInvariantVectorField Y)
    (mdifferentiableAt_mulInvariantVectorField (φ.groupLieAlgebraMap J I X))
    (mdifferentiableAt_mulInvariantVectorField (φ.groupLieAlgebraMap J I Y))
    (Filter.Eventually.of_forall fun g ↦
      φ.mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField g X)
    (Filter.Eventually.of_forall fun g ↦
      φ.mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField g Y)
  rw [φ.groupLieAlgebraMap_apply J, GroupLieAlgebra.bracket_def X Y, GroupLieAlgebra.bracket_def]
  rw [map_one] at h
  exact h

end MonoidHom
