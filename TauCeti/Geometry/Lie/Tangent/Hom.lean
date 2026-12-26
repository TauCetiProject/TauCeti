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

Over a nontrivially normed field, a differentiable group homomorphism relates
left-invariant vector fields to those determined by its differential at the identity.
With sufficient smoothness it also preserves the tangent Lie bracket. This gives
the bracket identity for the real Lie functor in `Geometry.Lie.Functor` and for
the projections from a finite product in `Geometry.Lie.Tangent.Pi`.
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

/-- A differentiable homomorphism relates a left-invariant vector field to the
left-invariant vector field determined by its differential at the identity. -/
theorem mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField
    [ContMDiffMul J 1 K] [ContMDiffMul I 1 G]
    (φ : K →* G) (hφ : MDifferentiable J I φ) (g : K) (X : GroupLieAlgebra J K) :
    mfderiv J I φ g (mulInvariantVectorField X g) =
      mulInvariantVectorField (φ.groupLieAlgebraMap J I X) (φ g) := by
  have heq : (φ : K → G) ∘ (fun y : K ↦ g * y) = (fun z : G ↦ φ g * z) ∘ φ := by
    funext y
    simp
  have h := congrArg (fun L : F →L[𝕜] E ↦ L X)
    (mfderiv_congr (I := J) (I' := I) (x := (1 : K)) heq)
  have hleft := mfderiv_comp (I := J) (I' := J) (I'' := I) (x := (1 : K))
    (g := (φ : K → G)) (f := fun y : K ↦ g * y) (hφ _) (mdifferentiableAt_mul_left (a := g))
  have hright := mfderiv_comp (I := J) (I' := I) (I'' := I) (x := (1 : K))
    (g := fun z : G ↦ φ g * z) (f := (φ : K → G)) (mdifferentiableAt_mul_left (a := φ g)) (hφ _)
  rw [hleft, hright, mul_one, map_one] at h
  rw [mulInvariantVectorField, mulInvariantVectorField, groupLieAlgebraMap_apply]
  exact h

/-- A homomorphism of class `minSmoothness 𝕜 2` (C² over ℝ or ℂ, analytic otherwise)
between Lie groups of class `minSmoothness 𝕜 3` modelled on complete spaces preserves
the tangent Lie bracket. -/
theorem groupLieAlgebraMap_lie [LieGroup J (minSmoothness 𝕜 3) K]
    [LieGroup I (minSmoothness 𝕜 3) G] [CompleteSpace F] [CompleteSpace E]
    (φ : K →* G) (hφ : ContMDiff J I (minSmoothness 𝕜 2) φ) (X Y : GroupLieAlgebra J K) :
    φ.groupLieAlgebraMap J I ⁅X, Y⁆ =
      ⁅φ.groupLieAlgebraMap J I X, φ.groupLieAlgebraMap J I Y⁆ := by
  have h13 : (1 : ℕ∞ω) ≤ minSmoothness 𝕜 3 := (by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness
  have h23 : minSmoothness 𝕜 2 ≤ minSmoothness 𝕜 3 := minSmoothness_monotone (by norm_num)
  have : ContMDiffMul J 1 K := .of_le h13
  have : ContMDiffMul I 1 G := .of_le h13
  have : IsManifold J (minSmoothness 𝕜 2) K := .of_le h23
  have : IsManifold I (minSmoothness 𝕜 2) G := .of_le h23
  have hd := hφ.mdifferentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) le_minSmoothness))
  have h := TauCeti.mfderiv_mlieBracket_of_eventually_related (I := I) (J := J)
    (f := ⇑φ) (y := (1 : K)) hφ.contMDiffAt le_rfl
    (mdifferentiableAt_mulInvariantVectorField X) (mdifferentiableAt_mulInvariantVectorField Y)
    (mdifferentiableAt_mulInvariantVectorField (φ.groupLieAlgebraMap J I X))
    (mdifferentiableAt_mulInvariantVectorField (φ.groupLieAlgebraMap J I Y))
    (Filter.Eventually.of_forall fun g ↦
      φ.mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField hd g X)
    (Filter.Eventually.of_forall fun g ↦
      φ.mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField hd g Y)
  rw [φ.groupLieAlgebraMap_apply J, GroupLieAlgebra.bracket_def X Y, GroupLieAlgebra.bracket_def]
  rw [map_one] at h
  exact h

end MonoidHom
