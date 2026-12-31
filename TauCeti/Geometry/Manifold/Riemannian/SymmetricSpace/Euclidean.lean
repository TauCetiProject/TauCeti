/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LocallySymmetric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Basic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Geodesic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Euclidean space as a Riemannian symmetric space

The point reflection `x ↦ 2 p - x` is a symmetry at `p` of a real inner product space `F`, so `F` is
a Riemannian symmetric space.

No other nonempty open subset of a finite-dimensional `F` is a Riemannian symmetric space for the
flat metric, because a Riemannian symmetric space is geodesically complete. All of them have
parallel curvature. So the punctured plane `ℝ² ∖ {0}` shows that `∇R = 0` does not make a connected
Riemannian manifold symmetric.

## Main results

* `TauCeti.isSymmetryAt_pointReflection` and
  `TauCeti.isRiemannianSymmetricSpace_innerProductSpace`: Euclidean space is symmetric, with
  symmetries the point reflections.
* `TauCeti.opens_eq_top_of_isRiemannianSymmetricSpace`: a nonempty open subset of Euclidean space
  which is a Riemannian symmetric space is the whole space.
* `TauCeti.hasParallelCurvature_opens`: an open subset of Euclidean space has parallel curvature.
* `TauCeti.not_isRiemannianSymmetricSpace_puncturedSpace`: `F ∖ {0}` is not symmetric if `F ≠ 0`.
-/

public section

open Bundle CovariantDerivative Manifold Set TopologicalSpace
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti

open TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The point reflection `x ↦ 2 p - x` is a symmetry of Euclidean space at `p`. -/
theorem isSymmetryAt_pointReflection (p : F) :
    RiemannianIsometry.IsSymmetryAt (I := 𝓘(ℝ, F))
      (AffineIsometryEquiv.pointReflection ℝ p).toRiemannianIsometry p where
  involutive x := by
    simpa using AffineIsometryEquiv.pointReflection_involutive (𝕜 := ℝ) p x
  apply_self := by simp
  mfderiv_apply v := by
    have h : ⇑(AffineIsometryEquiv.pointReflection ℝ p).toRiemannianIsometry =
        fun x ↦ (p + p) - x := funext fun x ↦ by
      simp only [AffineIsometryEquiv.coe_toRiemannianIsometry,
        AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      abel
    rw [h, mfderiv_eq_fderiv, fderiv_const_sub, fderiv_fun_id]
    -- The left side is `-id` conjugated by the identifications `NormedSpace.fromTangentSpace` of
    -- the tangent spaces with `F`, which are the identity by definition.
    rfl

/-- **Euclidean space is a Riemannian symmetric space.** -/
instance isRiemannianSymmetricSpace_innerProductSpace :
    IsRiemannianSymmetricSpace 𝓘(ℝ, F) F where
  exists_isSymmetryAt p := ⟨_, isSymmetryAt_pointReflection p⟩

variable [FiniteDimensional ℝ F]

/-- An open subset of Euclidean space has parallel curvature tensor for the flat metric. -/
theorem hasParallelCurvature_opens (U : Opens F) :
    (leviCivitaConnection 𝓘(ℝ, F) U).HasParallelCurvature :=
  (IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, F)) U).hasParallelCurvature
    (IsRiemannianSymmetricSpace.hasParallelCurvature 𝓘(ℝ, F) F)

/-- **A nonempty open subset of Euclidean space which is a Riemannian symmetric space for the flat
metric is the whole space.** -/
theorem opens_eq_top_of_isRiemannianSymmetricSpace {U : Opens F} [Nonempty U]
    [IsRiemannianSymmetricSpace 𝓘(ℝ, F) U] : U = ⊤ :=
  opens_eq_top_of_isGeodesicallyCompleteAt
    (IsRiemannianSymmetricSpace.isGeodesicallyCompleteAt 𝓘(ℝ, F) (Classical.arbitrary U))

/-- **The punctured space `F ∖ {0}` is not a Riemannian symmetric space** for the flat metric, if
`F ≠ 0`. Its curvature tensor is parallel, by `TauCeti.hasParallelCurvature_opens`. -/
theorem not_isRiemannianSymmetricSpace_puncturedSpace [Nontrivial F] :
    ¬ IsRiemannianSymmetricSpace 𝓘(ℝ, F) (puncturedSpace F) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  intro _
  have : Nonempty (puncturedSpace F) := ⟨⟨x, mem_puncturedSpace.mpr hx⟩⟩
  have h := opens_eq_top_of_isRiemannianSymmetricSpace (U := puncturedSpace F)
  exact mem_puncturedSpace.mp (h.ge (Opens.mem_top (0 : F))) rfl

/-- The punctured plane `ℝ² ∖ {0}` with its flat metric is connected and has parallel curvature,
but is not a Riemannian symmetric space. -/
example :
    let U := puncturedSpace (EuclideanSpace ℝ (Fin 2))
    ConnectedSpace U ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U).HasParallelCurvature ∧
      ¬ IsRiemannianSymmetricSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U :=
  ⟨isConnected_iff_connectedSpace.mp (by
      rw [coe_puncturedSpace]
      refine isConnected_compl_singleton_of_one_lt_rank ?_ 0
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num),
    hasParallelCurvature_opens _, not_isRiemannianSymmetricSpace_puncturedSpace⟩

end TauCeti
