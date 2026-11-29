/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Analysis.Complex.Determinant

/-!
# Orientations of the two Schottky sheets

The conjugating sheet swap reverses the canonical tangent orientation of the double.
The two native smooth sheet inclusions therefore pull this orientation back to opposite
orientations on the original bordered surface. Applying the outward-first convention
gives opposite tangent orientations on the common native boundary, identified by
`TauCeti.SchottkyDouble.boundaryInl_eq_inr`.
-/

public section

open Set Function TauCeti.Manifold.Orientation
open scoped ContDiff Manifold

namespace TauCeti.SchottkyDouble

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [HasGroupoid M borderedHolomorphicGroupoid]

local notation "A" => (borderedInterior M : Set M)ᶜ
local notation "oD" => complexManifoldOrientation ℂ (SchottkyDouble M)

/-- The sheet swap of a Schottky double reverses its canonical complex orientation at every
point, including the fixed seam. -/
theorem isOrientationReversingAt_swap (z : SchottkyDouble M) :
    IsOrientationReversingAt oD oD (DoubleAlong.swap A) z := by
  refine (isOrientationReversingAt_iff_of_coe_eq _ _ _ z Complex.conjCLE
    (hasMFDerivAt_swap z).mfderiv.symm).2 ?_
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  refine (Orientation.map_eq_neg_iff_det_neg _ _ (oD).card_eq).2 ?_
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0
  rw [Complex.det_conjCLE]
  norm_num

section NativeSheets

attribute [local instance] ClosedUpperHalfPlane.euclideanHalfSpaceChartedSpace
  ClosedUpperHalfPlane.isManifold_euclideanHalfSpace

local instance : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary M) := isManifold_boundary M

local notation "HS" => 𝓡∂ (1 + 1)
local notation "oD₂" =>
  (Manifold.Orientation.reindex (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2)) oD)

/-- With the native first-sheet orientation, the second-sheet inclusion reverses orientation.
The two inclusions are the original maps from the bordered surface into its double. -/
theorem isOrientationReversingAt_inr_of_isOrientationPreservingAt_inl
    {o : Manifold.Orientation HS M (Fin 2)} {x : M}
    (h : IsOrientationPreservingAt o oD₂ (DoubleAlong.inl A) x) :
    IsOrientationReversingAt o oD₂ (DoubleAlong.inr A) x := by
  have hswap := (isOrientationReversingAt_swap (DoubleAlong.inl A x)).reindex
    (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2))
  have hinr : DoubleAlong.inr A = DoubleAlong.swap A ∘ DoubleAlong.inl A :=
    funext fun y ↦ (DoubleAlong.swap_inl A y).symm
  rw [hinr]
  exact hswap.comp_preserving h

/-- The outward-induced tangent orientations of the two oriented original sheets are opposite
on their common native boundary. Each sheet orientation is specified by preservation under
its inclusion into the complex-oriented double. -/
theorem boundaryOrientation_inr_eq_neg_inl (o₁ o₂ : Manifold.Orientation HS M (Fin 2))
    (h₁ : ∀ x, IsOrientationPreservingAt o₁ oD₂ (DoubleAlong.inl A) x)
    (h₂ : ∀ x, IsOrientationPreservingAt o₂ oD₂ (DoubleAlong.inr A) x) :
    boundaryOrientation o₂ = -boundaryOrientation o₁ := by
  have heq : o₂ = -o₁ := by
    apply Manifold.Orientation.ext
    intro x
    have hrev := isOrientationReversingAt_inr_of_isOrientationPreservingAt_inl (h₁ x)
    have hp := (isOrientationPreservingAt_neg_left o₁ oD₂ (DoubleAlong.inr A) x).2 hrev
    obtain ⟨D, hD, h⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 (h₂ x)
    exact (Orientation.map _ D.toLinearEquiv).injective
      (h.trans (((isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ D hD).1 hp).symm))
  rw [heq, boundaryOrientation_neg]

/-- The two native sheet orientations exist, and induce opposite outward orientations on the
fixed seam. No compactness or connectedness assumption on the original surface is needed. -/
theorem exists_sheetOrientations :
    ∃ o₁ o₂ : Manifold.Orientation HS M (Fin 2),
      (∀ x, IsOrientationPreservingAt o₁ oD₂ (DoubleAlong.inl A) x) ∧
      (∀ x, IsOrientationPreservingAt o₂ oD₂ (DoubleAlong.inr A) x) ∧
      boundaryOrientation o₂ = -boundaryOrientation o₁ := by
  have hSmooth : ContMDiff HS 𝓘(ℝ, ℂ) 1 (DoubleAlong.inl A) :=
    (isSmoothEmbedding_inl_euclideanHalfSpace (n := 1) (by simp)).contMDiff
  have hInv (x : M) : (mfderiv HS 𝓘(ℝ, ℂ) (DoubleAlong.inl A) x).IsInvertible :=
    ⟨closedUpperHalfPlaneCoordinates.symm,
      (hasMFDerivAt_inl_euclideanHalfSpace x).mfderiv.symm⟩
  have hCard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let o₁ := (oD₂).pullback hSmooth hInv hCard
  have h₁ (x : M) := (oD₂).isOrientationPreservingAt_pullback hSmooth hInv hCard x
  refine ⟨o₁, -o₁, h₁, fun x ↦ ?_, boundaryOrientation_neg o₁⟩
  exact (isOrientationPreservingAt_neg_left o₁ oD₂ (DoubleAlong.inr A) x).2
    (isOrientationReversingAt_inr_of_isOrientationPreservingAt_inl (h₁ x))

end NativeSheets

end TauCeti.SchottkyDouble
