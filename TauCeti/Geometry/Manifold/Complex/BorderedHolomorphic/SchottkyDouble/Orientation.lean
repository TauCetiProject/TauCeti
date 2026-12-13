/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Orientations of the two Schottky sheets

The conjugating sheet swap reverses the canonical tangent orientation of the double.
The two native smooth sheet inclusions therefore pull this orientation back to opposite
orientations on the original bordered surface. Applying the outward-first convention
gives opposite tangent orientations on the common native boundary, identified by
`TauCeti.SchottkyDouble.boundaryInl_eq_inr`.

## Main declarations

* `TauCeti.SchottkyDouble.complexOrientationFinTwo`: the complex orientation of the double,
  indexed by `Fin 2` like the orientations of the original surface; at every point it is
  `Complex.orientation` (`TauCeti.SchottkyDouble.orientationAt_complexOrientationFinTwo`).
* `TauCeti.SchottkyDouble.sheetOrientation`: the orientation of the original surface pulled
  back along the first sheet inclusion; `TauCeti.SchottkyDouble.eq_sheetOrientation_iff` and
  `TauCeti.SchottkyDouble.eq_neg_sheetOrientation_iff` characterise it and its opposite.
* `TauCeti.SchottkyDouble.eq_neg_of_isOrientationPreservingAt_inl_inr`: orientations preserved
  by the first and by the second sheet inclusion are opposite.
* `TauCeti.SchottkyDouble.boundaryOrientation_inr_eq_neg_inl`: they induce opposite outward
  orientations on the common boundary.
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
  rw [Complex.conjCLE_toLinearEquiv, Complex.det_conjAe]
  norm_num

variable (M) in
/-- The canonical complex orientation of the Schottky double, indexed by `Fin 2`, the index type
of orientations of the native half-space model of the original surface. -/
noncomputable def complexOrientationFinTwo :
    Manifold.Orientation 𝓘(ℝ, ℂ) (SchottkyDouble M) (Fin 2) :=
  Manifold.Orientation.reindex (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2)) oD

/-- The complex orientation of the double indexed by `Fin 2` is the reindexed complex
orientation. -/
theorem complexOrientationFinTwo_def :
    complexOrientationFinTwo M =
      Manifold.Orientation.reindex (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2)) oD :=
  (rfl)

/-- At every point, the complex orientation of the double indexed by `Fin 2` is the standard
orientation `Complex.orientation` of the tangent space `ℂ`. -/
@[simp]
theorem orientationAt_complexOrientationFinTwo (z : SchottkyDouble M) :
    (complexOrientationFinTwo M).orientationAt z = Complex.orientation :=
  orientationAt_reindex_complexManifoldOrientation_complex _ z

/-- The sheet swap reverses the complex orientation of the double indexed by `Fin 2`. -/
theorem isOrientationReversingAt_swap_complexOrientationFinTwo (z : SchottkyDouble M) :
    IsOrientationReversingAt (complexOrientationFinTwo M) (complexOrientationFinTwo M)
      (DoubleAlong.swap A) z :=
  (isOrientationReversingAt_swap z).reindex _

section NativeSheets

attribute [local instance] ClosedUpperHalfPlane.euclideanHalfSpaceChartedSpace
  ClosedUpperHalfPlane.isManifold_euclideanHalfSpace

local instance : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary M) := isManifold_boundary M

local notation "HS" => 𝓡∂ (1 + 1)
local notation "oF" => complexOrientationFinTwo M

/-- If the first-sheet inclusion preserves `o` at `x`, then the second-sheet inclusion reverses
`o` at `x`. The two inclusions are the original maps from the bordered surface into its double. -/
theorem isOrientationReversingAt_inr_of_isOrientationPreservingAt_inl
    {o : Manifold.Orientation HS M (Fin 2)} {x : M}
    (h : IsOrientationPreservingAt o oF (DoubleAlong.inl A) x) :
    IsOrientationReversingAt o oF (DoubleAlong.inr A) x := by
  have hinr : DoubleAlong.inr A = DoubleAlong.swap A ∘ DoubleAlong.inl A :=
    funext fun y ↦ (DoubleAlong.swap_inl A y).symm
  rw [hinr]
  exact (isOrientationReversingAt_swap_complexOrientationFinTwo _).comp_preserving h

/-- If the first-sheet inclusion preserves `o`, then the second-sheet inclusion preserves `-o`. -/
theorem isOrientationPreservingAt_neg_inr_of_isOrientationPreservingAt_inl
    {o : Manifold.Orientation HS M (Fin 2)} {x : M}
    (h : IsOrientationPreservingAt o oF (DoubleAlong.inl A) x) :
    IsOrientationPreservingAt (-o) oF (DoubleAlong.inr A) x :=
  (isOrientationPreservingAt_neg_left o oF (DoubleAlong.inr A) x).2
    (isOrientationReversingAt_inr_of_isOrientationPreservingAt_inl h)

/-- **The two sheet orientations are opposite.** An orientation of the original surface preserved
by the second sheet inclusion is the opposite of one preserved by the first. -/
theorem eq_neg_of_isOrientationPreservingAt_inl_inr {o₁ o₂ : Manifold.Orientation HS M (Fin 2)}
    (h₁ : ∀ x, IsOrientationPreservingAt o₁ oF (DoubleAlong.inl A) x)
    (h₂ : ∀ x, IsOrientationPreservingAt o₂ oF (DoubleAlong.inr A) x) :
    o₂ = -o₁ :=
  Manifold.Orientation.ext fun x ↦ (h₂ x).orientationAt_eq_left
    (isOrientationPreservingAt_neg_inr_of_isOrientationPreservingAt_inl (h₁ x))

/-- The outward-induced tangent orientations of the two oriented original sheets are opposite
on their common native boundary. Each sheet orientation is specified by preservation under
its inclusion into the complex-oriented double. -/
theorem boundaryOrientation_inr_eq_neg_inl {o₁ o₂ : Manifold.Orientation HS M (Fin 2)}
    (h₁ : ∀ x, IsOrientationPreservingAt o₁ oF (DoubleAlong.inl A) x)
    (h₂ : ∀ x, IsOrientationPreservingAt o₂ oF (DoubleAlong.inr A) x) :
    boundaryOrientation o₂ = -boundaryOrientation o₁ := by
  rw [eq_neg_of_isOrientationPreservingAt_inl_inr h₁ h₂, boundaryOrientation_neg]

variable (M) in
/-- The first-sheet orientation of the original surface: the pullback of the complex orientation
of the double along the first sheet inclusion. No compactness or connectedness assumption on the
surface is needed. -/
noncomputable def sheetOrientation : Manifold.Orientation HS M (Fin 2) :=
  (complexOrientationFinTwo M).pullback
    (isSmoothEmbedding_inl_euclideanHalfSpace (n := 1) (by simp)).contMDiff
    isInvertible_mfderiv_inl_euclideanHalfSpace
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- The first-sheet orientation is the pullback of the complex orientation of the double along the
first sheet inclusion. -/
theorem sheetOrientation_def :
    sheetOrientation M = (complexOrientationFinTwo M).pullback
      (isSmoothEmbedding_inl_euclideanHalfSpace (n := 1) (by simp)).contMDiff
      isInvertible_mfderiv_inl_euclideanHalfSpace
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]) :=
  (rfl)

/-- The first sheet inclusion preserves orientation from the first-sheet orientation. -/
@[simp]
theorem isOrientationPreservingAt_inl_sheetOrientation (x : M) :
    IsOrientationPreservingAt (sheetOrientation M) oF (DoubleAlong.inl A) x :=
  Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

/-- The second sheet inclusion reverses orientation from the first-sheet orientation. -/
@[simp]
theorem isOrientationReversingAt_inr_sheetOrientation (x : M) :
    IsOrientationReversingAt (sheetOrientation M) oF (DoubleAlong.inr A) x :=
  isOrientationReversingAt_inr_of_isOrientationPreservingAt_inl
    (isOrientationPreservingAt_inl_sheetOrientation x)

/-- The second sheet inclusion preserves orientation from the opposite of the first-sheet
orientation. `simp` proves this from `isOrientationReversingAt_inr_sheetOrientation`. -/
theorem isOrientationPreservingAt_inr_neg_sheetOrientation (x : M) :
    IsOrientationPreservingAt (-sheetOrientation M) oF (DoubleAlong.inr A) x :=
  isOrientationPreservingAt_neg_inr_of_isOrientationPreservingAt_inl
    (isOrientationPreservingAt_inl_sheetOrientation x)

/-- The first-sheet orientation is the unique orientation of the original surface preserved by the
first sheet inclusion at every point. -/
theorem eq_sheetOrientation_iff {o : Manifold.Orientation HS M (Fin 2)} :
    o = sheetOrientation M ↔ ∀ x, IsOrientationPreservingAt o oF (DoubleAlong.inl A) x :=
  Manifold.Orientation.eq_pullback_iff _ _ _ _

/-- The opposite of the first-sheet orientation is the unique orientation of the original surface
preserved by the second sheet inclusion at every point. -/
theorem eq_neg_sheetOrientation_iff {o : Manifold.Orientation HS M (Fin 2)} :
    o = -sheetOrientation M ↔ ∀ x, IsOrientationPreservingAt o oF (DoubleAlong.inr A) x :=
  ⟨fun h ↦ h ▸ isOrientationPreservingAt_inr_neg_sheetOrientation,
    fun h ↦ eq_neg_of_isOrientationPreservingAt_inl_inr
      isOrientationPreservingAt_inl_sheetOrientation h⟩

end NativeSheets

end TauCeti.SchottkyDouble
