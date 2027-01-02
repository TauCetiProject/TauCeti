/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic

/-!
# Changing the coefficients of directed walls

A graded Lie homomorphism over the identity degree map carries completed wall labels to
completed wall labels when it preserves the homogeneous wall spaces. This construction keeps
the support, ray and coorientation, including when the image label becomes the identity.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/Map.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.DirectedWall

variable {Γ Λ R V L L' L'' : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {d : PositiveDegrees Γ} {i : Λ →+ V} {h : Toric.IsIntegralLattice i}
  {ℒ : Γ → Submodule R L} {ℳ : Γ → Submodule R L'} {ℋ : Γ → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ ℳ} {H'' : DirectedWallSpaces ρ ℋ}
  (W : DirectedWall (d := d) h H)
  (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
  (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m)

/-- Apply a fixed-degree coefficient map to a directed wall's completed label. -/
def map : DirectedWall (d := d) h H' where
  normal := W.normal
  normal_ne_zero := W.normal_ne_zero
  ray := W.ray
  normal_direction := W.normal_direction
  support := W.support
  support_nonempty := W.support_nonempty
  rational_support := W.rational_support
  direction_support := W.direction_support
  label := (f.restrictScalars ℚ).completedMap W.label
  label_mem := by
    refine DirectedWallSpaces.completedMap_mem_wallGroup (f.restrictScalars ℚ) (fun x hx => ?_)
      W.label_mem
    simpa only [DirectedWallSpaces.restrictScalars_raySubmodule, Submodule.restrictScalars_mem,
      GradedLieHom.restrictScalars_apply] using
      H.map_mem_raySubmodule H' f id (fun _ hn => hn) (fun n _ => hf n W.normal)
        (by simpa only [DirectedWallSpaces.restrictScalars_raySubmodule,
          Submodule.restrictScalars_mem] using hx)

/-- Changing coefficients preserves the wall support. -/
@[simp]
theorem map_support : (W.map f hf).support = W.support := (rfl)

/-- Changing coefficients preserves the wall's integral conormal. -/
@[simp]
theorem map_normal : (W.map f hf).normal = W.normal := (rfl)

/-- Changing coefficients preserves the wall's degree ray. -/
@[simp]
theorem map_ray : (W.map f hf).ray = W.ray := (rfl)

/-- The mapped label is obtained by the induced homomorphism of completed BCH groups. -/
@[simp]
theorem map_label : (W.map f hf).label = (f.restrictScalars ℚ).completedMap W.label := (rfl)

/-- Changing coefficients preserves the projected degree direction. -/
@[simp]
theorem map_direction : (W.map f hf).direction = W.direction := by
  simp only [direction_def, map_ray]

/-- Incomingness is invariant under a fixed-degree change of coefficients. -/
@[simp]
theorem incoming_map_iff : (W.map f hf).Incoming ↔ W.Incoming := by
  simp only [incoming_iff, map_support, map_ray]

/-- Outgoingness is invariant under a fixed-degree change of coefficients. -/
@[simp]
theorem outgoing_map_iff : (W.map f hf).Outgoing ↔ W.Outgoing := by
  simp only [outgoing_iff, map_support, map_ray]

/-- Changing coefficients preserves and reflects full hyperplanes. -/
@[simp]
theorem isFullHyperplane_map_iff : (W.map f hf).IsFullHyperplane ↔ W.IsFullHyperplane := by
  simp only [isFullHyperplane_iff, map_support, map_normal]

/-- The identity on coefficients fixes every directed wall. -/
@[simp]
theorem map_id : W.map (GradedLieHom.id ℒ) (fun _ _ _ hx => by simpa using hx) = W := by
  have he : (GradedLieHom.id (d := d) ℒ).restrictScalars ℚ = GradedLieHom.id _ := by
    ext x
    simp
  apply DirectedWall.ext <;> simp [he]

/-- Changing coefficients twice agrees with any fixed-degree map acting as their composite. -/
theorem map_map (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (hg : ∀ n m, ∀ x ∈ H'.wall n m, g x ∈ H''.wall n m)
    (k : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hk : ∀ x, k x = g (f x)) :
    (W.map f hf).map g hg = W.map k
      (fun n m x hx => hk x ▸ hg n m (f x) (hf n m x hx)) := by
  apply DirectedWall.ext
  · simp
  · simp
  · simp
  · simp only [map_label]
    rw [← MonoidHom.comp_apply, ← GradedLieHom.completedMap_comp]
    congr 1
    exact GradedLieHom.completedMap_congr _ _ (by
      simpa only [GradedLieHom.comp_apply, GradedLieHom.restrictScalars_apply] using
        fun x => (hk x).symm)

end TauCeti.DirectedWall
