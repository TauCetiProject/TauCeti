/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Map
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars

/-!
# Restriction of scalars for directed walls

Restricting scalars in directed wall spaces `H` over a commutative `ℚ`-algebra `R` to a smaller
`ℚ`-algebra `K` leaves the underlying sets unchanged, and the scalar-tower comparison of completed
BCH groups identifies the rational wall groups. Thus a directed wall for `H` restricts to one for
`H.restrictScalars K` (`DirectedWall.restrictScalars`), with mutual inverse
`DirectedWall.ofRestrictScalars`. Composing with `DirectedWall.map` yields cross-ring coefficient
changes (`DirectedWall.mapRestrictScalars`) along any `K`-linear fixed-degree graded Lie
homomorphism preserving the restricted wall spaces, keeping normals, rays, supports, incomingness
and outgoingness.

For the wall-crossing formalism see Kontsevich and Soibelman,
[arXiv:1303.3253v2](https://arxiv.org/abs/1303.3253v2), §2.1.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/RestrictScalars.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, copyright 2026 Mei contributors,
author: Claude Code). Coefficient ring changes follow T. Mandel, *Scattering diagrams, theta
functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Example 2.1(i).
-/

public section

noncomputable section

namespace TauCeti.DirectedWall

variable {Γ Λ K R V L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing K] [CommRing R] [Algebra ℚ K] [Algebra ℚ R] [SMul K R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra K L] [LieAlgebra ℚ L]
  [IsScalarTower K R L] [IsScalarTower ℚ K L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

section Restrict

variable (K) in
/-- Regard a directed wall as a wall for `H.restrictScalars K`, keeping normal, ray and support
and transporting the label by the inverse scalar-tower comparison. -/
def restrictScalars (W : DirectedWall (d := d) h H) :
    DirectedWall (d := d) h (H.restrictScalars K) :=
  { W with
    label := (d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ).symm W.label
    label_mem := (H.completedBCHRestrictScalarsTransEquiv_mem_wallGroup_iff d W.ray W.normal _).mp
      (by rw [MulEquiv.apply_symm_apply]; exact W.label_mem) }

/-- Regard a directed wall for `H.restrictScalars K` as a wall for `H`. -/
def ofRestrictScalars (W : DirectedWall (d := d) h (H.restrictScalars K)) :
    DirectedWall (d := d) h H :=
  { W with
    label := d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ W.label
    label_mem :=
      (H.completedBCHRestrictScalarsTransEquiv_mem_wallGroup_iff d W.ray W.normal _).mpr
        W.label_mem }

variable (W : DirectedWall (d := d) h H) (W' : DirectedWall (d := d) h (H.restrictScalars K))

@[simp] theorem restrictScalars_normal : (W.restrictScalars K).normal = W.normal := (rfl)
@[simp] theorem restrictScalars_ray : (W.restrictScalars K).ray = W.ray := (rfl)
@[simp] theorem restrictScalars_support : (W.restrictScalars K).support = W.support := (rfl)
@[simp] theorem restrictScalars_direction : (W.restrictScalars K).direction = W.direction := by
  simp only [direction_def, restrictScalars_ray]
@[simp] theorem restrictScalars_label :
    (W.restrictScalars K).label =
      (d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ).symm W.label := (rfl)

@[simp] theorem ofRestrictScalars_normal : W'.ofRestrictScalars.normal = W'.normal := (rfl)
@[simp] theorem ofRestrictScalars_ray : W'.ofRestrictScalars.ray = W'.ray := (rfl)
@[simp] theorem ofRestrictScalars_support : W'.ofRestrictScalars.support = W'.support := (rfl)
@[simp] theorem ofRestrictScalars_direction : W'.ofRestrictScalars.direction = W'.direction := by
  simp only [direction_def, ofRestrictScalars_ray]
@[simp] theorem ofRestrictScalars_label :
    W'.ofRestrictScalars.label =
      d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ W'.label := (rfl)

@[simp] theorem ofRestrictScalars_restrictScalars : (W.restrictScalars K).ofRestrictScalars = W :=
  DirectedWall.ext rfl rfl rfl (MulEquiv.apply_symm_apply _ _)

@[simp] theorem restrictScalars_ofRestrictScalars : W'.ofRestrictScalars.restrictScalars K = W' :=
  DirectedWall.ext rfl rfl rfl (MulEquiv.symm_apply_apply _ _)

/-- A wall is active at the same levels after scalar restriction. -/
theorem projection_restrictScalars_label_eq_one_iff (k : ℕ) :
    CompletedGroup.projection k (W.restrictScalars K).label = 1 ↔
      CompletedGroup.projection k W.label = 1 := by
  rw [restrictScalars_label, PositiveDegrees.projection_completedBCHRestrictScalarsTransEquiv_symm]
  -- PositiveDegrees.bchTower_obj identifies the level with its underlying BCH group.
  exact EmbeddingLike.map_eq_one_iff

@[simp] theorem incoming_restrictScalars_iff : (W.restrictScalars K).Incoming ↔ W.Incoming := by
  simp only [incoming_iff, restrictScalars_ray, restrictScalars_support]
@[simp] theorem outgoing_restrictScalars_iff : (W.restrictScalars K).Outgoing ↔ W.Outgoing := by
  simp only [outgoing_iff, restrictScalars_ray, restrictScalars_support]
/-- Restriction of scalars preserves and reflects full hyperplanes. -/
@[simp] theorem isFullHyperplane_restrictScalars_iff :
    (W.restrictScalars K).IsFullHyperplane ↔ W.IsFullHyperplane := by
  simp only [isFullHyperplane_iff, restrictScalars_normal, restrictScalars_support]
/-- Undoing a restriction of scalars preserves and reflects full hyperplanes. -/
@[simp] theorem isFullHyperplane_ofRestrictScalars_iff :
    W'.ofRestrictScalars.IsFullHyperplane ↔ W'.IsFullHyperplane := by
  simp only [isFullHyperplane_iff, ofRestrictScalars_normal, ofRestrictScalars_support]

end Restrict

section Map

variable {S L' : Type*} [CommRing S] [Algebra ℚ S] [SMul K S]
  [LieRing L'] [LieAlgebra S L'] [LieAlgebra K L'] [LieAlgebra ℚ L']
  [IsScalarTower K S L'] [IsScalarTower ℚ K L'] [IsScalarTower ℚ S L']
  {ℳ : Γ → Submodule S L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
  {H' : DirectedWallSpaces ρ ℳ}
  (f : GradedLieHom (PositiveDegreeMap.id d) (fun n => (ℒ n).restrictScalars K)
    (fun n => (ℳ n).restrictScalars K))
  (hf : ∀ n m, ∀ x ∈ (H.restrictScalars K).wall n m, f x ∈ (H'.restrictScalars K).wall n m)
  (W : DirectedWall (d := d) h H)

/-- Change the coefficient ring of a directed wall along a `K`-linear fixed-degree graded Lie
homomorphism `f` preserving the restricted wall spaces. -/
def mapRestrictScalars : DirectedWall (d := d) h H' :=
  ((W.restrictScalars K).map f hf).ofRestrictScalars

@[simp] theorem mapRestrictScalars_normal :
    (W.mapRestrictScalars f hf).normal = W.normal := by simp [mapRestrictScalars]
@[simp] theorem mapRestrictScalars_ray :
    (W.mapRestrictScalars f hf).ray = W.ray := by simp [mapRestrictScalars]
@[simp] theorem mapRestrictScalars_support :
    (W.mapRestrictScalars f hf).support = W.support := by simp [mapRestrictScalars]
@[simp] theorem mapRestrictScalars_direction :
    (W.mapRestrictScalars f hf).direction = W.direction := by simp [mapRestrictScalars]

/-- The label is transported by `f.restrictScalars ℚ` through the two scalar-tower comparisons. -/
@[simp]
theorem mapRestrictScalars_label :
    (W.mapRestrictScalars f hf).label =
      d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℳ
        ((f.restrictScalars ℚ).completedMap
          ((d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ).symm W.label)) := by
  simp [mapRestrictScalars]

/-- Expressed through `f.completedMap`, the label change passes from `ℚ` to `R`, restricts to `K`,
applies `f.completedMap`, lifts to `S`, and restricts back to `ℚ`. -/
theorem mapRestrictScalars_label_eq :
    (W.mapRestrictScalars f hf).label =
      (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℳ).symm
        (d.completedBCHRestrictScalarsEquiv (R := K) ℳ
          (f.completedMap
            ((d.completedBCHRestrictScalarsEquiv (R := K) ℒ).symm
              (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ W.label)))) := by
  rw [mapRestrictScalars_label, PositiveDegrees.completedBCHRestrictScalarsTransEquiv_apply,
    PositiveDegrees.completedBCHRestrictScalarsTransEquiv_symm_apply]
  have hcomm := DFunLike.congr_fun (f.completedMap_restrictScalars (R := ℚ))
    ((d.completedBCHRestrictScalarsEquiv (R := ℚ) (fun n => (ℒ n).restrictScalars K)).symm
      ((d.completedBCHRestrictScalarsEquiv (R := K) ℒ).symm
        (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ W.label)))
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hcomm
  rw [hcomm]

@[simp] theorem restrictScalars_mapRestrictScalars :
    (W.mapRestrictScalars f hf).restrictScalars K = (W.restrictScalars K).map f hf := by
  simpa only [mapRestrictScalars] using
    ((W.restrictScalars K).map f hf).restrictScalars_ofRestrictScalars

@[simp] theorem incoming_mapRestrictScalars_iff :
    (W.mapRestrictScalars f hf).Incoming ↔ W.Incoming := by
  simp only [incoming_iff, mapRestrictScalars_ray, mapRestrictScalars_support]
@[simp] theorem outgoing_mapRestrictScalars_iff :
    (W.mapRestrictScalars f hf).Outgoing ↔ W.Outgoing := by
  simp only [outgoing_iff, mapRestrictScalars_ray, mapRestrictScalars_support]
/-- Changing the coefficient ring preserves and reflects full hyperplanes. -/
@[simp] theorem isFullHyperplane_mapRestrictScalars_iff :
    (W.mapRestrictScalars f hf).IsFullHyperplane ↔ W.IsFullHyperplane := by
  simp only [isFullHyperplane_iff, mapRestrictScalars_normal, mapRestrictScalars_support]

end Map

end TauCeti.DirectedWall
