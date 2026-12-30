/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.AffineTransport
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Map
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction

/-!
# Functoriality of the equivalence of directed diagrams

Fixed-degree coefficient maps and compatible affine coordinate changes preserve equivalence of
directed diagrams, consistent or not. Under a coordinate change, equivalence at a target order `k`
needs equivalence at a source order covering the cutoff modulus of `k`. Walls may become inactive
after such a change, and then more paths are admissible than before; products along the new paths
are recovered from nearby paths admissible for the original diagrams.

For transport equivalence of consistent diagrams, see `DirectedDiagram.LevelTransportEquiv.map`
and `DirectedDiagram.LevelTransportEquiv.image`.
-/

public section

open Set TauCeti.CompletedGroup TauCeti.WallComplement

namespace TauCeti.DirectedDiagram

section Map

variable {Γ Λ R V ι κ L L' : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {d : PositiveDegrees Γ} {i : Λ →+ V} {h : Toric.IsIntegralLattice i}
  {ℒ : Γ → Submodule R L} {ℳ : Γ → Submodule R L'}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ]
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ ℳ}
  {D : DirectedDiagram (d := d) h H ι} {E : DirectedDiagram (d := d) h H κ} {k : ℕ}

/-- Changing coefficients preserves order-`k` equivalence. -/
theorem LevelEquivalent.map (hDE : D.LevelEquivalent E k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).LevelEquivalent (E.map f hf) k := by
  refine levelEquivalent_of_forall_common (X := Sum.elim (D.levelSupport k) (E.levelSupport k))
    (by rintro (j | j); exacts [(D.wall j).isConvexPolyhedron, (E.wall j).isConvexPolyhedron])
    (by
      rintro (j | j)
      exacts [(D.wall j).finrank_direction_add_one, (E.wall j).finrank_direction_add_one])
    fun _ _ _ _ _ _ p q r hpr hqr => ?_
  obtain ⟨_, _, p', -, -, hp'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inl (W' := D.levelSupport k) rfl r
  obtain ⟨_, _, q', -, -, hq'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inr (W' := E.levelSupport k) rfl r
  rw [levelPathProduct_eq_of_map_vertices_eq rfl p ((D.mapLevelPath f hf k).mapPath p')
      (by simp [hpr, ← hp', Function.comp_def]),
    levelPathProduct_eq_of_map_vertices_eq rfl q ((E.mapLevelPath f hf k).mapPath q')
      (by simp [hqr, ← hq', Function.comp_def]),
    ← D.map_levelPathProduct, ← E.map_levelPathProduct,
    hDE.levelPathProduct_eq p' q' (hp'.trans hq'.symm)]

/-- Changing coefficients preserves equivalence. -/
theorem Equivalent.map (hDE : D.Equivalent E) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).Equivalent (E.map f hf) :=
  (equivalent_iff _ _).mpr fun k => (hDE.levelEquivalent k).map f hf

end Map

section Image

variable {Γ Γ' Λ Λ' R V V' L L' ι κ : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [DecidableEq Γ] [DecidableEq Γ'] [AddCommGroup Λ] [AddCommGroup Λ'] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'}
  {d : PositiveDegrees Γ} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i : Λ →+ V} {i' : Λ' →+ V'} {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
  {D : DirectedDiagram (d := d) h H ι} {F : DirectedDiagram (d := d) h H κ} {k a : ℕ}

/-- Equivalence at a source order covering the cutoff modulus of `k` gives equivalence of the
transported diagrams at order `k`. -/
theorem LevelEquivalent.image (hDF : D.LevelEquivalent F a) (e : Toric.IntegralAffineEquiv h h')
    (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv)
    (ha : E.degreeMap.modulus k ≤ a) :
    (D.image e E hE).LevelEquivalent (F.image e E hE) k := by
  let W := Sum.elim (D.levelSupport a) (F.levelSupport a)
  let X : D.active a ⊕ F.active a → Set V' :=
    Sum.elim (fun j => ((D.image e E hE).wall j).support) fun j => ((F.image e E hE).wall j).support
  have hback (s : D.active a ⊕ F.active a) :
      W (Equiv.refl _ s) = e.symm.toContinuousAffineEquiv '' X s := by
    rcases s with j | j <;>
      simp [W, X, Toric.IntegralAffineEquiv.symm_toAffineEquiv,
        Set.preimage_image_eq _ e.toAffineEquiv.injective]
  refine levelEquivalent_of_forall_common (X := X)
    (by
      rintro (j | j)
      exacts [DirectedWall.isConvexPolyhedron _, DirectedWall.isConvexPolyhedron _])
    (by
      rintro (j | j)
      exacts [DirectedWall.finrank_direction_add_one _, DirectedWall.finrank_direction_add_one _])
    fun _ _ _ _ _ _ p q r hpr hqr => ?_
  -- Pull the common path back to the source coordinates.
  let r' :=
    (e.symm.toContinuousAffineEquiv.wallComplementMapPrefunctor (Equiv.refl _) hback).mapPath r
  have hr' : r'.vertices.map WallComplement.val =
      (r.vertices.map WallComplement.val).map e.symm := by
    simp [r', Function.comp_def]
  obtain ⟨_, _, p', -, -, hp'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inl (W' := D.levelSupport a) rfl r'
  obtain ⟨_, _, q', -, -, hq'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inr (W' := F.levelSupport a) rfl r'
  have hforth (l : List V') : (l.map e.symm).map e = l := by
    simp [Function.comp_def, Toric.IntegralAffineEquiv.symm_toAffineEquiv]
  have hp₁ : ((D.imageLevelPath e E hE k ha).mapPath p').vertices.map WallComplement.val =
      (p'.vertices.map WallComplement.val).map e := by simp [Function.comp_def]
  have hq₁ : ((F.imageLevelPath e E hE k ha).mapPath q').vertices.map WallComplement.val =
      (q'.vertices.map WallComplement.val).map e := by simp [Function.comp_def]
  rw [levelPathProduct_eq_of_map_vertices_eq rfl p ((D.imageLevelPath e E hE k ha).mapPath p')
      (by rw [hp₁, hp', hr', hforth, hpr]),
    levelPathProduct_eq_of_map_vertices_eq rfl q ((F.imageLevelPath e E hE k ha).mapPath q')
      (by rw [hq₁, hq', hr', hforth, hqr]),
    levelPathProduct_image, levelPathProduct_image,
    hDF.levelPathProduct_eq p' q' (hp'.trans hq'.symm)]

/-- Coordinate changes preserve equivalence, without matching the degree functions. -/
theorem Equivalent.image (hDF : D.Equivalent F) (e : Toric.IntegralAffineEquiv h h')
    (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv) :
    (D.image e E hE).Equivalent (F.image e E hE) :=
  (equivalent_iff _ _).mpr fun k =>
    (hDF.levelEquivalent (E.degreeMap.modulus k)).image e E hE le_rfl

end Image

end TauCeti.DirectedDiagram
