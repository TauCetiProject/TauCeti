/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude Code
-/
module

import TauCeti.Combinatorics.Quiver.Symmetric
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Common

/-!
# All-order admissible paths in a directed scattering diagram

The compatible finite-order products determine a unique element of the completed group.
Projection recovers each cutoff product. The empty path gives the identity, concatenation
multiplies in reverse order, and reversal takes the inverse. Consistency makes the product
depend only on the endpoints.

Adapted from Mei at commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
See `DirectedDiagram/AffineTransport.lean` for the source paths.
-/

public noncomputable section
open CategoryTheory Set TauCeti.CompletedGroup TauCeti.WallComplement
namespace TauCeti.DirectedDiagram

section AllOrder
variable {Γ Λ R V L ι : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  {d : PositiveDegrees Γ} [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)

/-- Points avoiding every wall active at any cutoff. -/
abbrev Point := CommonWallComplement D.levelSupport

/-- Transport off-wall points and admissible segments along an equality of directed diagrams. -/
def castPoint {D₁ D₂ : DirectedDiagram (d := d) h H ι} (hD : D₁ = D₂) :
    D₁.Point ⥤q D₂.Point := hD ▸ Prefunctor.id D₁.Point

@[simp] theorem castPoint_refl : castPoint (D₁ := D) rfl = Prefunctor.id D.Point := (rfl)

@[simp] theorem castPoint_obj_val {D₁ D₂ : DirectedDiagram (d := d) h H ι} (hD : D₁ = D₂)
    (x : D₁.Point) : ((castPoint hD).obj x).val = x.val := by subst hD; rfl

/-- Projecting a path at order `l` and restricting to `k ≤ l` agrees with projecting at `k`. -/
@[simp] theorem mapPath_restrictPrefunctor_projectPrefunctor {x y : D.Point}
    (p : Quiver.Path x y) {k l : ℕ} (hkl : k ≤ l) :
    (restrictPrefunctor (D.levelSupport l) (Set.inclusion (D.active_mono hkl))).mapPath
        ((CommonWallComplement.projectPrefunctor l).mapPath p) =
      (CommonWallComplement.projectPrefunctor k).mapPath p := by
  rw [← Prefunctor.mapPath_comp_apply]
  -- Restricting the walls after projection at `l` is definitionally projection at `k`.
  rfl

/-- The completed path product along an all-order admissible path. -/
def pathProduct {x y : D.Point} (p : Quiver.Path x y) :
    d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ) :=
  ⟨fun k => D.levelPathProduct k ((CommonWallComplement.projectPrefunctor k).mapPath p),
    (mem_completedGroup_iff _ _).mpr fun k l hkl => by
      have hp := D.truncationMap_levelPathProduct hkl
        ((CommonWallComplement.projectPrefunctor l).mapPath p)
      rwa [D.mapPath_restrictPrefunctor_projectPrefunctor p hkl] at hp⟩
/-- Projection to order `k` computes the product of the projected path. -/
@[simp] theorem projection_pathProduct (k : ℕ) {x y : D.Point} (p : Quiver.Path x y) :
    projection k (D.pathProduct p) =
      D.levelPathProduct k ((CommonWallComplement.projectPrefunctor k).mapPath p) := by
  rw [projection_apply]; rfl

/-- The constant path has identity product. -/
@[simp] theorem pathProduct_nil (x : D.Point) :
    D.pathProduct (Quiver.Path.nil : Quiver.Path x x) = 1 := by
  apply CompletedGroup.ext
  intro k
  simp

/-- Concatenation multiplies path products with the later path on the left. -/
@[simp] theorem pathProduct_comp {x y z : D.Point} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p := by
  apply CompletedGroup.ext
  intro k
  simp

/-- Reversing a path inverts its product. -/
@[simp] theorem pathProduct_reverse {x y : D.Point} (p : Quiver.Path x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ := by
  apply CompletedGroup.ext
  intro k
  simp [Prefunctor.mapPath_reverse]

/-- Transport-equivalent diagrams give equal products between matching ambient points. -/
theorem TransportEquiv.pathProduct_eq {κ : Type*} {D : DirectedDiagram (d := d) h H ι}
    {F : DirectedDiagram (d := d) h H κ} (hDF : D.TransportEquiv F)
    {x y : D.Point} {u v : F.Point} (p : Quiver.Path x y) (q : Quiver.Path u v)
    (hx : x.val = u.val) (hy : y.val = v.val) : D.pathProduct p = F.pathProduct q := by
  apply CompletedGroup.ext
  intro k
  rw [projection_pathProduct, projection_pathProduct]
  exact (D.levelTransportEquiv_iff F k).mp ((D.transportEquiv_iff F).mp hDF k) _ _ hx hy

/-- In a consistent diagram all paths with the same endpoints have equal products. -/
theorem IsConsistent.pathProduct_eq {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) {x y : D.Point} (p q : Quiver.Path x y) :
    D.pathProduct p = D.pathProduct q :=
  (D.transportEquiv_self_iff.mpr hD).pathProduct_eq p q rfl rfl

end AllOrder
end TauCeti.DirectedDiagram
