/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic

/-!
# Restricting directed scattering diagrams

At a cutoff where every active index is retained, a restriction computes the same
path products and has the same consistency condition. This allows consistency of an
order-finite union to be tested on bounded families of walls.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Restriction.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

noncomputable section

open Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {ι : Type*} (D : DirectedDiagram (d := d) h H ι)

/-- Retain the directed walls with indices in `s`. -/
def restrict (s : Set ι) : DirectedDiagram (d := d) h H s where
  wall j := D.wall j.val
  finite_active k := (D.finite_active k).preimage Subtype.val_injective.injOn

/-- A restricted wall keeps its support, normal and label. -/
@[simp]
theorem restrict_wall (s : Set ι) (j : s) : (D.restrict s).wall j = D.wall j.val := (rfl)

private def activeOfRestrict (s : Set ι) (k : ℕ) (j : (D.restrict s).active k) : D.active k :=
  ⟨j.val.val, by simpa only [mem_active, restrict_wall] using j.property⟩

/-- Restriction of a diagram forgets the deleted walls in a polygonal path. -/
def restrictLevelPath (s : Set ι) (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q WallComplement ((D.restrict s).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k) (D.activeOfRestrict s k)

/-- Forgetting walls retains the ambient positions of the vertices. -/
@[simp]
theorem restrictLevelPath_obj_val (s : Set ι) (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    ((D.restrictLevelPath s k).obj x).val = x.val := (rfl)

/-- Restricting a diagram while retaining every active wall preserves path products. -/
theorem levelPathProduct_restrict {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.restrict s).levelPathProduct k ((D.restrictLevelPath s k).mapPath p) =
      D.levelPathProduct k p := by
  rw [levelPathProduct_def, levelPathProduct_def]
  refine p.wallPathProduct_restrict (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k)
    (D.activeOfRestrict s k) ?_ ?_
  · intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun j : D.active k => j.val) hab))
  · intro j hj
    let a : s := ⟨j.val, hs j.property⟩
    have ha : a ∈ (D.restrict s).active k := by
      simpa only [mem_active, restrict_wall] using j.property
    exact (hj ⟨⟨a, ha⟩, rfl⟩).elim

private def activeToRestrict {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s) (j : D.active k) :
    (D.restrict s).active k := by
  refine ⟨⟨j.val, hs j.property⟩, ?_⟩
  simpa only [mem_active, restrict_wall] using j.property

/-- When all active walls are retained, the restricted and original diagrams are
consistent at exactly the same cutoffs. -/
theorem isLevelConsistent_restrict_iff {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s) :
    (D.restrict s).IsLevelConsistent k ↔ D.IsLevelConsistent k := by
  constructor
  · intro hD
    apply (D.isLevelConsistent_iff k).mpr
    intro x y p q
    rw [← D.levelPathProduct_restrict hs p, ← D.levelPathProduct_restrict hs q]
    exact hD.levelPathProduct_eq _ _
  · intro hD
    apply ((D.restrict s).isLevelConsistent_iff k).mpr
    intro x y p q
    let f := D.activeToRestrict hs
    let F : WallComplement ((D.restrict s).levelSupport k) ⥤q WallComplement (D.levelSupport k) :=
      WallComplement.restrictPrefunctor ((D.restrict s).levelSupport k) f
    have hf : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (congrArg (fun j => j.val.val) hab)
    have hsurj : Function.Surjective f :=
      fun j => ⟨D.activeOfRestrict s k j, Subtype.ext (Subtype.ext rfl)⟩
    have hprod {x y : WallComplement ((D.restrict s).levelSupport k)} (r : AdmissiblePLPath x y) :
        D.levelPathProduct k (F.mapPath r) = (D.restrict s).levelPathProduct k r := by
      rw [levelPathProduct_def, levelPathProduct_def]
      exact r.wallPathProduct_restrict
        (fun j : (D.restrict s).active k => h.realCharacter ((D.restrict s).wall j).normal)
        (fun j => projection k ((D.restrict s).wall j).label)
        ((D.restrict s).commute_projection_of_affineSpan_eq k) f hf
        (fun j hj => (hj (hsurj j)).elim)
    rw [← hprod p, ← hprod q]
    exact hD.levelPathProduct_eq _ _

end TauCeti.DirectedDiagram
