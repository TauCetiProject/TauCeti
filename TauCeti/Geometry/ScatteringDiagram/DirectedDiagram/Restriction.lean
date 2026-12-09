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

/-- The active indices of a restriction are the preimage of the original active indices. -/
@[simp]
theorem active_restrict (s : Set ι) (k : ℕ) :
    (D.restrict s).active k = Subtype.val ⁻¹' D.active k := by
  ext j
  simp only [mem_preimage, mem_active, restrict_wall]

private def activeOfRestrict (s : Set ι) (k : ℕ) (j : (D.restrict s).active k) : D.active k :=
  ⟨j.val.val, by simpa only [active_restrict, mem_preimage] using j.property⟩

private def activeRestrictEquiv {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s) :
    (D.restrict s).active k ≃ D.active k where
  toFun := D.activeOfRestrict s k
  invFun j :=
    ⟨⟨j.val, hs j.property⟩, by simpa only [active_restrict, mem_preimage] using j.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem restrict_wall_activeRestrictEquiv {s : Set ι} {k : ℕ}
    (hs : D.active k ⊆ s) (j : (D.restrict s).active k) :
    (D.restrict s).wall j = D.wall (D.activeRestrictEquiv hs j) :=
  D.restrict_wall s j.val

/-- Restriction of a diagram forgets the deleted walls in a polygonal path. -/
def restrictLevelPath (s : Set ι) (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q WallComplement ((D.restrict s).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k) (D.activeOfRestrict s k)

/-- Forgetting walls retains the ambient positions of the vertices. -/
@[simp]
theorem restrictLevelPath_obj_val (s : Set ι) (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    ((D.restrictLevelPath s k).obj x).val = x.val := (rfl)

/-- Restriction preserves the ambient vertex list of the polygonal path. -/
theorem vertices_restrictLevelPath (s : Set ι) (k : ℕ)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    ((D.restrictLevelPath s k).mapPath p).vertices.map WallComplement.val =
      p.vertices.map WallComplement.val :=
  WallComplement.vertices_restrictPrefunctor (D.levelSupport k) (D.activeOfRestrict s k) p

/-- Restricting a diagram while retaining every active wall preserves path products. -/
theorem levelPathProduct_restrict {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.restrict s).levelPathProduct k ((D.restrictLevelPath s k).mapPath p) =
      D.levelPathProduct k p := by
  rw [levelPathProduct_def, levelPathProduct_def]
  let e := D.activeRestrictEquiv hs
  have hprod := p.wallPathProduct_restrict (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k)
    e e.injective (fun j hj => (hj (e.surjective j)).elim)
  refine (Quiver.Path.wallPathProduct_congr _ ?_ ?_).trans hprod
  · exact funext fun j => congrArg (fun W => h.realCharacter W.normal)
      (D.restrict_wall_activeRestrictEquiv hs j)
  · exact funext fun j => congrArg (fun W => projection k W.label)
      (D.restrict_wall_activeRestrictEquiv hs j)

private theorem levelPathProduct_restrict_symm {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s)
    {x y : WallComplement ((D.restrict s).levelSupport k)} (p : AdmissiblePLPath x y) :
    D.levelPathProduct k
        ((WallComplement.restrictPrefunctor ((D.restrict s).levelSupport k)
          (D.activeRestrictEquiv hs).symm).mapPath p) =
      (D.restrict s).levelPathProduct k p := by
  let e := (D.activeRestrictEquiv hs).symm
  have hwall (j : D.active k) : D.wall j = (D.restrict s).wall (e j) := by
    simpa only [e, Equiv.apply_symm_apply] using (D.restrict_wall_activeRestrictEquiv hs (e j)).symm
  have hprod := p.wallPathProduct_restrict
    (fun j : (D.restrict s).active k => h.realCharacter ((D.restrict s).wall j).normal)
    (fun j => projection k ((D.restrict s).wall j).label)
    ((D.restrict s).commute_projection_of_affineSpan_eq k)
    e e.injective (fun j hj => (hj (e.surjective j)).elim)
  refine (D.levelPathProduct_def k _).trans
    ((Quiver.Path.wallPathProduct_congr _ ?_ ?_).trans
      (hprod.trans ((D.restrict s).levelPathProduct_def k p).symm))
  · exact funext fun j => congrArg (fun W => h.realCharacter W.normal) (hwall j)
  · exact funext fun j => congrArg (fun W => projection k W.label) (hwall j)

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
    rw [← D.levelPathProduct_restrict_symm hs p, ← D.levelPathProduct_restrict_symm hs q]
    exact hD.levelPathProduct_eq _ _

/-- Consistency can be checked on a family of restrictions that retains the active walls
at each cutoff. -/
theorem isConsistent_iff_forall_restrict {s : ℕ → Set ι} (hs : ∀ k, D.active k ⊆ s k) :
    D.IsConsistent ↔ ∀ k, (D.restrict (s k)).IsLevelConsistent k := by
  rw [isConsistent_iff]
  exact forall_congr' fun k => (D.isLevelConsistent_restrict_iff (hs k)).symm

end TauCeti.DirectedDiagram
