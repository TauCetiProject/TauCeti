/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Restriction
public import TauCeti.GroupTheory.CompletedGroup.OrderedProduct

/-!
# Finite-order transport for completed labels

`CompletedWallFamily` bundles supports, normals and completed labels.
Only finitely many labels survive each projection. Lowering the order deletes walls
whose labels project to the identity, so transport commutes with the transition maps.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` and
`Mei/Geometry/ScatteringDiagram/KS/IndexedWall.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei)
(Apache 2.0, copyright 2026 Mei contributors).
-/

public section

noncomputable section

open CategoryTheory Opposite TauCeti.CompletedGroup

namespace TauCeti

/-- A wall family with normals and labels in an inverse limit of groups. -/
structure CompletedWallFamily
    (F : ℕᵒᵖ ⥤ GrpCat) (ι : Type*) (space : Type*) [NormedAddCommGroup space]
    [NormedSpace ℝ space] where
  /-- The support of each wall. -/
  support : ι → Set space
  /-- The linear functional coorienting each wall. -/
  normal : ι → space →ₗ[ℝ] ℝ
  /-- The group element attached to each wall. -/
  label : ι → completedGroup F
  /-- Each cutoff sees only finitely many walls. -/
  finite_active : HasFiniteSupport label

namespace CompletedWallFamily

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : ℕᵒᵖ ⥤ GrpCat} (D : CompletedWallFamily F ι V)

/-- The indices whose labels survive the order-`k` projection. -/
def active (k : ℕ) : Set ι :=
  Function.mulSupport (fun j => projection k (D.label j))

/-- Activity is exactly nontriviality of the projected label. -/
@[simp]
theorem mem_active (k : ℕ) (j : ι) :
    j ∈ D.active k ↔ projection k (D.label j) ≠ 1 := Iff.rfl

/-- The active wall index type is finite at every order. -/
instance finiteActive (k : ℕ) : Finite (D.active k) :=
  Set.finite_coe_iff.mpr (D.finite_active k)

/-- A label active at a lower order is also active at every higher order. -/
theorem active_mono : Monotone D.active := fun k l hkl j hj hlabel => hj <| by
  dsimp only at hlabel ⊢
  rw [← CompletedGroup.map_projection k l hkl, hlabel]
  exact (F.map (homOfLE hkl).op).hom.map_one

variable (comm : ∀ k (a b : D.active k),
  affineSpan ℝ (D.support a) = affineSpan ℝ (D.support b) →
    Commute (projection k (D.label a)) (projection k (D.label b)))

/-- Transport along a path at an order with finitely many active supports. -/
def levelPathProduct (k : ℕ) {x y : WallComplement (fun j : D.active k => D.support j)}
    (p : AdmissiblePLPath x y) : F.obj (op k) :=
  p.wallPathProduct (fun j : D.active k => D.normal j)
    (fun j => projection k (D.label j)) (comm k)

/-- Finite-order transport is the path product of the active projected labels. -/
theorem levelPathProduct_eq_wallPathProduct (k : ℕ)
    {x y : WallComplement (fun j : D.active k => D.support j)} (p : AdmissiblePLPath x y) :
    D.levelPathProduct comm k p = p.wallPathProduct (fun j : D.active k => D.normal j)
      (fun j => projection k (D.label j)) (comm k) := (rfl)

/-- The constant path has identity transport. -/
@[simp] theorem levelPathProduct_nil (k : ℕ)
    (x : WallComplement (fun j : D.active k => D.support j)) :
    D.levelPathProduct comm k (Quiver.Path.nil : AdmissiblePLPath x x) = 1 :=
  Quiver.Path.wallPathProduct_nil _ _ _

/-- Concatenation multiplies transports in reverse order. -/
@[simp] theorem levelPathProduct_comp (k : ℕ)
    {x y z : WallComplement (fun j : D.active k => D.support j)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.levelPathProduct comm k (p.comp q) =
      D.levelPathProduct comm k q * D.levelPathProduct comm k p :=
  p.wallPathProduct_comp _ _ _ q

/-- Reversal inverts transport when the normal kernels lie in the wall directions. -/
theorem levelPathProduct_reverse
    (hν : ∀ j, (D.normal j).ker ≤ (affineSpan ℝ (D.support j)).direction)
    (k : ℕ) {x y : WallComplement (fun j : D.active k => D.support j)}
    (p : AdmissiblePLPath x y) :
    D.levelPathProduct comm k p.reverse = (D.levelPathProduct comm k p)⁻¹ :=
  p.wallPathProduct_reverse (fun j : D.active k => D.normal j)
    (fun j => projection k (D.label j)) (comm k) (fun j => hν j.val)

/-- Lowering the cutoff projects transport and forgets exactly the walls that become inactive. -/
theorem map_levelPathProduct {k l : ℕ} (hkl : k ≤ l)
    {x y : WallComplement (fun j : D.active l => D.support j)} (p : AdmissiblePLPath x y) :
    (F.map (homOfLE hkl).op).hom (D.levelPathProduct comm l p) =
      D.levelPathProduct comm k
        ((WallComplement.restrictPrefunctor (fun j : D.active l => D.support j)
          (Set.inclusion (D.active_mono hkl))).mapPath p) := by
  let f := Set.inclusion (D.active_mono hkl)
  let φ : F.obj (op l) →* F.obj (op k) :=
    (F.map (homOfLE hkl).op).hom
  have hproj (j : ι) : φ (projection l (D.label j)) = projection k (D.label j) :=
    CompletedGroup.map_projection k l hkl (D.label j)
  have hone (j : D.active l) (hj : j ∉ Set.range f) : φ (projection l (D.label j)) = 1 := by
    by_contra hne
    exact hj ⟨⟨j.val, (D.mem_active k j).mpr fun hk => hne ((hproj j).trans hk)⟩, Subtype.ext rfl⟩
  exact (Quiver.Path.map_wallPathProduct _ _ _ φ p).trans
    (p.wallPathProduct_restrict_congr (Set.inclusion_injective (D.active_mono hkl)) rfl
      (funext fun j => (hproj j).symm) hone).symm

end CompletedWallFamily

end TauCeti
