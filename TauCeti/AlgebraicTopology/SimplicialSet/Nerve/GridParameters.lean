/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import TauCeti.CategoryTheory.Cartesianization.InterpolationMeet

/-!
# Parameters for grid interpolation

A simplex of the parameter space consists of two chains of indices and a
chain of nonempty upper sets. The box subcomplex imposes the simultaneous
bounds that make all interpolated squares meet squares.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Constructions 5.28 and 5.30 and Lemma 5.32.
-/

@[expose] public section

open CategoryTheory Cartesianization Cartesianization.Shape Simplicial

universe w

namespace TauCeti

/-- The three chains specifying an interpolated grid. -/
structure GridParameters (P : Type) [LinearOrder P] [OrderTop P] (n : ℕ) where
  /-- First cutoff. -/
  p : Fin (n + 1) →o P
  /-- Second cutoff. -/
  q : Fin (n + 1) →o P
  /-- The diagonal of the grid of shapes. -/
  x : Fin (n + 1) →o Shape (P × P)

namespace GridParameters

variable {P : Type} [LinearOrder P] [OrderTop P] {m n : ℕ}

/-- Precompose all three chains by a simplex operator. -/
def restrict (z : GridParameters P n) (d : Fin (m + 1) →o Fin (n + 1)) : GridParameters P m :=
  ⟨z.p.comp d, z.q.comp d, z.x.comp d⟩

/-- The simplicial set of all interpolation parameters. -/
def space (P : Type) [LinearOrder P] [OrderTop P] : SSet.{w} where
  obj n := ULift.{w} (GridParameters P n.unop.len)
  map f := TypeCat.ofHom fun z ↦ ⟨z.down.restrict f.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable [OrderBot P] [Finite P] (z : GridParameters P n)

/-- The subcomplex of simultaneous boxes. -/
def box (P : Type) [LinearOrder P] [OrderTop P] [OrderBot P] [Finite P] :
    (space.{w} P).Subcomplex where
  obj _ := {z | InBox z.down.p z.down.q z.down.x}
  map f _ h := InBox.comp h f.unop.toOrderHom

/-- The grid of shapes obtained by interpolation. -/
noncomputable def grid : Fin (n + 1) × Fin (n + 1) ⥤ Shape (P × P) where
  obj a := interpolate (z.p a.2) (z.q a.1) (z.x a.1) (z.x a.2)
  map f := homOfLE (interpolate_mono (z.p.monotone (leOfHom f.2))
    (z.q.monotone (leOfHom f.1)) (z.x.monotone (leOfHom f.1)) (z.x.monotone (leOfHom f.2)))

@[simp]
lemma grid_diagonal (i : Fin (n + 1)) : z.grid.obj (i, i) = z.x i :=
  interpolate_self _ _ _

@[simp]
lemma π_grid (i j : Fin (n + 1)) :
    π _ (z.grid.obj (i, j)) = ((π _ (z.x i)).1, (π _ (z.x j)).2) :=
  π_interpolate _ _ _ _

lemma grid_restrict (d : Fin (m + 1) →o Fin (n + 1)) :
    (z.restrict d).grid = d.monotone.functor.prod d.monotone.functor ⋙ z.grid := rfl

variable {R : Type} [LinearOrder R] [OrderTop R] [OrderBot R] [Finite R]

/-- Change the indexing chain for the grid. -/
def map (d : P →o R) : GridParameters R n :=
  ⟨d.comp z.p, d.comp z.q, (Shape.map (d.prodMap d)).comp z.x⟩

lemma grid_map (d : P →o R) :
    (z.map d).grid = z.grid ⋙ (Shape.map (d.prodMap d)).monotone.functor :=
  CategoryTheory.Functor.ext
    (fun a ↦ (map_interpolate d (z.p a.2) (z.q a.1) (z.x a.1) (z.x a.2)).symm)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

lemma inBox_map (d : P →o R) (h : InBox z.p z.q z.x) :
    InBox (z.map d).p (z.map d).q (z.map d).x := by
  intro i j
  obtain ⟨h₁, h₂⟩ := h i j
  constructor
  · have e := (Shape.map (d.prodMap d)).monotone h₁
    rw [Shape.map_inf, map_principal, map_principal] at e
    refine le_trans ?_ e
    exact inf_le_inf ((principal (R × R)).monotone ⟨le_rfl, bot_le⟩)
      ((principal (R × R)).monotone ⟨bot_le, le_rfl⟩)
  · change π _ (Shape.map (d.prodMap d) (z.x j)) ≤ _
    rw [π_map _ (fun a b ↦ Prod.ext (d.monotone.map_inf a.1 b.1) (d.monotone.map_inf a.2 b.2))]
    exact (d.prodMap d).monotone h₂

end GridParameters

end TauCeti
