/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# The last vertices of a string in the simplex category

A string `⦋m₀⦌ ⟶ ⋯ ⟶ ⦋m_n⦌` of maps in the simplex category determines a map `⦋n⦌ ⟶ ⦋m_n⦌`, which
sends `i` to the image of the last vertex of `⦋m_i⦌` under the composite `⦋m_i⦌ ⟶ ⦋m_n⦌`
(`CategoryTheory.ComposableArrows.lastVertices`). It is monotone because the last vertex of an
object is its greatest one. Reindexing the string along `f : ⦋m⦌ ⟶ ⦋n⦌` precomposes this map with
`f`, up to the map between the targets
(`CategoryTheory.ComposableArrows.lastVertices_whiskerLeft_comp`). This is the combinatorial part of
the last vertex map of a simplicial set.
-/

public section

open CategoryTheory Simplicial

namespace CategoryTheory.ComposableArrows

variable {n : ℕ} (d : ComposableArrows SimplexCategory n)

/-- The map `⦋n⦌ ⟶ ⦋m_n⦌` that a string `⦋m₀⦌ ⟶ ⋯ ⟶ ⦋m_n⦌` determines: it sends `i` to the image of
the last vertex of `⦋m_i⦌` under the composite `⦋m_i⦌ ⟶ ⦋m_n⦌`. -/
def lastVertices : ⦋n⦌ ⟶ d.right :=
  SimplexCategory.Hom.mk
    { toFun i := (d.map (homOfLE (Fin.le_last i))).toOrderHom (Fin.last _)
      monotone' i j hij := by
        have h : d.map (homOfLE (Fin.le_last i)) =
            d.map (homOfLE hij) ≫ d.map (homOfLE (Fin.le_last j)) := by
          rw [← d.map_comp]
          exact congrArg d.map (Subsingleton.elim _ _)
        exact congr(($h).toOrderHom (Fin.last _)).trans_le
          ((d.map (homOfLE (Fin.le_last j))).toOrderHom.monotone (Fin.le_last _)) }

@[simp]
lemma lastVertices_toOrderHom_apply (i : Fin (n + 1)) :
    dsimp% d.lastVertices.toOrderHom i =
      (d.map (homOfLE (Fin.le_last i))).toOrderHom (Fin.last (d.obj i).len) :=
  (rfl)

/-- The last object of a string contributes its own last vertex. -/
lemma lastVertices_toOrderHom_last :
    d.lastVertices.toOrderHom (Fin.last n) = Fin.last d.right.len := by
  rw [lastVertices_toOrderHom_apply, show homOfLE (Fin.le_last (Fin.last n)) = 𝟙 _ from
    Subsingleton.elim _ _, d.map_id]
  rfl

/-- A string of length `0` determines the last vertex of its object. -/
lemma lastVertices_eq_const_zero (d : ComposableArrows SimplexCategory 0) :
    d.lastVertices = SimplexCategory.const ⦋0⦌ d.right (Fin.last _) := by
  ext i : 3
  obtain rfl : i = Fin.last 0 := Fin.fin_one_eq_zero i
  exact d.lastVertices_toOrderHom_last

/-- A string `⦋m⦌ ⟶ ⦋m'⦌` of length `1` whose map preserves the last vertex determines the constant
map at the last vertex. -/
lemma lastVertices_eq_const_one (d : ComposableArrows SimplexCategory 1)
    (hd : d.hom.toOrderHom (Fin.last _) = Fin.last _) :
    d.lastVertices = SimplexCategory.const ⦋1⦌ d.right (Fin.last _) := by
  ext i : 3
  induction i using Fin.lastCases with
  | last => exact d.lastVertices_toOrderHom_last
  | cast i =>
    obtain rfl := Fin.fin_one_eq_zero i
    exact hd

/-- Reindexing a string along `f` precomposes its map of last vertices with `f`, up to the map from
the last object of the reindexed string to the last object of the string. -/
@[reassoc]
lemma lastVertices_whiskerLeft_comp {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    dsimp% lastVertices (d.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) ≫
      d.map (homOfLE (Fin.le_last (f.toOrderHom (Fin.last m)))) = f ≫ d.lastVertices := by
  ext i : 3
  have h : homOfLE (Fin.le_last (f.toOrderHom i)) =
      homOfLE (f.toOrderHom.monotone (Fin.le_last i)) ≫
        homOfLE (Fin.le_last (f.toOrderHom (Fin.last m))) := Subsingleton.elim _ _
  have h' := congrArg d.map h
  rw [d.map_comp] at h'
  exact congr(($h').toOrderHom (Fin.last _)).symm

end CategoryTheory.ComposableArrows
