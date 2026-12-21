/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import TauCeti.AlgebraicTopology.BranchComplex.Basic
import Mathlib.Data.Fin.Pigeonhole
import TauCeti.CategoryTheory.FiniteInjection

/-!
# Branch complexes with one cell in each rank up to a cutoff

The cutoffs zero, one and two model the empty divisor, a smooth connected divisor
and a folded edge.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.BranchComplex

universe u

/-- The branch complex with a single cell in every rank `n ≤ k` and no cells above rank `k`.
All restriction maps between surviving ranks are the unique map to a singleton. -/
def truncatedUnit (k : ℕ) : BranchComplex.{u} where
  obj n := ULift.{u} (PLift (n.unop.len ≤ k))
  map f := TypeCat.ofHom fun x ↦ ⟨⟨(Fin.le_of_embedding
    (FinInj.toEmbedding f.unop)).trans x.down.down⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- In every rank `n ≤ k`, `truncatedUnit k` has a cell. -/
theorem nonempty_truncatedUnit_cell (k n : ℕ) (hn : n ≤ k) :
    Nonempty ((truncatedUnit.{u} k).cell n) :=
  ⟨⟨⟨hn⟩⟩⟩

/-- The unique rank-`n` cell of `truncatedUnit k` when `n ≤ k`. -/
noncomputable def truncatedUnitCell (k n : ℕ) (hn : n ≤ k) : (truncatedUnit.{u} k).cell n :=
  Classical.choice (nonempty_truncatedUnit_cell k n hn)

/-- Above rank `k`, `truncatedUnit k` has no cells. -/
theorem isEmpty_truncatedUnit_cell (k n : ℕ) (hn : k < n) :
    IsEmpty ((truncatedUnit.{u} k).cell n) :=
  ⟨fun x ↦ not_le_of_gt hn x.down.down⟩

/-- In every rank `n`, `truncatedUnit k` has at most one cell. -/
instance subsingleton_truncatedUnit_cell (k n : ℕ) :
    Subsingleton ((truncatedUnit.{u} k).cell n) :=
  ⟨fun a b ↦ by cases a; cases b; congr; exact Subsingleton.elim _ _⟩

/-- Every permutation stabilizes each cell of a truncated unit branch complex. -/
theorem stabilizer_truncatedUnit_eq_top (k : ℕ) {n : ℕ} (c : (truncatedUnit.{u} k).cell n) :
    (truncatedUnit k).stabilizer c = ⊤ := by
  ext σ
  simp only [mem_stabilizer_iff, Subgroup.mem_top, iff_true]
  exact Subsingleton.elim _ _

/-- A model of an empty divisor: one rank-zero cell and no
cells of positive rank. -/
abbrev emptyDivisor : BranchComplex.{u} := truncatedUnit 0

/-- The empty-divisor model has cone dimension zero. -/
theorem coneDim_emptyDivisor : emptyDivisor.{u}.coneDim = 0 :=
  coneDim_eq_zero_iff.mpr
    ⟨⟨truncatedUnitCell 0 0 le_rfl⟩, fun n ↦ isEmpty_truncatedUnit_cell 0 (n + 1) (Nat.succ_pos n)⟩

/-- A model of a smooth connected divisor: one rank-zero cell, one rank-one cell, and
no higher-rank cells. -/
abbrev smoothConnectedDivisor : BranchComplex.{u} := truncatedUnit 1

/-- A branch complex with a single cell in ranks `0, 1, 2` and none above, modelling a double
curve along which `S_2` exchanges the two branches so the quadrant is folded along the diagonal. -/
abbrev foldedEdge : BranchComplex.{u} := truncatedUnit 2

/-- The whole symmetric group stabilizes the unique rank-two cell of `foldedEdge`. -/
theorem stabilizer_foldedEdge_eq_top :
    foldedEdge.{u}.stabilizer (truncatedUnitCell 2 2 le_rfl) = ⊤ :=
  stabilizer_truncatedUnit_eq_top 2 _

end TauCeti.BranchComplex
