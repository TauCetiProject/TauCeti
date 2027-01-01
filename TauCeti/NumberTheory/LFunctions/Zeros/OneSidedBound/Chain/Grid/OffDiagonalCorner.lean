/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.PathData
public import TauCeti.NumberTheory.ThetaLift.Path.Turn

/-!
# Off-diagonal corners and path-datum turns for admissible data

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and `2 ^ D.e` lifts,
and let `ξ` be an `m`-fold twist at level `D.p₀ * D.p₁ * D.N`, for any multiplicity `m`. This file
turns path data on the two grids of hermitian spaces, with the parameters of
`TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.PathData`, across a corner that lies
off the diagonal, inside one half of the path.

At a node `(z, a, b)` with `a < b < 2 ^ D.e`, `innerCorner z a b` is the `TauCeti.ThetaLift.Corner`
that replaces the two sides `(z, a, b) → (z, a, b + 1)` and `(z, a, b) → (z, a + 1, b)` of the
square at `(a, b)` in the grid `z` by the two sides `(z, a, b + 1) → (z, a + 1, b + 1)` and
`(z, a + 1, b) → (z, a + 1, b + 1)`. All four nodes lie in the one grid `z`, so no line is added:
`low = lowExt`, `high = highExt`, the line type of the corner is `Empty`, and the
extension-by-the-line maps `lowGL`, `highGL` are the identity
(`Function.Embedding.extendGL_inl_trans_sumEmpty`). The bounds `a < b < 2 ^ D.e` make the corner a
turn: `gridAdmissibleGroup` then puts no condition on the removed node `(z, a, b)`.

For a two-grid path `Γ'` whose half in the grid `z` runs `q.down.right.append r` through `(a, b)`,
the bounds `a < b < 2 ^ D.e` hold automatically, and this corner is a turn (`isTurn_innerCorner`,
with `TauCeti.TwoGridPath.endpoints_ne_corner_of_mem_image_edges` for its hypothesis on the kept
edges). Its old and new edges are given directly by
`TauCeti.TwoGridPath.edges_of_half_eq_down_right_append` and
`TauCeti.TwoGridPath.edges_update_right_down_append`, and every path datum on the old path turns
into a matrix-partnered path datum of the same bound on the new path
(`exists_isPathDatum_offDiagonalTurn`): the line is empty, so the column count is `1` and the
bound is unchanged.

## Attribution

Adapted from `New.Data.innerCorner`, `New.Data.isTurn_innerCorner`, and the path-datum turn step
of `New.Data.exists_transfersPeriods_off_diagonal` in
`src/New/Determinant/AuxiliaryForms/Turns.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Finset Function IsDedekindDomain Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-! ### The off-diagonal corner -/

/-- The corner for an off-diagonal turn at `(z, a, b)`: it replaces the two sides
`(z, a, b) → (z, a, b + 1)` and `(z, a, b) → (z, a + 1, b)` of the square at `(a, b)` in the
grid `z` by the two sides `(z, a, b + 1) → (z, a + 1, b + 1)` and
`(z, a + 1, b) → (z, a + 1, b + 1)`. All four nodes lie in the one grid `z`, so the corner adds no
line: `low = lowExt`, `high = highExt`, and its line type is `Empty`. The definition needs no bounds
on `a` and `b`; the corner is a turn when `a < b < 2 ^ D.e` (`isTurn_innerCorner`). -/
abbrev innerCorner (z : Bool) (a b : ℕ) :
    ThetaLift.Corner D.gridNodeRank (Fin (D.gridNodeRank (z, a + 1, b))) Empty where
  low := (z, a, b)
  lowExt := (z, a, b)
  fst := (z, a, b + 1)
  snd := (z, a + 1, b)
  high := (z, a + 1, b + 1)
  highExt := (z, a + 1, b + 1)
  sndEquiv := Equiv.refl _
  lowEquiv := Equiv.sumEmpty _ _
  highEquiv := Equiv.sumEmpty _ _

/-! ### The off-diagonal path-datum turn -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- The off-diagonal corner at `(z, a, b)` with `a < b < 2 ^ D.e` is a valid turn
(`ThetaLift.Corner.IsTurn`) for the admissible group, edge characters and vertical edges, for any
kept edges `w` that avoid the removed node `(z, a, b)` and do not end at the added node
`(z, a + 1, b + 1)`. -/
theorem isTurn_innerCorner {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {z : Bool} {a b : ℕ}
    (hab : a < b) (hb : b < 2 ^ D.e) {w : Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))}
    (hw : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1)) :
    (D.innerCorner z a b).IsTurn (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
      {e | TwoGridPath.IsVerticalEdge e} w where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem e he := by simpa using hw e he
  vertical := by cases z <;> simp [TwoGridPath.isVerticalEdge_iff]
  char_fst_high := D.gridEdgeChar_congr ξ (by simp [TwoGridPath.isVerticalEdge_iff]) (by simp)
  char_snd_highExt := D.gridEdgeChar_congr ξ (by simp [TwoGridPath.isVerticalEdge_iff]) (by simp)
  apply_highExt g _ := by simp [ThetaLift.Corner.highGL]
  exists_apply_low_eq g hg k := by
    rw [mem_gridAdmissibleGroup_iff] at hg
    refine ⟨update g (z, a, b) k, (D.mem_gridAdmissibleGroup_iff ξ).mpr ⟨?_, ?_, fun c hc ↦ ?_⟩,
      update_self .., by simp [ThetaLift.Corner.lowGL], fun p hp _ ↦ update_of_ne hp ..⟩
    · rw [update_of_ne (by rintro ⟨-, -, h⟩; omega)]
      exact hg.1
    · rw [update_of_ne (by rintro ⟨-, -, h⟩; omega)]
      exact hg.2.1
    · rw [update_of_ne (by rintro ⟨-, h1, h2⟩; omega), update_of_ne (by rintro ⟨-, h1, h2⟩; omega),
        hg.2.2 c hc]

/-- **Turning a path datum across an off-diagonal corner.** Let the half in the grid `z` of the
two-grid path `Γ'` run `q.down.right.append r` through `(a, b)`; the paths `q` and `r` force
`a < b < 2 ^ D.e`. Every path datum `Ψ'` of bound `N` on `Γ'` turns into a path datum `Ψ` of the
same bound `N` on the path through `(a + 1, b + 1)` instead, whose restriction to the new edges is
matrix-partnered to the column Fourier datum of `Ψ'`. The bound is unchanged because the corner adds
no line, so there is a single column matrix. -/
theorem exists_isPathDatum_offDiagonalTurn {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    [Fintype ((𝓞 E) ⧸ D.twistModulus ξ D.b)] {z : Bool} {a b : ℕ}
    (Γ' : TwoGridPath (2 ^ D.e)) {q : GridPath 0 (2 ^ D.e) a (b + 1)}
    {r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex}
    (hΓ' : Γ'.half z = q.down.right.append r) {N : ℕ}
    {Ψ' : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ}
    (hΨ' : ThetaLift.IsPathDatum (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
      {e | TwoGridPath.IsVerticalEdge e} N Γ'.edges Ψ')
    (ψ : AddChar ((𝓞 E) ⧸ D.twistModulus ξ D.b) ℂ)
    (ε : Fin (D.gridNodeRank (z, a, b)) ⊕ Fin (D.gridNodeRank (z, a + 1, b + 1)) ≃
      Fin (D.gridNodeRank (z, a, b + 1)) ⊕ Fin (D.gridNodeRank (z, a + 1, b))) :
    ∃ Ψ : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ,
      ThetaLift.IsPathDatum (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
        {e | TwoGridPath.IsVerticalEdge e} N
        (⟨Γ'.diagonalIndex, Function.update Γ'.half z (q.right.down.append r)⟩ :
          TwoGridPath (2 ^ D.e)).edges Ψ ∧
      ∀ S v', (⊤ : Subring ((𝓞 E) ⧸ D.twistModulus ξ D.b)).AreMatrixPartners
        (((D.innerCorner z a b).char (D.gridEdgeChar ξ)).domRestrict ⊤)
        (fun x ↦ Ψ ((D.innerCorner z a b).newTuple S (x.submatrix id ε.symm) v'))
        ((D.innerCorner z a b).colDatum ψ Ψ' ε S v') := by
  have hab : a < b := by have := r.le_and_le; omega
  have hb : b < 2 ^ D.e := by have := q.le_and_le; omega
  have hc := D.isTurn_innerCorner ξ hab hb fun e he ↦
    (TwoGridPath.endpoints_ne_corner_of_mem_image_edges (z := z) (q := q) (r := r)
      (p := Γ'.half !z) he).imp_left And.left
  rw [TwoGridPath.edges_of_half_eq_down_right_append hΓ'] at hΨ'
  rw [TwoGridPath.edges_update_right_down_append Γ' z q r]
  refine ⟨(D.innerCorner z a b).turned (D.gridEdgeChar ξ) ψ Ψ' ε, ?_,
    hc.areMatrixPartners_turned ψ hΨ' ε⟩
  -- The line is `Empty`, so there is one column matrix and the bound is unchanged.
  have hcard : Fintype.card
      (Matrix (Fin (D.gridNodeRank (z, a + 1, b))) Empty ((𝓞 E) ⧸ D.twistModulus ξ D.b)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  simpa only [hcard, mul_one] using hc.isPathDatum_turned ψ hΨ' ε

end TauCeti.OneSidedBound.AdmissibleData
