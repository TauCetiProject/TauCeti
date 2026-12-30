/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.PathData
public import TauCeti.NumberTheory.ThetaLift.Path.Turn

/-!
# Diagonal corners and path-datum turns for admissible data

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and `m = 2 ^ D.e` lifts,
and let `ξ` be an `m`-fold twist at level `D.p₀ * D.p₁ * D.N`. This file turns path data on the two
grids of hermitian spaces, with the parameters of
`TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.PathData`, across a corner on the
diagonal.

At a diagonal step `j < m`, `diagonalCorner hj` is the `TauCeti.ThetaLift.Corner` replacing the
nodes `(false, j, j)` and `(true, j, j)` by `(false, j + 1, j + 1)` and `(true, j + 1, j + 1)`
across the subdiagonal identification `subdiagEquiv j`. For any pair `q` of monotone paths from
`(0, m)` to `(j, j + 1)`, this corner is a turn of the path (`isTurn_diagonalCorner`), its corner
character is the inverse product of the two ordinary-grid edge characters at `(j, j)`
(`char_diagonalCorner`), and every path datum on the path through `(j, j)` turns into a
matrix-partnered path datum on the path through `(j + 1, j + 1)` with bound multiplied by
`gridVectorCountBound ξ` (`exists_isPathDatum_diagonalTurn`).

## Attribution

Adapted from `New.Data.diagonalCorner`, `New.Data.edges_downPath`, `New.Data.edges_rightPath`,
`New.Data.isTurn_diagonalCorner`, `New.Data.char_diagonalCorner`, and the path-datum turn step of
`New.Data.exists_transfersPeriods_diagonal` in
`src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean` of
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

/-! ### The diagonal corner and its edges -/

/-- The corner for a diagonal turn at `j < 2 ^ D.e`: it removes `(false, j, j)` and
`(true, j, j)`, keeps `(false, j, j + 1)` and `(true, j, j + 1)` (identified with
`(false, j + 1, j)` via `subdiagEquiv j`), and adds `(false, j + 1, j + 1)` and
`(true, j + 1, j + 1)`. -/
abbrev diagonalCorner {j : ℕ} (hj : j < 2 ^ D.e) :
    ThetaLift.Corner D.gridNodeRank (Fin (D.gridNodeRank (false, j + 1, j))) Unit where
  low := (false, j, j)
  lowExt := (true, j, j)
  fst := (false, j, j + 1)
  snd := (true, j, j + 1)
  high := (false, j + 1, j + 1)
  highExt := (true, j + 1, j + 1)
  sndEquiv := (D.gridNodeEquiv (false, j + 1, j)).symm.trans
    ((D.subdiagEquiv j).symm.trans (D.gridNodeEquiv (true, j, j + 1)))
  lowEquiv := D.diagFinEquiv hj.le
  highEquiv := D.diagFinEquiv hj

/-- The edges of the two-grid path continuing both halves `q` down to `(j, j)` are the old edges
of `diagonalCorner hj` together with `TwoGridPath.pairNodeEdges q`. -/
theorem nodeEdges_mk_down {j : ℕ} (hj : j < 2 ^ D.e)
    (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    (⟨j, fun z ↦ (q z).down⟩ : TwoGridPath (2 ^ D.e)).nodeEdges =
      (D.diagonalCorner hj).oldEdges (TwoGridPath.pairNodeEdges q) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp [ThetaLift.Corner.oldEdges, GridPath.edges_down]

/-- The edges of the two-grid path continuing both halves `q` right to `(j + 1, j + 1)` are the
new edges of `diagonalCorner hj` together with `TwoGridPath.pairNodeEdges q`. -/
theorem nodeEdges_mk_right {j : ℕ} (hj : j < 2 ^ D.e)
    (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    (⟨j + 1, fun z ↦ (q z).right⟩ : TwoGridPath (2 ^ D.e)).nodeEdges =
      (D.diagonalCorner hj).newEdges (TwoGridPath.pairNodeEdges q) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp [ThetaLift.Corner.newEdges, GridPath.edges_right]

/-! ### The diagonal path-datum turn -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- The diagonal corner at `j < 2 ^ D.e` is a valid turn (`ThetaLift.Corner.IsTurn`) for the
admissible group, edge characters, vertical edges, and kept edges `TwoGridPath.pairNodeEdges q`. -/
theorem isTurn_diagonalCorner (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) {j : ℕ}
    (hj : j < 2 ^ D.e) (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    (D.diagonalCorner hj).IsTurn (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
      {e | TwoGridPath.IsVerticalEdge e} (TwoGridPath.pairNodeEdges q) where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem := by
    rintro ⟨⟨z, u⟩, ⟨z', v⟩⟩ he
    obtain ⟨rfl, huv⟩ := TwoGridPath.mem_pairNodeEdges.mp he
    have h₁ := GridPath.bounds_of_mem_nodes (GridPath.mem_nodes_of_mem_edges huv).1
    have h₂ := GridPath.bounds_of_mem_nodes (GridPath.mem_nodes_of_mem_edges huv).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      · rintro ⟨_, rfl⟩
        dsimp only at h₁ h₂
        omega
  vertical := Or.inl ⟨by simp, by simp⟩
  char_fst_high := D.gridEdgeChar_congr ξ (by simp) (by simp)
  char_snd_highExt := D.gridEdgeChar_congr ξ (by simp) (by simp)
  apply_highExt g hg := ((D.mem_gridAdmissibleGroup_iff ξ).mp hg).2.2 (j + 1) hj
  exists_apply_low_eq g hg k := by
    rw [mem_gridAdmissibleGroup_iff] at hg
    refine ⟨update (update g (false, j, j) k) (true, j, j) ((D.diagonalCorner hj).lowGL k),
      (D.mem_gridAdmissibleGroup_iff ξ).mpr ⟨?_, ?_, fun a ha ↦ ?_⟩, ?_, by simp, fun p hp hp' ↦ ?_⟩
    · have hne (b : Bool) : (false, 0, 2 ^ D.e) ≠ (b, j, j) := by
        intro h; have := (Prod.mk.inj (Prod.mk.inj h).2).2; omega
      rw [update_of_ne (hne true), update_of_ne (hne false)]
      exact hg.1
    · have hne (b : Bool) : (true, 0, 2 ^ D.e) ≠ (b, j, j) := by
        intro h; have := (Prod.mk.inj (Prod.mk.inj h).2).2; omega
      rw [update_of_ne (hne true), update_of_ne (hne false)]
      exact hg.2.1
    · obtain rfl | ha' := eq_or_ne a j
      · simp [ThetaLift.Corner.lowGL]
      · simp [ha', hg.2.2 a ha]
    · simp
    · rw [update_of_ne hp', update_of_ne hp]

/-- The corner character of `diagonalCorner hj` is the inverse product of the characters of the
two ordinary-grid edges out of `(j, j)`. -/
theorem char_diagonalCorner (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) {j : ℕ}
    (hj : j < 2 ^ D.e) :
    (D.diagonalCorner hj).char (D.gridEdgeChar ξ) =
      (D.gridEdgeChar ξ ((false, j, j), (false, j, j + 1)) *
        D.gridEdgeChar ξ ((false, j, j), (false, j + 1, j)))⁻¹ := by
  rw [ThetaLift.Corner.char_def]
  congr 2
  exact D.gridEdgeChar_congr ξ (by simp) (by simp)

/-- **Turning a path datum across a diagonal corner.** Every path datum `Ψ'` of bound `N` on the
path through `(j, j)` turns into a path datum `Ψ` of bound `N * D.gridVectorCountBound ξ` on the
path through `(j + 1, j + 1)` whose restriction to the new edges is matrix-partnered to the column
Fourier datum of `Ψ'`. -/
theorem exists_isPathDatum_diagonalTurn (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    [Fintype ((𝓞 E) ⧸ D.twistModulus ξ D.b)] {j : ℕ} (hj : j < 2 ^ D.e)
    (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) {N : ℕ}
    {Ψ' : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ}
    (hΨ' : ThetaLift.IsPathDatum (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
      {e | TwoGridPath.IsVerticalEdge e} N
      (⟨j, fun z ↦ (q z).down⟩ : TwoGridPath (2 ^ D.e)).nodeEdges Ψ')
    (ψ : AddChar ((𝓞 E) ⧸ D.twistModulus ξ D.b) ℂ)
    (ε : Fin (D.gridNodeRank (false, j, j)) ⊕ Fin (D.gridNodeRank (false, j + 1, j + 1)) ≃
      Fin (D.gridNodeRank (false, j, j + 1)) ⊕ Fin (D.gridNodeRank (false, j + 1, j))) :
    ∃ Ψ : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ,
      ThetaLift.IsPathDatum (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
        {e | TwoGridPath.IsVerticalEdge e} (N * D.gridVectorCountBound ξ)
        (⟨j + 1, fun z ↦ (q z).right⟩ : TwoGridPath (2 ^ D.e)).nodeEdges Ψ ∧
      ∀ S v', (⊤ : Subring ((𝓞 E) ⧸ D.twistModulus ξ D.b)).AreMatrixPartners
        (((D.diagonalCorner hj).char (D.gridEdgeChar ξ)).domRestrict ⊤)
        (fun x ↦ Ψ ((D.diagonalCorner hj).newTuple S (x.submatrix id ε.symm) v'))
        ((D.diagonalCorner hj).colDatum ψ Ψ' ε S v') := by
  have hc := D.isTurn_diagonalCorner ξ hj q
  rw [D.nodeEdges_mk_down hj q] at hΨ'
  rw [D.nodeEdges_mk_right hj q]
  refine ⟨(D.diagonalCorner hj).turned (D.gridEdgeChar ξ) ψ Ψ' ε, ?_,
    hc.areMatrixPartners_turned ψ hΨ' ε⟩
  refine (hc.isPathDatum_turned ψ hΨ' ε).mono (Nat.mul_le_mul_left N ?_)
  rw [← Nat.card_eq_fintype_card]
  exact D.card_column_le_gridVectorCountBound ξ hj hj.le

end TauCeti.OneSidedBound.AdmissibleData
