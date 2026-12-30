/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.Edges
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.DiagonalLine
public import TauCeti.NumberTheory.ThetaLift.Path.Turn
import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Rank

/-!
# Diagonal corners and path-datum turns for admissible data

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and `m = 2 ^ D.e` lifts,
and let `ξ` be an `m`-fold twist at level `D.p₀ * D.p₁ * D.N`. On the two grids of hermitian
spaces indexed by `Bool × ℕ × ℕ` (`false` for `Y^a_b` and `true` for `Y'^b_a`), this file
instantiates the path-datum parameters of `TauCeti.ThetaLift.IsPathDatum` over the finite residue
ring `R = 𝓞 E ⧸ D.twistModulus ξ D.b` (the residue ring of `D.gridRayModulus ξ`):

* the node ranks `gridNodeRank`, basis equivalences `gridNodeEquiv`, and diagonal basis
  equivalences `diagFinEquiv`,
* the vertical edges `isVerticalGridEdge` (those whose character carries the twist `ξ`),
* the edge characters `gridEdgeChar` modulo `D.twistModulus ξ D.b`,
* the subgroup `gridAdmissibleGroup` of admissible families of invertible matrices (trivial at
  `(false, 0, m)`, reducing to `1` modulo `span {D.auxiliaryLevelFactor} ^ D.b` at `(true, 0, m)`,
  and acting as `g ⊕ 1` along `diagFinEquiv` at each diagonal node `(true, a, a)` for `a ≤ m`),
* the edge sets `twoGridPathEdges` of paths through the two grids and the column count bound
  `gridVectorCountBound`.

At a diagonal step `j < m`, `diagonalCorner hj` is the `TauCeti.ThetaLift.Corner` replacing the
nodes `(false, j, j)` and `(true, j, j)` by `(false, j + 1, j + 1)` and `(true, j + 1, j + 1)`
across the subdiagonal identification `subdiagEquiv j`. For any pair `q` of monotone paths from
`(0, m)` to `(j, j + 1)`, this corner is a turn of the path (`isTurn_diagonalCorner`), its corner
character is the inverse product of the two ordinary-grid edge characters at `(j, j)`
(`char_diagonalCorner`), the number of line columns is at most `gridVectorCountBound ξ`
(`card_column_le_gridVectorCountBound`), and every path datum on the path through `(j, j)` turns
into a matrix-partnered path datum on the path through `(j + 1, j + 1)` with bound multiplied by
`gridVectorCountBound ξ` (`exists_isPathDatum_diagonalTurn`).

## Attribution

Adapted from `New.Data.IsVerticalEdge`, `New.Data.edgeChar`, `New.Data.vectorCountBound` and
`New.Data.IsAdmissibleFamily` in `src/New/Determinant/AuxiliaryForms/PathData.lean`, and from
`New.Data.diagonalCorner`, `New.Data.edges_downPath`, `New.Data.edges_rightPath`,
`New.Data.isTurn_diagonalCorner`, `New.Data.char_diagonalCorner`,
`New.Data.card_column_le_vectorCountBound`, and the path-datum turn step of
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

/-! ### Grid nodes, edges, and the diagonal corner -/

/-- The rank of the grid node `p = (z, i, j)` of `D`. -/
def gridNodeRank (p : Bool × ℕ × ℕ) : ℕ :=
  Fintype.card (D.GridIndex p.1 p.2.1 p.2.2)

/-- Unfolding lemma for `gridNodeRank`. -/
theorem gridNodeRank_def (p : Bool × ℕ × ℕ) :
    D.gridNodeRank p = Fintype.card (D.GridIndex p.1 p.2.1 p.2.2) :=
  (rfl)

/-- A chosen numbering of the basis index type of the grid node `p = (z, i, j)` by
`Fin (D.gridNodeRank p)`. -/
def gridNodeEquiv (p : Bool × ℕ × ℕ) : D.GridIndex p.1 p.2.1 p.2.2 ≃ Fin (D.gridNodeRank p) :=
  Fintype.equivFin (D.GridIndex p.1 p.2.1 p.2.2)

/-- The basis equivalence
`Fin (gridNodeRank (false, a, a)) ⊕ Unit ≃ Fin (gridNodeRank (true, a, a))` induced by
`gridDiagEquiv` on the diagonal `a ≤ 2 ^ D.e`. -/
def diagFinEquiv {a : ℕ} (ha : a ≤ 2 ^ D.e) :
    Fin (D.gridNodeRank (false, a, a)) ⊕ Unit ≃ Fin (D.gridNodeRank (true, a, a)) :=
  ((D.gridNodeEquiv (false, a, a)).symm.sumCongr (Equiv.refl Unit)).trans
    ((D.gridDiagEquiv ha).trans (D.gridNodeEquiv (true, a, a)))

/-- An edge `(p, q)` of the two grids is *vertical* (carries the twist character) when its first
coordinate changes in the enlarged grid (`p.1 = true`) or stays fixed in the ordinary grid
(`p.1 = false`). -/
def isVerticalGridEdge (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) : Prop :=
  e.1.1 ↔ e.1.2.1 ≠ e.2.2.1

/-- Characterization of `isVerticalGridEdge`. -/
theorem isVerticalGridEdge_iff (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :
    isVerticalGridEdge e ↔ (e.1.1 ↔ e.1.2.1 ≠ e.2.2.1) :=
  Iff.rfl

/-- The edge set of a path through the two grids, with each edge recorded as a pair of grid nodes
`((z, u), (z, v))`. -/
def twoGridPathEdges (Γ : TwoGridPath (2 ^ D.e)) : Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  Γ.edges.image fun e ↦ ((e.1, e.2.1), (e.1, e.2.2))

/-- Membership in `twoGridPathEdges`. -/
@[simp]
theorem mem_twoGridPathEdges {Γ : TwoGridPath (2 ^ D.e)} {z z' : Bool} {u v : ℕ × ℕ} :
    ((z, u), (z', v)) ∈ D.twoGridPathEdges Γ ↔ z = z' ∧ (u, v) ∈ (Γ.half z).edges := by
  simp only [twoGridPathEdges, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨b, a₁, a₂⟩, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨rfl, TwoGridPath.mem_edges.mp hb⟩
  · rintro ⟨rfl, huv⟩
    exact ⟨(z, u, v), TwoGridPath.mem_edges.mpr huv, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The kept edges of a pair `q` of monotone paths from `(0, m)` to `(j, j + 1)`, one in each
grid, recorded as pairs of grid nodes. -/
def pairPathEdges {j : ℕ} (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  ((q false).edges.image fun e ↦ ((false, e.1), (false, e.2))) ∪
    ((q true).edges.image fun e ↦ ((true, e.1), (true, e.2)))

/-- Membership in `pairPathEdges`. -/
@[simp]
theorem mem_pairPathEdges {j : ℕ} {q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)}
    {z z' : Bool} {u v : ℕ × ℕ} :
    ((z, u), (z', v)) ∈ D.pairPathEdges q ↔ z = z' ∧ (u, v) ∈ (q z).edges := by
  cases z <;> cases z' <;> simp [pairPathEdges]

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
of `diagonalCorner hj` together with `pairPathEdges q`. -/
theorem twoGridPathEdges_mk_down {j : ℕ} (hj : j < 2 ^ D.e)
    (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    D.twoGridPathEdges ⟨j, fun z ↦ (q z).down⟩ =
      (D.diagonalCorner hj).oldEdges (D.pairPathEdges q) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp [ThetaLift.Corner.oldEdges, GridPath.edges_down]

/-- The edges of the two-grid path continuing both halves `q` right to `(j + 1, j + 1)` are the
new edges of `diagonalCorner hj` together with `pairPathEdges q`. -/
theorem twoGridPathEdges_mk_right {j : ℕ} (hj : j < 2 ^ D.e)
    (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    D.twoGridPathEdges ⟨j + 1, fun z ↦ (q z).right⟩ =
      (D.diagonalCorner hj).newEdges (D.pairPathEdges q) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp [ThetaLift.Corner.newEdges, GridPath.edges_right]

/-! ### Edge characters, admissible families, and the diagonal path-datum turn -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- The uniform bound `(#(𝓞 E ⧸ D.twistModulus ξ D.b)) ^ (2 * n_m)` for the number of column
vectors modulo the grid modulus at any node with indices at most `2 ^ D.e`, where
`n_m = (3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e * (5 * 3 ^ D.e' + 1)`. -/
def gridVectorCountBound (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) : ℕ :=
  Nat.card ((𝓞 E) ⧸ D.twistModulus ξ D.b) ^
    (2 * ((3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e * (5 * 3 ^ D.e' + 1)))

/-- Unfolding lemma for `gridVectorCountBound`. -/
theorem gridVectorCountBound_def (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    D.gridVectorCountBound ξ =
      Nat.card ((𝓞 E) ⧸ D.twistModulus ξ D.b) ^
        (2 * ((3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e * (5 * 3 ^ D.e' + 1))) :=
  (rfl)

/-- The multiplicative character modulo `D.twistModulus ξ D.b` attached to an edge `e = (p, q)` of
the two grids: the character of the tame part `D.gridTamePart`, with the twist when `e` is
vertical, at the coordinate index that changes along `e` (`p.2.2` if `p.2.1 = q.2.1`, else
`p.2.1`). -/
def gridEdgeChar (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) : MulChar ((𝓞 E) ⧸ D.twistModulus ξ D.b) ℂ := by
  classical
  exact MulChar.ofUnitHom <|
    Circle.toUnits.comp <|
      tamePartCharacter (D.twistModulus ξ D.b)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ D.b_pos.ne' w).mpr hw)
        (D.gridTamePart ξ (decide (isVerticalGridEdge e))
          (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1)
          (D.auxiliaryPrimePlaces ∪ ξ.modulus))

/-- Value of `gridEdgeChar` on a unit of `𝓞 E ⧸ D.twistModulus ξ D.b`. -/
theorem gridEdgeChar_apply_unit (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) [d₁ : DecidableEq (HeightOneSpectrum (𝓞 E))]
    [d₂ : Decidable (isVerticalGridEdge e)] (u : ((𝓞 E) ⧸ D.twistModulus ξ D.b)ˣ) :
    D.gridEdgeChar ξ e u =
      ((tamePartCharacter (D.twistModulus ξ D.b)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ D.b_pos.ne' w).mpr hw)
        (D.gridTamePart ξ (decide (isVerticalGridEdge e))
          (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1)
          (D.auxiliaryPrimePlaces ∪ ξ.modulus)) u : Circle) : ℂ) := by
  classical
  simp only [gridEdgeChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, Circle.toUnits_apply,
    Units.val_mk0]
  cases Subsingleton.elim d₁ (Classical.decEq _)
  cases Subsingleton.elim d₂ (Classical.propDecidable _)
  rfl

/-- Two edges with the same verticality and the same changing coordinate index carry the same
`gridEdgeChar`. -/
theorem gridEdgeChar_congr (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    {e₁ e₂ : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)}
    (hv : isVerticalGridEdge e₁ ↔ isVerticalGridEdge e₂)
    (hi : (if e₁.1.2.1 = e₁.2.2.1 then e₁.1.2.2 else e₁.1.2.1) =
      (if e₂.1.2.1 = e₂.2.2.1 then e₂.1.2.2 else e₂.1.2.1)) :
    D.gridEdgeChar ξ e₁ = D.gridEdgeChar ξ e₂ := by
  classical
  have hdec : decide (isVerticalGridEdge e₁) = decide (isVerticalGridEdge e₂) :=
    decide_eq_decide.mpr hv
  simp only [gridEdgeChar, hdec, hi]

/-- Reduction from the deep grid quotient `𝓞 E ⧸ D.twistModulus ξ D.b` to the untwisted deep
quotient `𝓞 E ⧸ Ideal.span {D.auxiliaryLevelFactor} ^ D.b`. -/
def reduceGridQuotient (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    ((𝓞 E) ⧸ D.twistModulus ξ D.b) →+* ((𝓞 E) ⧸ Ideal.span {D.auxiliaryLevelFactor} ^ D.b) :=
  Ideal.Quotient.factor (by rw [D.twistModulus_def]; exact Ideal.mul_le_left)

/-- `reduceGridQuotient` sends the residue class of `a` modulo `D.twistModulus ξ D.b` to its
residue class modulo `Ideal.span {D.auxiliaryLevelFactor} ^ D.b`. -/
@[simp]
theorem reduceGridQuotient_mk (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (a : 𝓞 E) :
    D.reduceGridQuotient ξ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a :=
  Ideal.Quotient.factor_mk _ a

/-- The subgroup of admissible families of invertible matrices at the grid nodes modulo
`D.twistModulus ξ D.b`: trivial at `(false, 0, 2 ^ D.e)`, reducing to `1` modulo
`span {D.auxiliaryLevelFactor} ^ D.b` at `(true, 0, 2 ^ D.e)`, and at each diagonal node
`(true, a, a)` (`a ≤ 2 ^ D.e`) equal to the extension by `1` on the line of the matrix at
`(false, a, a)` along `diagFinEquiv`. -/
def gridAdmissibleGroup (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    Subgroup (∀ p : Bool × ℕ × ℕ,
      GL (Fin (D.gridNodeRank p)) ((𝓞 E) ⧸ D.twistModulus ξ D.b)) where
  carrier := {g | g (false, 0, 2 ^ D.e) = 1 ∧
    GeneralLinearGroup.map (D.reduceGridQuotient ξ) (g (true, 0, 2 ^ D.e)) = 1 ∧
    ∀ (a : ℕ) (ha : a ≤ 2 ^ D.e),
      g (true, a, a) =
        (Embedding.inl.trans (D.diagFinEquiv ha).toEmbedding).extendGL _ (g (false, a, a))}
  one_mem' := ⟨rfl, by simp, fun a ha ↦ by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1],
    fun a ha ↦ by simp [h₁.2.2 a ha, h₂.2.2 a ha]⟩
  inv_mem' {g} h := ⟨by simp [h.1], by simp [h.2.1], fun a ha ↦ by simp [h.2.2 a ha]⟩

/-- Membership characterization for `gridAdmissibleGroup`. -/
theorem mem_gridAdmissibleGroup_iff (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    {g : ∀ p : Bool × ℕ × ℕ, GL (Fin (D.gridNodeRank p)) ((𝓞 E) ⧸ D.twistModulus ξ D.b)} :
    g ∈ D.gridAdmissibleGroup ξ ↔
      g (false, 0, 2 ^ D.e) = 1 ∧
      GeneralLinearGroup.map (D.reduceGridQuotient ξ) (g (true, 0, 2 ^ D.e)) = 1 ∧
      ∀ (a : ℕ) (ha : a ≤ 2 ^ D.e),
        g (true, a, a) =
          (Embedding.inl.trans (D.diagFinEquiv ha).toEmbedding).extendGL _ (g (false, a, a)) :=
  Iff.rfl

/-- The diagonal corner at `j < 2 ^ D.e` is a valid turn (`ThetaLift.Corner.IsTurn`) for the
admissible group, edge characters, vertical edges, and kept edges `pairPathEdges q`. -/
theorem isTurn_diagonalCorner (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) {j : ℕ}
    (hj : j < 2 ^ D.e) (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) :
    (D.diagonalCorner hj).IsTurn (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
      {e | isVerticalGridEdge e} (D.pairPathEdges q) where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem := by
    rintro ⟨⟨z, u⟩, ⟨z', v⟩⟩ he
    obtain ⟨rfl, huv⟩ := D.mem_pairPathEdges.mp he
    have h₁ := GridPath.bounds_of_mem_nodes (GridPath.mem_nodes_of_mem_edges huv).1
    have h₂ := GridPath.bounds_of_mem_nodes (GridPath.mem_nodes_of_mem_edges huv).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      · rintro ⟨_, rfl⟩
        dsimp only at h₁ h₂
        omega
  vertical := Or.inl ⟨by simp [isVerticalGridEdge_iff], by simp [isVerticalGridEdge_iff]⟩
  char_fst_high := D.gridEdgeChar_congr ξ (by simp [isVerticalGridEdge_iff]) (by simp)
  char_snd_highExt := D.gridEdgeChar_congr ξ (by simp [isVerticalGridEdge_iff]) (by simp)
  apply_highExt g hg := hg.2.2 (j + 1) hj
  exists_apply_low_eq g hg k := by
    refine ⟨update (update g (false, j, j) k) (true, j, j) ((D.diagonalCorner hj).lowGL k),
      ⟨?_, ?_, fun a ha ↦ ?_⟩, ?_, by simp, fun p hp hp' ↦ ?_⟩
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
  exact D.gridEdgeChar_congr ξ (by simp [isVerticalGridEdge_iff]) (by simp)

/-- At `j < 2 ^ D.e`, the number of column vectors on the subdiagonal space `Y^(j+1)_j` modulo
`D.twistModulus ξ D.b` is at most `D.gridVectorCountBound ξ`. -/
theorem card_column_le_gridVectorCountBound (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    {j : ℕ} (hj : j < 2 ^ D.e) :
    Nat.card (Matrix (Fin (D.gridNodeRank (false, j + 1, j))) Unit
        ((𝓞 E) ⧸ D.twistModulus ξ D.b)) ≤
      D.gridVectorCountBound ξ := by
  have : Finite ((𝓞 E) ⧸ D.twistModulus ξ D.b) :=
    Ring.HasFiniteQuotients.finiteQuotient (D.twistModulus_ne_bot ξ D.b)
  have hm := D.chainLength_le_rank
  have hbase : 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e + 1 ≤
      2 * (3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e := by
    rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
    omega
  have heq : Nat.card (Matrix (Fin (D.gridNodeRank (false, j + 1, j))) Unit
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)) =
      Nat.card (D.GridIndex false (j + 1) j → ((𝓞 E) ⧸ D.twistModulus ξ D.b)) := by
    refine Nat.card_congr <| (Matrix.of.symm.trans (Equiv.arrowCongr
      (D.gridNodeEquiv (false, j + 1, j)).symm (Equiv.funUnique Unit _)))
  rw [heq, gridVectorCountBound_def]
  exact ThetaLift.card_fun_gridIndex_le hbase hj hj.le

/-- **Turning a path datum across a diagonal corner.** Every path datum `Ψ'` of bound `N` on the
path through `(j, j)` turns into a path datum `Ψ` of bound `N * D.gridVectorCountBound ξ` on the
path through `(j + 1, j + 1)` whose restriction to the new edges is matrix-partnered to the column
Fourier datum of `Ψ'`. -/
theorem exists_isPathDatum_diagonalTurn (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    [Fintype ((𝓞 E) ⧸ D.twistModulus ξ D.b)] {j : ℕ} (hj : j < 2 ^ D.e)
    (q : Bool → GridPath 0 (2 ^ D.e) j (j + 1)) {N : ℕ}
    {Ψ' : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ}
    (hΨ' : ThetaLift.IsPathDatum (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
      {e | isVerticalGridEdge e} N (D.twoGridPathEdges ⟨j, fun z ↦ (q z).down⟩) Ψ')
    (ψ : AddChar ((𝓞 E) ⧸ D.twistModulus ξ D.b) ℂ)
    (ε : Fin (D.gridNodeRank (false, j, j)) ⊕ Fin (D.gridNodeRank (false, j + 1, j + 1)) ≃
      Fin (D.gridNodeRank (false, j, j + 1)) ⊕ Fin (D.gridNodeRank (false, j + 1, j))) :
    ∃ Ψ : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ,
      ThetaLift.IsPathDatum (D.gridAdmissibleGroup ξ) (D.gridEdgeChar ξ)
        {e | isVerticalGridEdge e} (N * D.gridVectorCountBound ξ)
        (D.twoGridPathEdges ⟨j + 1, fun z ↦ (q z).right⟩) Ψ ∧
      ∀ S v', (⊤ : Subring ((𝓞 E) ⧸ D.twistModulus ξ D.b)).AreMatrixPartners
        (((D.diagonalCorner hj).char (D.gridEdgeChar ξ)).domRestrict ⊤)
        (fun x ↦ Ψ ((D.diagonalCorner hj).newTuple S (x.submatrix id ε.symm) v'))
        ((D.diagonalCorner hj).colDatum ψ Ψ' ε S v') := by
  have hc := D.isTurn_diagonalCorner ξ hj q
  rw [D.twoGridPathEdges_mk_down hj q] at hΨ'
  rw [D.twoGridPathEdges_mk_right hj q]
  refine ⟨(D.diagonalCorner hj).turned (D.gridEdgeChar ξ) ψ Ψ' ε, ?_,
    hc.areMatrixPartners_turned ψ hΨ' ε⟩
  refine (hc.isPathDatum_turned ψ hΨ' ε).mono (Nat.mul_le_mul_left N ?_)
  rw [← Nat.card_eq_fintype_card]
  exact D.card_column_le_gridVectorCountBound ξ hj

end TauCeti.OneSidedBound.AdmissibleData
