/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.Edges
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Diagonal.Line
import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Rank

/-!
# Path-datum parameters of the two grids of admissible data

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and `2 ^ D.e` lifts,
and let `ξ` be an `m`-fold twist at level `D.p₀ * D.p₁ * D.N`, for any multiplicity `m`. On the two
grids of hermitian spaces indexed by `Bool × ℕ × ℕ` (`false` for `Y^a_b` and `true` for `Y'^b_a`),
this file fixes the parameters with which `TauCeti.ThetaLift.IsPathDatum` is used over the finite
residue ring `R = 𝓞 E ⧸ D.twistModulus ξ D.b` (the residue ring of `D.gridRayModulus ξ`), on every
path through the two grids:

* the node ranks `gridNodeRank`, basis equivalences `gridNodeEquiv`, and diagonal basis
  equivalences `diagFinEquiv`,
* the bound `gridVectorCountBound` for the number of column vectors at any node with indices at
  most `2 ^ D.e` (`card_column_le_gridVectorCountBound`),
* the edge characters `gridEdgeChar` modulo `D.twistModulus ξ D.b`,
* the subgroup `gridAdmissibleGroup` of admissible families of invertible matrices (trivial at
  `(false, 0, 2 ^ D.e)`, reducing to `1` modulo `span {D.auxiliaryLevelFactor} ^ D.b` at
  `(true, 0, 2 ^ D.e)`, and acting as `g ⊕ 1` along `diagFinEquiv` at each diagonal node
  `(true, a, a)` for `a ≤ 2 ^ D.e`).

## Attribution

Adapted from `New.Data.edgeChar`, `New.Data.vectorCountBound`, and `New.Data.IsAdmissibleFamily`
in `src/New/Determinant/AuxiliaryForms/PathData.lean`, and from
`New.Data.card_column_le_vectorCountBound` in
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

/-! ### Node ranks and basis equivalences -/

/-- The rank of the grid node `p = (z, i, j)` of `D`. It is exposed so that the dependent type
`Fin (D.gridNodeRank p)` reduces to `Fin (Fintype.card (D.GridIndex p.1 p.2.1 p.2.2))`, which
`gridNodeEquiv` and the characterizing lemma `gridNodeEquiv_def` need. -/
@[expose] def gridNodeRank (p : Bool × ℕ × ℕ) : ℕ :=
  Fintype.card (D.GridIndex p.1 p.2.1 p.2.2)

/-- Unfolding lemma for `gridNodeRank`. -/
theorem gridNodeRank_def (p : Bool × ℕ × ℕ) :
    D.gridNodeRank p = Fintype.card (D.GridIndex p.1 p.2.1 p.2.2) :=
  (rfl)

/-- A chosen numbering of the basis index type of the grid node `p = (z, i, j)` by
`Fin (D.gridNodeRank p)`. -/
def gridNodeEquiv (p : Bool × ℕ × ℕ) : D.GridIndex p.1 p.2.1 p.2.2 ≃ Fin (D.gridNodeRank p) :=
  Fintype.equivFin (D.GridIndex p.1 p.2.1 p.2.2)

/-- Unfolding lemma for `gridNodeEquiv`. -/
theorem gridNodeEquiv_def (p : Bool × ℕ × ℕ) :
    D.gridNodeEquiv p = Fintype.equivFin (D.GridIndex p.1 p.2.1 p.2.2) :=
  (rfl)

/-- The basis equivalence
`Fin (gridNodeRank (false, a, a)) ⊕ Unit ≃ Fin (gridNodeRank (true, a, a))` induced by
`gridDiagEquiv` on the diagonal `a ≤ 2 ^ D.e`. -/
def diagFinEquiv {a : ℕ} (ha : a ≤ 2 ^ D.e) :
    Fin (D.gridNodeRank (false, a, a)) ⊕ Unit ≃ Fin (D.gridNodeRank (true, a, a)) :=
  ((D.gridNodeEquiv (false, a, a)).symm.sumCongr (Equiv.refl Unit)).trans
    ((D.gridDiagEquiv ha).trans (D.gridNodeEquiv (true, a, a)))

/-- Unfolding lemma for `diagFinEquiv`. -/
theorem diagFinEquiv_def {a : ℕ} (ha : a ≤ 2 ^ D.e) :
    D.diagFinEquiv ha =
      ((D.gridNodeEquiv (false, a, a)).symm.sumCongr (Equiv.refl Unit)).trans
        ((D.gridDiagEquiv ha).trans (D.gridNodeEquiv (true, a, a))) :=
  (rfl)

/-! ### Column counts, edge characters and admissible families -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- The uniform bound `(#(𝓞 E ⧸ D.twistModulus ξ D.b)) ^ (2 * n_m)` for the number of column
vectors modulo the grid modulus at any node with indices at most `2 ^ D.e`, where
`n_m = (3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e * (5 * 3 ^ D.e' + 1)`. -/
def gridVectorCountBound {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : ℕ :=
  Nat.card ((𝓞 E) ⧸ D.twistModulus ξ D.b) ^
    (2 * ((3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e * (5 * 3 ^ D.e' + 1)))

/-- Unfolding lemma for `gridVectorCountBound`. -/
theorem gridVectorCountBound_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.gridVectorCountBound ξ =
      Nat.card ((𝓞 E) ⧸ D.twistModulus ξ D.b) ^
        (2 * ((3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e * (5 * 3 ^ D.e' + 1))) :=
  (rfl)

/-- At a node `p` with both indices at most `2 ^ D.e`, the number of column vectors modulo
`D.twistModulus ξ D.b` is at most `D.gridVectorCountBound ξ`. -/
theorem card_column_le_gridVectorCountBound {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {p : Bool × ℕ × ℕ} (h₁ : p.2.1 ≤ 2 ^ D.e) (h₂ : p.2.2 ≤ 2 ^ D.e) :
    Nat.card (Matrix (Fin (D.gridNodeRank p)) Unit ((𝓞 E) ⧸ D.twistModulus ξ D.b)) ≤
      D.gridVectorCountBound ξ := by
  have : Finite ((𝓞 E) ⧸ D.twistModulus ξ D.b) :=
    Ring.HasFiniteQuotients.finiteQuotient (D.twistModulus_ne_bot ξ D.b)
  have hbase : 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e + 1 ≤
      2 * (3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e := by
    rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
    omega
  have heq : Nat.card (Matrix (Fin (D.gridNodeRank p)) Unit
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)) =
      Nat.card (D.GridIndex p.1 p.2.1 p.2.2 → ((𝓞 E) ⧸ D.twistModulus ξ D.b)) := by
    refine Nat.card_congr <| (Matrix.of.symm.trans (Equiv.arrowCongr
      (D.gridNodeEquiv p).symm (Equiv.funUnique Unit _)))
  rw [heq, gridVectorCountBound_def]
  exact ThetaLift.card_fun_gridIndex_le hbase h₁ h₂

/-- The multiplicative character modulo `D.twistModulus ξ D.b` attached to an edge `e = (p, q)` of
the two grids: the character of the tame part `D.gridTamePart`, with the twist when `e` is
vertical, at the coordinate index that changes along `e` (`p.2.2` if `p.2.1 = q.2.1`, else
`p.2.1`). -/
def gridEdgeChar {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) : MulChar ((𝓞 E) ⧸ D.twistModulus ξ D.b) ℂ := by
  classical
  exact MulChar.ofUnitHom <|
    Circle.toUnits.comp <|
      tamePartCharacter (D.twistModulus ξ D.b)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ D.b_pos.ne' w).mpr hw)
        (D.gridTamePart ξ (decide (TwoGridPath.IsVerticalEdge e))
          (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1)
          (D.auxiliaryPrimePlaces ∪ ξ.modulus))

/-- Value of `gridEdgeChar` on a unit of `𝓞 E ⧸ D.twistModulus ξ D.b`. -/
theorem gridEdgeChar_apply_unit {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) [d₁ : DecidableEq (HeightOneSpectrum (𝓞 E))]
    [d₂ : Decidable (TwoGridPath.IsVerticalEdge e)] (u : ((𝓞 E) ⧸ D.twistModulus ξ D.b)ˣ) :
    D.gridEdgeChar ξ e u =
      ((tamePartCharacter (D.twistModulus ξ D.b)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ D.b_pos.ne' w).mpr hw)
        (D.gridTamePart ξ (decide (TwoGridPath.IsVerticalEdge e))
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
theorem gridEdgeChar_congr {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {e₁ e₂ : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)}
    (hv : TwoGridPath.IsVerticalEdge e₁ ↔ TwoGridPath.IsVerticalEdge e₂)
    (hi : (if e₁.1.2.1 = e₁.2.2.1 then e₁.1.2.2 else e₁.1.2.1) =
      (if e₂.1.2.1 = e₂.2.2.1 then e₂.1.2.2 else e₂.1.2.1)) :
    D.gridEdgeChar ξ e₁ = D.gridEdgeChar ξ e₂ := by
  classical
  have hdec :
      decide (TwoGridPath.IsVerticalEdge e₁) = decide (TwoGridPath.IsVerticalEdge e₂) :=
    decide_eq_decide.mpr hv
  simp only [gridEdgeChar, hdec, hi]

/-- The subgroup of admissible families of invertible matrices at the grid nodes modulo
`D.twistModulus ξ D.b`: trivial at `(false, 0, 2 ^ D.e)`, reducing to `1` modulo
`span {D.auxiliaryLevelFactor} ^ D.b` at `(true, 0, 2 ^ D.e)`, and at each diagonal node
`(true, a, a)` (`a ≤ 2 ^ D.e`) equal to the extension by `1` on the line of the matrix at
`(false, a, a)` along `diagFinEquiv`. -/
def gridAdmissibleGroup {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Subgroup (∀ p : Bool × ℕ × ℕ,
      GL (Fin (D.gridNodeRank p)) ((𝓞 E) ⧸ D.twistModulus ξ D.b)) where
  carrier := {g | g (false, 0, 2 ^ D.e) = 1 ∧
    GeneralLinearGroup.map (D.reduceTwistModulus ξ D.b) (g (true, 0, 2 ^ D.e)) = 1 ∧
    ∀ (a : ℕ) (ha : a ≤ 2 ^ D.e),
      g (true, a, a) =
        (Embedding.inl.trans (D.diagFinEquiv ha).toEmbedding).extendGL _ (g (false, a, a))}
  one_mem' := ⟨rfl, by simp, fun a ha ↦ by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1],
    fun a ha ↦ by simp [h₁.2.2 a ha, h₂.2.2 a ha]⟩
  inv_mem' {g} h := ⟨by simp [h.1], by simp [h.2.1], fun a ha ↦ by simp [h.2.2 a ha]⟩

/-- Membership characterization for `gridAdmissibleGroup`. -/
theorem mem_gridAdmissibleGroup_iff {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {g : ∀ p : Bool × ℕ × ℕ, GL (Fin (D.gridNodeRank p)) ((𝓞 E) ⧸ D.twistModulus ξ D.b)} :
    g ∈ D.gridAdmissibleGroup ξ ↔
      g (false, 0, 2 ^ D.e) = 1 ∧
      GeneralLinearGroup.map (D.reduceTwistModulus ξ D.b) (g (true, 0, 2 ^ D.e)) = 1 ∧
      ∀ (a : ℕ) (ha : a ≤ 2 ^ D.e),
        g (true, a, a) =
          (Embedding.inl.trans (D.diagFinEquiv ha).toEmbedding).extendGL _ (g (false, a, a)) :=
  Iff.rfl

end TauCeti.OneSidedBound.AdmissibleData
