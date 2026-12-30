/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid
public import TauCeti.NumberTheory.ModularForms.ThetaLift.AuxiliaryModulus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ChineseRemainder

/-!
# Finite levels at nodes of the theta-lift grids

At a node of either grid the level is a subgroup of the general linear group over the deep
grid quotient. The first column of the ordinary grid has trivial level. Everywhere else the
level consists of changes of basis that reduce to the identity modulo the fixed auxiliary
ideal power. The indices of these subgroups give the coset counts for changes of basis.

The node level adapts `New.Data.nodeLevel` in `New/Determinant/AuxiliaryForms/PathData.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]
  (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e))

/-- The node `(i, j)` has trivial finite level when it lies in the first column of the
ordinary grid, and otherwise has the kernel of reduction modulo the fixed auxiliary ideal power
`D.auxiliaryIdeal ^ D.b`. -/
noncomputable def gridNodeLevel (z : Bool) (i j : ℕ) :
    Subgroup (GL (D.GridIndex z i j) ((𝓞 E) ⧸ D.gridModulus ξ D.b)) :=
  if z = false ∧ i = 0 then ⊥
  else (GeneralLinearGroup.map
    (Ideal.Quotient.factor ((D.gridModulus_eq_mul ξ D.b).le.trans Ideal.mul_le_left))).ker

/-- The two cases of the finite level at a grid node. -/
theorem gridNodeLevel_def (z : Bool) (i j : ℕ) :
    D.gridNodeLevel ξ z i j = if z = false ∧ i = 0 then ⊥
      else (GeneralLinearGroup.map
        (Ideal.Quotient.factor ((D.gridModulus_eq_mul ξ D.b).le.trans Ideal.mul_le_left))).ker :=
  (rfl)

/-- A change of basis lies in the finite level at a grid node when it is the identity, in the
first column of the ordinary grid, and when it reduces to the identity modulo the fixed auxiliary
ideal power, at every other node. -/
theorem mem_gridNodeLevel_iff {z : Bool} {i j : ℕ}
    {g : GL (D.GridIndex z i j) ((𝓞 E) ⧸ D.gridModulus ξ D.b)} :
    g ∈ D.gridNodeLevel ξ z i j ↔ if z = false ∧ i = 0 then g = 1
      else GeneralLinearGroup.map
        (Ideal.Quotient.factor
          ((D.gridModulus_eq_mul ξ D.b).le.trans Ideal.mul_le_left)) g = 1 := by
  rw [gridNodeLevel_def]
  split_ifs
  · exact Subgroup.mem_bot
  · exact MonoidHom.mem_ker

/-- The finite level at a first-column node of the ordinary grid is trivial. -/
@[simp] theorem gridNodeLevel_false_zero (j : ℕ) : D.gridNodeLevel ξ false 0 j = ⊥ := by
  rw [gridNodeLevel_def, ite_eq_left ⟨rfl, rfl⟩]

/-- Away from the ordinary first column, the finite node level is the kernel of reduction
modulo the auxiliary ideal power. -/
@[simp] theorem gridNodeLevel_eq_ker (z : Bool) (i j : ℕ) (h : ¬ (z = false ∧ i = 0)) :
    D.gridNodeLevel ξ z i j = (GeneralLinearGroup.map
      (Ideal.Quotient.factor ((D.gridModulus_eq_mul ξ D.b).le.trans Ideal.mul_le_left))).ker := by
  rw [gridNodeLevel_def, ite_eq_right h]

/-- The node level has index the order of the general linear group over the deep grid quotient
in the first column of the ordinary grid, and the order over the fixed auxiliary quotient
at every other node. -/
theorem index_gridNodeLevel (z : Bool) (i j : ℕ) :
    (D.gridNodeLevel ξ z i j).index =
      if z = false ∧ i = 0 then Nat.card (GL (D.GridIndex z i j) ((𝓞 E) ⧸ D.gridModulus ξ D.b))
      else Nat.card (GL (D.GridIndex z i j) ((𝓞 E) ⧸ D.auxiliaryIdeal ^ D.b)) := by
  by_cases h : z = false ∧ i = 0
  · simp only [gridNodeLevel_def, ite_eq_left h, Subgroup.index_bot]
  · rw [D.gridNodeLevel_eq_ker ξ z i j h, ite_eq_right h]
    let I := D.auxiliaryIdeal ^ D.b
    let J := ξ.modulusIdeal
    let n := D.GridIndex z i j
    -- Substitute the modulus before applying the index lemma to the dependent quotient map.
    have index_of_eq_mul (M : Ideal (𝓞 E)) (hM : M = I * J) (hle : M ≤ I) :
        (GeneralLinearGroup.map (n := n) (Ideal.Quotient.factor hle)).ker.index =
          Nat.card (GL n ((𝓞 E) ⧸ I)) := by
      subst M
      exact Subgroup.index_ker_map_quotient_factor_left (n := n) (I := I) (J := J)
        (D.isCoprime_auxiliaryIdeal_pow_modulusIdeal ξ D.b)
    exact index_of_eq_mul (D.gridModulus ξ D.b) (D.gridModulus_eq_mul ξ D.b)
      ((D.gridModulus_eq_mul ξ D.b).le.trans Ideal.mul_le_left)

end TauCeti.OneSidedBound.AdmissibleData
