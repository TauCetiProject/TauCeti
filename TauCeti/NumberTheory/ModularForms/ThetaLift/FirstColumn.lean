/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
public import TauCeti.NumberTheory.ModularForms.ThetaLift.AuxiliaryModulus
import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Support of the first-column point data

On the twisted column, the finite datum is the indicator of the standard inclusion at
auxiliary depth one, pulled back to the deeper grid modulus. The two levels have the same
radical, so every matrix in this reduction fiber is a unimodular frame at the deep level.
This is the support condition used in `New.Data.hasLeftInv_of_edgePointDatum_ne_zero` in
[lsernau/grh-lean, GridFirstColumns.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean
-/

public section

open NumberField NumberField.IsCMField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

open GlobalNumberFields

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- A residue matrix in the fiber of the standard inclusion at first-column level has a
left inverse at the deep grid level. In particular every point lift in this fiber satisfies
the frame support condition, not just the lift at the standard inclusion itself. -/
theorem mem_unimodularFrames_of_map_eq_submatrix_one [IsCMField E]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    {n k : Type*} [Fintype n] [DecidableEq n] [DecidableEq k]
    (e : k ↪ n) {A : Matrix n k ((𝓞 E) ⧸ D.gridModulus ξ D.b)}
    (hA : A.map (Ideal.Quotient.factor (D.gridModulus_antitone ξ D.b_pos)) =
      (1 : Matrix n n ((𝓞 E) ⧸ D.gridModulus ξ 1)).submatrix id e) :
    A ∈ unimodularFrames ((𝓞 E) ⧸ D.gridModulus ξ D.b) n k := by
  have hle : D.gridModulus ξ D.b ≤ D.gridModulus ξ 1 := D.gridModulus_antitone ξ D.b_pos
  have hsurj := Ideal.Quotient.factor_surjective hle
  have hrad : D.gridModulus ξ 1 ≤ (D.gridModulus ξ D.b).radical := by
    rw [D.gridModulus_eq_mul ξ D.b, Ideal.radical_mul,
      Ideal.radical_pow D.auxiliaryIdeal D.b_pos.ne', D.gridModulus_eq_mul ξ 1, pow_one]
    exact le_inf (Ideal.mul_le_left.trans Ideal.le_radical)
      (Ideal.mul_le_right.trans Ideal.le_radical)
  have : IsLocalHom (Ideal.Quotient.factor hle) := by
    refine RingHom.isLocalHom_of_surjective_of_isNilpotent_ker _ hsurj ?_
    have hker : RingHom.ker (Ideal.Quotient.factor hle) ≤ nilradical _ := by
      rw [Ideal.Quotient.factor_ker]
      refine (Ideal.map_mono hrad).trans ?_
      simpa only [Ideal.map_quotient_self, nilradical, Ideal.zero_eq_bot] using
        (Ideal.map_radical_le (Ideal.Quotient.mk (D.gridModulus ξ D.b))
          (I := D.gridModulus ξ D.b))
    exact fun y hy ↦ mem_nilradical.mp (hker (RingHom.mem_ker.mpr hy))
  apply ((Ideal.Quotient.factor hle).map_mem_unimodularFrames_iff hsurj).mp
  rw [hA]
  exact submatrix_one_mem_unimodularFrames e.injective

end TauCeti.OneSidedBound.AdmissibleData
