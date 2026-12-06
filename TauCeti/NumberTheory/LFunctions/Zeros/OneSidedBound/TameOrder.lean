/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame

/-!
# Tame orders for quotient and turn characters

The initial residue character of a theta-lift chain has order `q₂` at each chosen
place. This order exceeds the range of the signed exponents used in forming quotient
and turn characters: powers with different nearby exponents are different at exactly
the chosen places. In particular neither a positive difference of lift indices nor
the sum of two positive lift indices can remove a prime from the tame support.

The applications are the ramification checks in `New.Data.isRamifiedRatio_quotientRatio`
and `New.Data.isRamifiedRatio_turnRatio` in `New/Determinant/Chain/Moduli.lean` and
`New/Determinant/AuxiliaryForms/Turns.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- At tower exponent `22 * e`, the residue-character order `q₂` exceeds eight times the
length `2 ^ e` of the chain. -/
theorem eight_mul_pow_two_lt_q₂ (P : Parameters) (e : ℕ) :
    8 * 2 ^ e < P.q₂ (22 * e) := by
  have hbase : 2 ≤ P.q₀ * P.d :=
    ((by decide : 2 ≤ 18480).trans P.le_q₀).trans (Nat.le_mul_of_pos_right _ P.prime_d.pos)
  calc
    8 * 2 ^ e = 2 ^ (3 + e) := by rw [pow_add]; rfl
    _ < 2 ^ (22 * e + 6) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ P.q₂ (22 * e) := by rw [q₂_def]; exact Nat.pow_le_pow_left hbase _

/-- If the residue character at a chosen place has order at least `q₂`, two powers with
exponents at distance at most eight chain lengths agree exactly when the exponents agree
or the place is outside the chosen modulus. Compare `j` with `i` for the quotient of lift
characters, and `j` with `-i` for the product. -/
theorem residueCharacterAt_zpow_eq_zpow_iff (P : Parameters) (e : ℕ)
    {Q : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * e))))}
    (ω : NormOneTameCharacter (maximalRealSubfield (P.hostField (22 * e)))
      (P.hostField (22 * e)) Q)
    (w : HeightOneSpectrum (𝓞 (P.hostField (22 * e))))
    (horder : ∀ hw : w ∈ Q, P.q₂ (22 * e) ≤ orderOf (ω.residueCharacter ⟨w, hw⟩))
    {i j : ℤ} (hij : (j - i).natAbs ≤ 8 * 2 ^ e) :
    ω.residueCharacterAt w ^ i = ω.residueCharacterAt w ^ j ↔ i = j ∨ w ∉ Q := by
  classical
  by_cases hw : w ∈ Q
  · simp only [hw, not_true_eq_false, or_false, ω.residueCharacterAt_of_mem hw]
    refine ⟨?_, fun h ↦ congrArg _ h⟩
    intro heq
    have hdvd := Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp heq))
    by_contra hne
    have hpos : 0 < (j - i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    exact ((horder hw).trans ((Nat.le_of_dvd hpos hdvd).trans hij)).not_gt
      (P.eight_mul_pow_two_lt_q₂ e)
  · simp [hw]

end TauCeti.OneSidedBound.Parameters
