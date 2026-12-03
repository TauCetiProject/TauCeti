/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The archimedean cost of residue choices in a theta-lift chain

Each double lift introduces residue-vector choices at the places of the level factor.
Their multiplicity grows exponentially in the middle ranks, but its logarithm is
polynomial in the short cutoff. This controls the contribution from the residue choices
to the coefficient budget; the original translation coefficients must also be bounded.

The multiplicity cap is from `New.Data.card_gluingClasses_le`, and its role in the
coefficient budget is from `New.Data.weylNormSq_restrictedChain_le` in
[`New/UpperBound`][short-proof] of lsernau/grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New/UpperBound
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

/-- The logarithm of the residue-vector multiplicity cap for gluing the double lifts, using
one vector of the final definite rank per place and per double lift, is at most `x⁶⁰`.
Using the final rank gives an upper bound for the count with the individual middle ranks. -/
theorem log_gluingMultiplicityCap_le :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    let n := r + 1 - m + m * (5 * r + 1)
    log ((D.N : ℝ) ^ (D.levelPrimePlaces.card * (m / 2) * n)) ≤ (x : ℝ) ^ 60 := by
  intro m r n
  have hx := D.three_pow_eight_le_cutoff
  have hx₃₀ : (30 : ℝ) ≤ x := by exact_mod_cast (by omega : 30 ≤ x)
  have hn : (n : ℝ) ≤ (x : ℝ) ^ 7 := by
    exact_mod_cast definiteRank_le_pow_seven (by omega : 20 ≤ x)
      D.chainLength_le_cutoff D.rank_mem.2 (m := m)
  have hm : ((m / 2 : ℕ) : ℝ) ≤ x := by
    exact_mod_cast (Nat.div_le_self m 2).trans D.chainLength_le_cutoff
  have hb : log (D.b : ℝ) ≤ x := by
    simpa only [pow_one] using D.log_b_pow_le_cutoff (k := 1) (by decide)
  have hN : log (D.N : ℝ) ≤ (x : ℝ) ^ 3 := calc
    _ ≤ 30 * (2 : ℝ) ^ D.e * log (D.b : ℝ) := D.log_levelPrime_le
    _ ≤ 30 * (x : ℝ) * x := by gcongr; exact_mod_cast D.chainLength_le_cutoff
    _ ≤ _ := by rw [pow_succ', sq, ← mul_assoc]; gcongr
  have hf : (D.levelPrimePlaces.card : ℝ) ≤ (x : ℝ) ^ 12 := by
    exact_mod_cast D.card_levelPrimePlaces_le
  rw [log_pow]
  push_cast
  calc
    _ ≤ (x : ℝ) ^ 12 * x * (x : ℝ) ^ 7 * (x : ℝ) ^ 3 := by gcongr
    _ = (x : ℝ) ^ 23 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

end TauCeti.OneSidedBound.AdmissibleData
