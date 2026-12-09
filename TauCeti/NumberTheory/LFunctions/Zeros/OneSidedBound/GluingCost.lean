/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget

/-!
# The archimedean cost of residue choices and of restriction in a theta-lift chain

Each double lift introduces residue-vector choices at the places of the level factor.
Their multiplicity grows exponentially in the middle ranks, but its logarithm is
polynomial in the short cutoff. This controls the contribution from the residue choices
to the coefficient budget; the original translation coefficients must also be bounded.

Restricting the chain to the final lower-rank space gives each cyclotomic place label `τ` the
branching exponent `n_τ = a · [τ ∈ A] - m · g` on the last diagonal coordinate, where `a` is the
weight of the long rows, `A` is the set of labels carrying it, `m = 2 ^ e` is the chain length
and `g = (3 ^ e') ^ 8` is the half-gap. For the theta-lift chain, `a = x * b` and `A` is
`D.aPlaces`, the labels of class one modulo `q₀`. The normalising factor `N ^ (-Σ_τ n_τ)` at
the level prime `N` thus keeps the saving `N ^ (-#A · a)`, up to `exp (x ^ 56)`
(`levelPrime_zpow_neg_sum_branchExponent_le`).

The multiplicity cap is from `New.Data.card_gluingClasses_le`, the branching exponent from
`New.Data.branchExponent_eq`, and their role in the coefficient budget is from
`New.Data.weylNormSq_restrictedChain_le` in [`New/UpperBound`][short-proof] of lsernau/grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New/UpperBound
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

/-- The logarithm of the residue-vector multiplicity cap for gluing the double lifts, using
one vector of the final definite rank per place and per double lift, is at most `x²³`.
Using the final rank gives an upper bound for the count with the individual middle ranks. -/
theorem log_gluingMultiplicityCap_le :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    let n := r + 1 - m + m * (5 * r + 1)
    log ((D.N : ℝ) ^ (D.levelPrimePlaces.card * (m / 2) * n)) ≤ (x : ℝ) ^ 23 := by
  intro m r n
  have hx := D.three_pow_eight_le_cutoff
  have hx₃₀ : (30 : ℝ) ≤ x := by exact_mod_cast (by omega : 30 ≤ x)
  have hn : (n : ℝ) ≤ (x : ℝ) ^ 7 := by
    exact_mod_cast definiteRank_le_pow_seven (by omega : 20 ≤ x)
      D.chainLength_le_cutoff D.rank_mem.2 (m := m)
  have hm : ((m / 2 : ℕ) : ℝ) ≤ x := by
    exact_mod_cast (Nat.div_le_self m 2).trans D.chainLength_le_cutoff
  have hb := D.log_b_le_cutoff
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

/-- The shift `f · m · g · log N` from the half-gap in the branching exponents is at most
`x ^ 56`, where `f` is the number of cyclotomic place labels. -/
private theorem card_units_mul_chainLength_mul_halfGap_mul_log_levelPrime_le :
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (2 : ℝ) ^ D.e * ((3 : ℝ) ^ D.e') ^ 8 *
      log (D.N : ℝ) ≤ (x : ℝ) ^ 56 := by
  have hx : (3 : ℝ) ^ 8 ≤ x := by exact_mod_cast D.three_pow_eight_le_cutoff
  -- The labels are the infinite places of the host, at most `x ^ 12` of them.
  have hf : (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) ≤ (x : ℝ) ^ 12 := by
    have h := D.host_place_count_le
    rwa [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))] at h
  have hm : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := by exact_mod_cast D.chainLength_sq_mem.2
  have hg : ((3 : ℝ) ^ D.e') ^ 8 ≤ (x : ℝ) ^ 41 := by exact_mod_cast D.halfGap_le_pow_forty_one
  calc
    _ ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (2 : ℝ) ^ D.e * ((3 : ℝ) ^ D.e') ^ 8 *
        (30 * (2 : ℝ) ^ D.e * log (D.b : ℝ)) := by
      gcongr
      exact D.log_levelPrime_le
    _ = 30 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((2 : ℝ) ^ D.e) ^ 2 *
        ((3 : ℝ) ^ D.e') ^ 8 * log (D.b : ℝ) := by ring
    _ ≤ 30 * (x : ℝ) ^ 12 * (4 * x) * (x : ℝ) ^ 41 * x := by
      gcongr
      exact D.log_b_le_cutoff
    _ = 120 * (x : ℝ) ^ 55 := by ring
    _ ≤ x * (x : ℝ) ^ 55 := by gcongr; linarith
    _ = (x : ℝ) ^ 56 := by ring

/-- For any weight `a` of the long rows and any set `A` of cyclotomic place labels carrying it,
the normalising factor `N ^ (-Σ_τ n_τ)` of the branching exponents `n_τ = a · [τ ∈ A] - m · g`
keeps the saving `N ^ (-#A · a)`, up to the factor `exp (x ^ 56)`. For the theta-lift chain,
`a = x * D.b` and `A = D.aPlaces`. -/
theorem levelPrime_zpow_neg_sum_branchExponent_le (a : ℤ)
    (A : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.N : ℝ) ^ (-∑ τ, ((if τ ∈ A then a else 0) - (2 : ℤ) ^ D.e * ((3 : ℤ) ^ D.e') ^ 8)) ≤
      exp ((x : ℝ) ^ 56 - A.card * a * log (D.N : ℝ)) := by
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.prime_N.pos
  rw [← rpow_intCast, rpow_def_of_pos hN, exp_le_exp]
  push_cast [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linear_combination D.card_units_mul_chainLength_mul_halfGap_mul_log_levelPrime_le

end TauCeti.OneSidedBound.AdmissibleData
