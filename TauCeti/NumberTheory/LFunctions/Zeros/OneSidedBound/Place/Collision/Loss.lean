/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Collision.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes.Admissible
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.NumberTheory.LegendreSymbol.NegOne

/-!
# The collision sum against the loss

Let `D` be admissible data with chain length `m = 2 ^ D.e`, `f` cyclotomic place labels and long
order `a = x * b`. The exponent of a collision at `p` is odd and a multiple of `o₀(p)`, the
order of `-p` modulo `q₀`. Summing a geometric series bounds the collision sum `coll_p(S)` by
`2 f a / p ^ o` once every collision outside `S` has exponent at least `o`. At a prime that is
not exceptional this pays for the collisions of the whole chain: either the loss carries the
factor `m` (when `p ≡ ±1` modulo `m`), or every collision exponent exceeds `𝔯(p)`, and
`m ≤ p ^ 𝔯(p)`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsCollision.o₀_dvd`: `o₀(p)` divides the exponent of a
  collision.
* `TauCeti.OneSidedBound.AdmissibleData.collisionSum_le`: if every collision outside `S` has
  exponent at least `o`, then `coll_p(S) ≤ 2 f a / p ^ o`.
* `TauCeti.OneSidedBound.AdmissibleData.mul_collisionSum_le_primeLoss`: at a prime that is not
  exceptional, `m · coll_p(S) ≤ loss(p)`.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Divisibility/JetExponent.lean`, declarations `New.Data.collisionSum_le`,
`New.Data.mul_collisionSum_le_loss` and `New.Data.IsCollision.ne_and_odd_and_dvd`. The proofs of
`collisionSum_le` and `mul_collisionSum_le_primeLoss` follow those of sqrt-of-2 in
[Tau Ceti PR #49786](https://github.com/TauCetiProject/TauCeti/pull/49786).
-/

public section

open Finset Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {p e : ℕ} {S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ} {τ : (ZMod (P.q₁ (22 * D.e)))ˣ}

/-- The exponent of a collision is a multiple of `o₀(p)`, the order of `-p` modulo `q₀`: the
partner `u(-p ^ e) τ` of a long-row place `τ` is a long-row place exactly when
`u(-p) ^ e` reduces to `1` modulo `q₀`. -/
theorem IsCollision.o₀_dvd (h : D.IsCollision p S τ e) : P.o₀ p ∣ e := by
  obtain ⟨-, hτ, hσ⟩ := isCollision_iff.mp h
  replace hτ := D.mem_aPlaces.mp (mem_sdiff.mp hτ).1
  replace hσ := D.mem_aPlaces.mp (mem_sdiff.mp hσ).1
  rwa [map_mul, hτ, mul_one, ← h.odd.neg_pow, P.placeOfInt_pow, map_pow,
    ← orderOf_dvd_iff_pow_eq_one, ← P.o₀_eq_orderOf_unitsMap_placeOfInt] at hσ

/-- If every collision outside `S` has exponent at least `o`, then `coll_p(S) ≤ 2 f a / p ^ o`,
where `f` is the number of cyclotomic place labels and `a = x * b` the long order. -/
theorem collisionSum_le {o : ℕ} (ho : ∀ {τ e}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤
      2 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ o := by
  classical
  by_cases hp : legendreSym P.d p = -1
  swap
  · rw [collisionSum_eq_zero_of_legendreSym_ne_neg_one hp]
    positivity
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one hp
  have h2 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hpR
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [collisionSum_def]
  refine (sum_le_sum (g := fun _ ↦ 2 * ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ o)
    fun τ _ ↦ ?_).trans_eq ?_
  · have h0 (e : ℕ) : 0 ≤ if D.IsCollision p S τ e then ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ e
        else 0 := by split_ifs <;> positivity
    have hle (e : ℕ) : (if D.IsCollision p S τ e then ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ e
        else 0) ≤ ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ e := by
      split_ifs
      · exact le_rfl
      · positivity
    rw [← (summable_of_le_div_pow (by linarith) h0 hle).sum_add_tsum_nat_add o,
      sum_eq_zero fun e he ↦ ite_eq_right fun hc ↦ (mem_range.mp he).not_ge (ho hc), zero_add]
    refine (tsum_nat_add_le_of_le_div_pow (by linarith) h0 hle o).trans ?_
    gcongr
  · rw [sum_const, card_univ, nsmul_eq_mul]
    ring

/-- At a prime `p` that is not exceptional, `2 ^ D.e · coll_p(S) ≤ loss(p)` for every set `S` of
places. -/
theorem mul_collisionSum_le_primeLoss (hexc : ¬ D.IsExceptional p) :
    (2 : ℝ) ^ D.e * D.collisionSum p S ≤ D.primeLoss p := by
  by_cases hp : legendreSym P.d p = -1
  swap
  · rw [collisionSum_eq_zero_of_legendreSym_ne_neg_one hp, mul_zero]
    exact D.primeLoss_nonneg p
  have hp₂ : 2 ≤ p := two_le_of_legendreSym_eq_neg_one hp
  have hlog : (2 : ℝ) ≤ log D.b ^ 2 := by nlinarith [D.sixty_four_le_log_b]
  rw [D.primeLoss_def]
  by_cases hmp : 2 ^ D.e ∣ p - 1 ∨ 2 ^ D.e ∣ p + 1
  · rw [primeLoss_of_dvd _ _ _ hmp]
    calc
      _ ≤ (2 : ℝ) ^ D.e * (2 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
          ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ 1) := by
        gcongr
        exact collisionSum_le fun hc ↦ hc.odd.pos
      _ = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x * D.b : ℕ) : ℝ) * 2 *
          (((2 ^ D.e : ℕ) : ℝ) / p) := by
        push_cast
        ring
      _ ≤ _ := by gcongr
  · have hr {τ e} (hc : D.IsCollision p S τ e) : D.ceilLogLifts p + 1 ≤ e := by
      have hd := hc.o₀_dvd
      have hlt : D.ceilLogLifts p < P.o₀ p := lt_of_not_ge fun hle ↦
        hexc ⟨hp, fun h ↦ hmp (Or.inl h), fun h ↦ hmp (Or.inr h), hc.odd.of_dvd_nat hd, hle⟩
      exact hlt.trans_le (Nat.le_of_dvd hc.odd.pos hd)
    have hm : (2 : ℝ) ^ D.e ≤ (p : ℝ) ^ D.ceilLogLifts p := by
      rw [D.ceilLogLifts_def]
      exact_mod_cast Nat.le_pow_clog (by omega) _
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    rw [primeLoss_of_not_dvd _ _ _ hmp]
    calc
      _ ≤ (p : ℝ) ^ D.ceilLogLifts p * (2 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
          ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ (D.ceilLogLifts p + 1)) :=
        mul_le_mul hm (collisionSum_le hr) collisionSum_nonneg (by positivity)
      _ = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x * D.b : ℕ) : ℝ) * 2 / p := by
        rw [pow_succ]
        field_simp
      _ ≤ _ := by gcongr

end TauCeti.OneSidedBound.AdmissibleData
