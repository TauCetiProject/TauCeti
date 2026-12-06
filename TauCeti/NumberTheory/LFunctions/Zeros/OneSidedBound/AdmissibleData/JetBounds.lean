/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainAmount
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds

/-!
# Bounds on directional jet costs for admissible theta-lift data

The principal level and the archimedean scale of the cyclotomic host control the
logarithmic cost of a jet. Subtracting the capped prime sum from that cost in each
direction and scaling by the two ranks gives the main amount in the covolume comparison.
Its lower bound comes from the places with weight `b` and the cardinality bound on those
places.

The estimates are those of `New.Data.log_M_div_bigOmega_mem_Icc` and `New.Data.le_mainAmount`
from `New/Reduction/Data/Sizes.lean` and `New/Reduction/PrimeSums.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Finset Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The second cutoff is at least the initial cutoff. -/
theorem cutoff_le_x₁ (D : AdmissibleData P vacuumBound x) : x ≤ D.x₁ :=
  (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁

/-- The square of the dyadic chain length lies between `x` and `4x`. -/
theorem chainLength_sq_mem_Icc (D : AdmissibleData P vacuumBound x) :
    ((2 : ℕ) ^ D.e) ^ 2 ∈ Set.Icc x (4 * x) := by
  have h₁ := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 2
  rw [sq_sqrt (Nat.cast_nonneg x)] at h₁
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- At the principal level of the data, the logarithmic jet coefficient lies between
`20 log b` and `23 log b`. The scale in the denominator is that of the actual host field. -/
theorem log_principalLevel_div_jetScale_mem_Icc (D : AdmissibleData P vacuumBound x) :
    log ((D.p₀ * D.p₁ : ℕ) / P.jetScale (P.hostField (22 * D.e))) ∈
      Set.Icc (20 * log (D.b : ℝ)) (23 * log (D.b : ℝ)) := by
  have hpow : (2 ^ D.e : ℕ) ^ 22 = 2 ^ (22 * D.e) := by rw [← pow_mul, Nat.mul_comm D.e]
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := by
    calc
      _ = ((2 : ℝ) ^ D.e) ^ 22 := by exact_mod_cast hpow.symm
      _ ≤ (2 * √(x : ℝ)) ^ 22 := pow_le_pow_left₀ (by positivity) D.length_mem.2 _
      _ = _ := by
        have hsqrt : √(x : ℝ) ^ 22 = (x : ℝ) ^ 11 :=
          (pow_mul (√(x : ℝ)) 2 11).trans (congrArg (· ^ 11) (sq_sqrt (Nat.cast_nonneg x)))
        rw [mul_pow, hsqrt]
  have hxb : x ^ 13 ≤ D.b :=
    ((Nat.pow_le_pow_left D.cutoff_le_x₁ _).trans (pow_le_pow_right₀ D.x₁_pos
      (by decide : 13 ≤ (10 ^ 6 : ℕ)))).trans D.pow_x₁_le_b
  have hM : ((D.p₀ * D.p₁ : ℕ) : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
    have hlo := Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
    have hhi := Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
    rw [← pow_add] at hlo hhi
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le
    D.chainLength_sq_mem_Icc.1 hpow.le hdyadic hxb hM

/-- For admissible data the main amount, the sum of jet costs less capped prime sums
multiplied by the chain length and initial rank, is at least `x⁴ * f * (x * b)`, where `f`
is the number of cyclotomic place labels. No additional rank, scale, or prime-sum bound
is needed. -/
theorem le_mainAmount (D : AdmissibleData P vacuumBound x) :
    let s := 22 * D.e
    let κ : (ZMod (P.q₁ s))ˣ → ℕ := fun σ ↦ if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ s))ˣ * (x * D.b : ℕ) ≤
      (2 ^ D.e : ℕ) * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
        directionAmount univ κ (log ((D.p₀ * D.p₁ : ℕ) / P.jetScale (P.hostField s)))
          (fun σ ↦ P.placePrimeSum s (x * D.b) (fun τ ↦ (κ τ : ℝ)) (κ σ) σ) := by
  intro s κ
  have hC := P.constantBound_le_log vacuumBound D.constant_le
  have hL : 64 ≤ log (D.b : ℝ) :=
    ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans hC
  have hsep : log (D.b : ℝ) ^ 8 ≤ (x : ℝ) :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide)).trans D.log_b_pow_le
  have hdiv : D.x₁ ∣ D.b := (dvd_mul_left D.x₁ (P.q₁ s)).trans D.order_mul_dvd_b
  have hlog : 4 * log (D.x₁ : ℝ) ≤ log (D.b : ℝ) := by
    have hb : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ D.b := by exact_mod_cast D.pow_x₁_le_b
    have h := log_le_log (pow_pos (Nat.cast_pos.mpr D.x₁_pos) _) hb
    rw [log_pow] at h
    norm_num at h
    linarith [log_natCast_nonneg D.x₁]
  have hc : 2 * log (D.b : ℝ) ≤ log ((D.p₀ * D.p₁ : ℕ) / P.jetScale (P.hostField s)) := by
    exact (by linarith : 2 * log (D.b : ℝ) ≤ 20 * log (D.b : ℝ)).trans
      D.log_principalLevel_div_jetScale_mem_Icc.1
  have hcard : (univ : Finset (ZMod (P.q₁ s))ˣ).card = P.q₀.totient * towerDeg s := by
    rw [card_univ, ZMod.card_units_eq_totient, P.totient_q₁, mul_comm]
  have hm : (x : ℝ) ≤ ((2 ^ D.e : ℕ) : ℝ) ^ 2 := by exact_mod_cast D.chainLength_sq_mem_Icc.1
  have hx₄ : 4 ≤ x := by
    have hx₆₄ : (64 : ℝ) ≤ x := hL.trans ((le_self_pow₀ (by linarith) (by decide)).trans
      D.log_b_pow_le)
    exact_mod_cast (by linarith : (4 : ℝ) ≤ x)
  have hsource : 100 * (2 : ℕ) ^ D.e ≤ 3 ^ D.e' + 1 - 2 ^ D.e :=
    hundred_mul_chainLength_le_sourceRank hx₄ D.chainLength_sq_mem_Icc.2 D.rank_mem.1
  have hmpos : 0 < (2 : ℕ) ^ D.e := by positivity
  have hk := exp_neg_two_mul_le_sourceRank D.rank_mem.1
    (by omega : 2 * (2 : ℕ) ^ D.e ≤ 3 ^ D.e' + 2)
  have he := le_mul_directionAmount_of_primeWeight P.d
    (fun σ n ↦ P.placeOfInt s (-(n : ℤ)) * σ) (subset_univ D.bPlaces) D.cutoff_le_x₁ hdiv
    (by linarith : 2 ≤ log (D.b : ℝ)) hsep hlog hc D.towerDeg_le hcard
    ((P.totient_le_constantBound vacuumBound).trans hC) hm hk
  have hinterval : Icc 1 (x * D.b) = Ioc 0 (x * D.b) := Icc_add_one_left_eq_Ioc 0 _
  simpa only [κ, card_univ, Nat.cast_mul, Parameters.placePrimeSum_def, hinterval] using he

end TauCeti.OneSidedBound.AdmissibleData
