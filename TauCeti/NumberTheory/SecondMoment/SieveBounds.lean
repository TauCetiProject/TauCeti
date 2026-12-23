/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.Filling
public import TauCeti.NumberTheory.SecondMoment.SieveError

/-!
# Sieve constants of filling data

The level bound controls the loss in the finite-place floor decay. The rank
bound absorbs the error exponent of the sieve after allowing for the saving
at the places where a vector is fixed. The product of the archimedean error
factors is at most `1 + b⁻⁹`.

Adapted from `two_mul_M_pow_sq_pow_le` in `New/Spanning/MainTerm/FiniteSieveSystem.lean`
and `scaledSiegelConst_mul_error_le` in `New/Spanning/MainTerm/EnergyEstimate.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`, from lsernau/grh-lean
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MeasureTheory NumberField

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

local notation "n" => (ϱ + 1)
local notation "f" => Fintype.card (InfinitePlace E)
local notation "k" => Fintype.card κ

/-- If `n = ϱ + 1` and `f` is the number of infinite places, the level
factor `(2 · (M^f)²)^(n⁶)` is bounded by `b^(n⁹ f)`. -/
theorem two_mul_M_pow_sq_pow_le :
    (2 * ((S.M : ℝ) ^ f) ^ 2) ^ n ^ 6 ≤ S.b ^ (n ^ 9 * f) := by
  have hb : 2 ≤ S.b := by linarith [S.thousand_le_b]
  have hf : 0 < f := Fintype.card_pos
  have hn : 47 ≤ n ^ 3 := by
    have hn' : 47 ≤ n := by have := S.ten_pow_five_le; omega
    exact hn'.trans (Nat.le_self_pow (by decide) _)
  have hexp : 46 * f + 1 ≤ n ^ 3 * f := by
    have := Nat.mul_le_mul_right f hn
    omega
  calc
    _ ≤ (S.b * ((S.b ^ 23) ^ f) ^ 2) ^ n ^ 6 := by
      gcongr
      exact S.M_mem_Icc.2
    _ = S.b ^ ((46 * f + 1) * n ^ 6) := by
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_mul]
      congr 1
      ring
    _ ≤ S.b ^ ((n ^ 3 * f) * n ^ 6) :=
      pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ hexp)
    _ = S.b ^ (n ^ 9 * f) := by
      congr 1
      ring

include S in
/-- The sieve error exponent and the exponent reserved for `s` fixed places fit
within the identity-moment budget `11 k f` whenever `s ≤ f`. -/
theorem mul_pow_nine_mul_add_le_eleven_mul {s : ℕ} (hs : s ≤ f) :
    2404 * n ^ 9 * f + 2 * k * f + 10 + 6 * k * s ≤ 11 * (k * f) := by
  have hn : 0 < n ^ 9 * f := Nat.mul_pos (by positivity) Fintype.card_pos
  have hrank : 2414 * n ^ 9 ≤ k := calc
    _ ≤ 512000 * n ^ 9 := by omega
    _ = 1000 * (2 * ϱ + 2) ^ 9 := by ring
    _ ≤ _ := S.pow_le_card
  have he : 2404 * n ^ 9 * f + 10 ≤ k * f := by
    have h := Nat.mul_le_mul_right f hrank
    have h' : 2414 * n ^ 9 * f = 2404 * n ^ 9 * f + 10 * (n ^ 9 * f) := by ring
    omega
  have hf : 6 * k * s ≤ 6 * k * f := Nat.mul_le_mul_left _ hs
  have hmain : 2 * k * f = 2 * (k * f) := Nat.mul_assoc _ _ _
  have hfix : 6 * k * f = 6 * (k * f) := Nat.mul_assoc _ _ _
  omega

/-- The product of `1 + b⁻¹⁰` over the infinite places is at most `1 + b⁻⁹`. -/
theorem one_add_inv_pow_ten_pow_card_infinitePlace_le :
    (1 + S.b⁻¹ ^ 10) ^ f ≤ 1 + S.b⁻¹ ^ 9 :=
  one_add_inv_pow_ten_pow_le_one_add_inv_pow_nine S.card_infinitePlace_le_div

end TauCeti.SecondMoment.Filling
