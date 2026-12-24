/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FactorialLoss
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound

/-!
# Conjugates of the rescaled vacuum value

The size half of the sharpness of the valuation bound for theta derivatives: the number
`t = (M ^ (12 f) ∏_τ B_τ ^ 2) c₀`, with `c₀` a value of the integral vacuum of rank twelve,
`M = p₀ p₁` and `B_τ` the loss products, has all conjugates of absolute value at most
`exp (f m b / k)`. Here `f` is the number of cyclotomic labels, `m = 2 ^ e` the chain length and
`k = 3 ^ e' + 1 - 2 ^ e` the source rank.

* `TauCeti.OneSidedBound.lossProduct_le_pow`: a loss product with `n` factors is at most
  `(l + n) ^ n`.
* `TauCeti.OneSidedBound.AdmissibleData.cast_sourceRank_mem`,
  `TauCeti.OneSidedBound.AdmissibleData.cast_lossFactorCount_le`,
  `TauCeti.OneSidedBound.AdmissibleData.lossFactorCount_le_b`: `x ^ 5 / 2 ≤ k ≤ 4 x ^ 5` and
  `n ≤ 13 b / x ^ 5`, so `n ≤ b`.
* `TauCeti.OneSidedBound.AdmissibleData.mul_log_b_le_sqrt`,
  `TauCeti.OneSidedBound.AdmissibleData.log_p₀_mul_p₁_le`: `1312 log b ≤ √x` and
  `log (p₀ p₁) ≤ 22 log b`.
* `TauCeti.OneSidedBound.AdmissibleData.exponentBudget_le`: the exponent budget
  `12 f log M + 2 f n log (3 b) + 12 C q₁ ^ 2 ≤ f m b / k`, from `(log b) ^ 100 ≤ x`,
  `x ^ 30 ≤ b` and `p₀, p₁ ≤ b ^ 11`.
* `TauCeti.OneSidedBound.AdmissibleData.norm_map_mul_le_exp`: the bound for the conjugates of
  `t`, for any `c₀` whose conjugates are at most `exp (C q₁ ^ 2) ^ 12`, as
  `TauCeti.WeilData.IsVacuumScale.norm_integralVacuum_le_of_eq_prod` gives for the integral vacuum.

Adapted from `New.Data.norm_map_mul_intVacuum_le` in
`src/New/Derivatives/Sharpness/BoundAttained.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the size inequalities come from the
`HasLogBound` class and the vacuum value is that of the integral vacuum at an adelic point; here
the inequalities are proved from the fields of `AdmissibleData`, and the vacuum value is any
complex number with the conjugate bound of the vacuum.
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- The loss product at `l` is at most `(l + n) ^ n`, with `n` the number of its factors. -/
theorem lossProduct_le_pow (b k : ℝ) (l : ℕ) :
    lossProduct b k l ≤ (l + lossFactorCount b k) ^ lossFactorCount b k := by
  rw [lossProduct_def]
  exact (Nat.ascFactorial_le_pow_add _ _).trans (Nat.pow_le_pow_left (by omega) _)

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The source rank `k = 3 ^ e' + 1 - 2 ^ e` lies between `x ^ 5 / 2` and `4 x ^ 5`. -/
theorem cast_sourceRank_mem :
    ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ∈ Set.Icc ((x : ℝ) ^ 5 / 2) (4 * (x : ℝ) ^ 5) := by
  have hle := D.chainLength_le_rank
  have hx : (3 : ℝ) ^ 8 ≤ x := by exact_mod_cast D.three_pow_eight_le_cutoff
  have hr := D.rank_mem
  have hr₁ : (x : ℝ) ^ 5 ≤ (3 : ℝ) ^ D.e' := by exact_mod_cast hr.1
  have hr₂ : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast hr.2
  have hm : (2 : ℝ) ^ D.e ≤ 2 * √(x : ℝ) := D.length_mem.2
  have hs : √(x : ℝ) ≤ x := by
    calc √(x : ℝ) ≤ √((x : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq (Nat.cast_nonneg _)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D.e := one_le_pow₀ (by norm_num)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_ofNat]
  have hx5 : 4 * (x : ℝ) ≤ (x : ℝ) ^ 5 := by
    have : (4 : ℝ) ≤ (x : ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hx 4]
    nlinarith
  constructor <;> nlinarith

/-- The number of loss factors `n = ⌈6 b / k⌉` is at most `13 b / x ^ 5`. -/
theorem cast_lossFactorCount_le :
    (lossFactorCount D.b ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) : ℝ) ≤
      13 * ((D.b : ℝ) / (x : ℝ) ^ 5) := by
  have hK := D.cast_sourceRank_mem
  have hX : (3 : ℝ) ^ 8 ≤ x := by exact_mod_cast D.three_pow_eight_le_cutoff
  have hX5 : (0 : ℝ) < (x : ℝ) ^ 5 := by positivity
  have hB : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hT : (1 : ℝ) ≤ (D.b : ℝ) / (x : ℝ) ^ 5 := by
    rw [le_div_iff₀ hX5, one_mul]
    exact_mod_cast (D.pow_x_le_b (n := 5) (by norm_num))
  have h6 : 6 * (D.b : ℝ) / ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ≤ 12 * ((D.b : ℝ) / (x : ℝ) ^ 5) :=
    calc 6 * (D.b : ℝ) / ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ)
        ≤ 6 * (D.b : ℝ) / ((x : ℝ) ^ 5 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hK.1
      _ = 12 * ((D.b : ℝ) / (x : ℝ) ^ 5) := by field_simp; ring
  have hK0 : (0 : ℝ) < ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) := by linarith [hK.1]
  have := Nat.ceil_lt_add_one (by positivity :
    (0 : ℝ) ≤ 6 * (D.b : ℝ) / ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ))
  rw [lossFactorCount_def]
  linarith

/-- The number of loss factors is at most `b`. -/
theorem lossFactorCount_le_b :
    lossFactorCount D.b ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ≤ D.b := by
  have hX : (3 : ℝ) ^ 8 ≤ x := by exact_mod_cast D.three_pow_eight_le_cutoff
  have hX5 : (13 : ℝ) ≤ (x : ℝ) ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 5)
  have h : 13 * ((D.b : ℝ) / (x : ℝ) ^ 5) ≤ D.b := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left hX5 (Nat.cast_nonneg _) |>.trans_eq' (mul_comm _ _)
  exact_mod_cast D.cast_lossFactorCount_le.trans h

/-- `1312 log b ≤ √x`, from `(log b) ^ 100 ≤ x` and `log b ≥ 64`. -/
theorem mul_log_b_le_sqrt : 1312 * log (D.b : ℝ) ≤ √(x : ℝ) := by
  have hL64 : 64 ≤ log (D.b : ℝ) := D.sixty_four_le_log_b
  have hs : log (D.b : ℝ) ^ 50 ≤ √(x : ℝ) :=
    calc log (D.b : ℝ) ^ 50 = √((log (D.b : ℝ) ^ 50) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = √(log (D.b : ℝ) ^ 100) := by rw [← pow_mul]
      _ ≤ √(x : ℝ) := Real.sqrt_le_sqrt D.log_b_pow_le
  have hL49 : (64 : ℝ) ^ 2 ≤ log (D.b : ℝ) ^ 49 :=
    (pow_le_pow_left₀ (by norm_num) hL64 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have : log (D.b : ℝ) ^ 50 = log (D.b : ℝ) ^ 49 * log (D.b : ℝ) := by ring
  nlinarith

/-- `log (p₀ p₁) ≤ 22 log b`, as `p₀, p₁ ≤ b ^ 11`. -/
theorem log_p₀_mul_p₁_le : log ((D.p₀ : ℝ) * D.p₁) ≤ 22 * log (D.b : ℝ) := by
  have hM : (D.p₀ : ℝ) * D.p₁ ≤ (D.b : ℝ) ^ 22 := by
    have h := Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
    rw [← pow_add] at h
    exact_mod_cast h
  have hM0 : (0 : ℝ) < (D.p₀ : ℝ) * D.p₁ := by
    have := D.prime_p₀.pos
    have := D.prime_p₁.pos
    positivity
  calc log ((D.p₀ : ℝ) * D.p₁) ≤ log ((D.b : ℝ) ^ 22) := Real.log_le_log hM0 hM
    _ = 22 * log (D.b : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]

/-- `x ^ 25 ≤ b / x ^ 5`, as `x ^ 30 ≤ b`. -/
theorem pow_twenty_five_le_b_div : (x : ℝ) ^ 25 ≤ (D.b : ℝ) / (x : ℝ) ^ 5 := by
  have hX : (3 : ℝ) ^ 8 ≤ (x : ℝ) := by exact_mod_cast D.three_pow_eight_le_cutoff
  rw [le_div_iff₀ (by positivity), ← pow_add]
  exact_mod_cast D.pow_x_le_b (n := 30) (by norm_num)

/-- The main term `f m b / k` is at least `328 f (log b) b / x ^ 5`. -/
theorem mul_log_b_mul_le_div_mul_b :
    328 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * log (D.b : ℝ) *
        ((D.b : ℝ) / (x : ℝ) ^ 5) ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * 2 ^ D.e /
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.b := by
  have hK := D.cast_sourceRank_mem
  have hX : (3 : ℝ) ^ 8 ≤ (x : ℝ) := by exact_mod_cast D.three_pow_eight_le_cutoff
  have hK0 : (0 : ℝ) < ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) := by
    have : (0 : ℝ) < (x : ℝ) ^ 5 / 2 := by positivity
    linarith [hK.1]
  calc 328 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * log (D.b : ℝ) *
        ((D.b : ℝ) / (x : ℝ) ^ 5)
      = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((D.b : ℝ) / (x : ℝ) ^ 5) *
          (1312 * log (D.b : ℝ)) / 4 := by ring
    _ ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((D.b : ℝ) / (x : ℝ) ^ 5) *
          √(x : ℝ) / 4 := by
        gcongr
        exact D.mul_log_b_le_sqrt
    _ = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * √(x : ℝ) / (4 * (x : ℝ) ^ 5) *
          D.b := by field_simp
    _ ≤ _ := by
        gcongr ?_ * (D.b : ℝ)
        exact div_le_div₀ (by positivity) (by gcongr; exact D.length_mem.1) hK0 hK.2

/-- **The exponent budget of the rescaled vacuum.** With `f` the number of cyclotomic labels,
`M = p₀ p₁`, `m = 2 ^ e`, `k = 3 ^ e' + 1 - 2 ^ e` and `n = ⌈6 b / k⌉`,
`12 f log M + 2 f n log (3 b) + 12 C q₁ ^ 2 ≤ f m b / k`, where `C` is the vacuum bound. -/
theorem exponentBudget_le :
    12 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * log ((D.p₀ : ℝ) * D.p₁) +
        2 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
          lossFactorCount D.b ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * log (3 * D.b) +
        12 * ((vacuumBound : ℝ) * (P.q₁ (22 * D.e) : ℝ) ^ 2) ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * 2 ^ D.e /
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.b := by
  have hX : (3 : ℝ) ^ 8 ≤ (x : ℝ) := by exact_mod_cast D.three_pow_eight_le_cutoff
  have hX1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hX
  have hF1 : (1 : ℝ) ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) :=
    Nat.one_le_cast.2 Fintype.card_pos
  have hq' : (P.q₁ (22 * D.e) : ℝ) ≤ (x : ℝ) ^ 12 := by exact_mod_cast D.q₁_le_pow_twelve
  have hT := D.pow_twenty_five_le_b_div
  have hB30 : (x : ℝ) ^ 30 ≤ D.b := by exact_mod_cast D.pow_x_le_b (n := 30) (by norm_num)
  have hB3 : (3 : ℝ) ≤ D.b :=
    le_trans (by norm_num) (hX.trans ((le_self_pow₀ hX1 (by norm_num : 30 ≠ 0)).trans hB30))
  have hlogM := D.log_p₀_mul_p₁_le
  have hmain := D.mul_log_b_mul_le_div_mul_b
  have hn := D.cast_lossFactorCount_le
  set F : ℝ := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ)
  set L : ℝ := log (D.b : ℝ)
  set T : ℝ := (D.b : ℝ) / (x : ℝ) ^ 5
  have hT1 : 1 ≤ T := (one_le_pow₀ hX1).trans hT
  have hlog3B : log (3 * (D.b : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) hB3]
  have hC : (vacuumBound : ℝ) ≤ L :=
    (P.vacuumBound_le_constantBound vacuumBound).trans D.constantBound_le_log_b
  have hq : (P.q₁ (22 * D.e) : ℝ) ^ 2 ≤ T :=
    calc (P.q₁ (22 * D.e) : ℝ) ^ 2 ≤ ((x : ℝ) ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hq' 2
      _ = (x : ℝ) ^ 24 := by rw [← pow_mul]
      _ ≤ T := (pow_le_pow_right₀ hX1 (by norm_num)).trans hT
  have e1 : 12 * F * log ((D.p₀ : ℝ) * D.p₁) ≤ 264 * F * L * T :=
    calc 12 * F * log ((D.p₀ : ℝ) * D.p₁) ≤ 12 * F * (22 * L) := by gcongr
      _ = 264 * F * L * 1 := by ring
      _ ≤ 264 * F * L * T := by gcongr
  have e2 : 2 * F * (lossFactorCount D.b ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) : ℝ) *
      log (3 * (D.b : ℝ)) ≤ 52 * F * L * T :=
    calc _ ≤ 2 * F * (13 * T) * (2 * L) :=
          mul_le_mul (by gcongr) hlog3B (Real.log_nonneg (by linarith)) (by positivity)
      _ = 52 * F * L * T := by ring
  have e3 : 12 * ((vacuumBound : ℝ) * (P.q₁ (22 * D.e) : ℝ) ^ 2) ≤ 12 * F * L * T :=
    calc _ ≤ 12 * (L * T) := by gcongr
      _ = 12 * 1 * L * T := by ring
      _ ≤ 12 * F * L * T := by gcongr
  linarith

/-- **The conjugates of the rescaled vacuum value.** Let `l τ ≤ w τ + x ^ 42` at every label,
with `w` the cutoff weight, and let `z` have `‖σ z‖ ≤ exp (C q₁ ^ 2) ^ 12`, as the values of the
integral vacuum of rank twelve do. With `f`, `M = p₀ p₁`, `m = 2 ^ e` and `k = 3 ^ e' + 1 - 2 ^ e`
as in `exponentBudget_le` and `B τ` the loss product at `l τ`,
`‖σ ((M ^ (12 f) ∏_τ B τ ^ 2) z)‖ ≤ exp (f m b / k)`. -/
theorem norm_map_mul_le_exp {l : (ZMod (P.q₁ (22 * D.e)))ˣ → ℕ}
    (hl : ∀ τ, l τ ≤ D.cutoffWeight τ + x ^ 42) {z : ℂ} (σ : ℂ ≃+* ℂ)
    (hz : ‖σ z‖ ≤ Real.exp ((vacuumBound : ℝ) * (P.q₁ (22 * D.e) : ℝ) ^ 2) ^ 12) :
    ‖σ ((((D.p₀ * D.p₁) ^ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * 12) *
        ∏ τ, lossProduct D.b ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) (l τ) ^ 2 : ℕ) : ℂ) * z)‖ ≤
      Real.exp ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * 2 ^ D.e /
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.b) := by
  set f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
  set K : ℝ := ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ)
  set n := lossFactorCount D.b K
  have hn := D.lossFactorCount_le_b
  have hlp (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
      (lossProduct D.b K (l τ) : ℝ) ≤ (3 * (D.b : ℝ)) ^ n := by
    have hw := (D.cutoffWeight_mem_Icc τ).2
    have hx := D.pow_x_le_b (n := 42) (by norm_num)
    have h : lossProduct D.b K (l τ) ≤ (3 * D.b) ^ n :=
      (lossProduct_le_pow _ _ _).trans (Nat.pow_le_pow_left (by linarith [hl τ]) _)
    exact_mod_cast h
  have hM0 : (0 : ℝ) < (D.p₀ : ℝ) * D.p₁ := by
    have := D.prime_p₀.pos
    have := D.prime_p₁.pos
    positivity
  have hB0 : (0 : ℝ) < 3 * (D.b : ℝ) := by
    have := D.b_pos
    positivity
  have hle : (((D.p₀ * D.p₁) ^ (f * 12) * ∏ τ, lossProduct D.b K (l τ) ^ 2 : ℕ) : ℝ) ≤
      Real.exp (12 * (f : ℝ) * log ((D.p₀ : ℝ) * D.p₁) + 2 * (f : ℝ) * n * log (3 * D.b)) := by
    push_cast
    calc ((D.p₀ : ℝ) * D.p₁) ^ (f * 12) * ∏ τ, (lossProduct D.b K (l τ) : ℝ) ^ 2
        ≤ ((D.p₀ : ℝ) * D.p₁) ^ (f * 12) *
            ∏ _τ : (ZMod (P.q₁ (22 * D.e)))ˣ, ((3 * (D.b : ℝ)) ^ n) ^ 2 := by
          gcongr with τ
          exact hlp τ
      _ = ((D.p₀ : ℝ) * D.p₁) ^ (f * 12) * (3 * (D.b : ℝ)) ^ (n * (2 * f)) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul]
      _ = _ := by
          rw [show 12 * (f : ℝ) * log ((D.p₀ : ℝ) * D.p₁) + 2 * (f : ℝ) * n * log (3 * D.b) =
              ((f * 12 : ℕ) : ℝ) * log ((D.p₀ : ℝ) * D.p₁) + ((n * (2 * f) : ℕ) : ℝ) *
                log (3 * D.b) by push_cast; ring,
            Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hM0,
            Real.exp_log hB0]
  rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
  calc _ ≤ Real.exp (12 * (f : ℝ) * log ((D.p₀ : ℝ) * D.p₁) + 2 * (f : ℝ) * n * log (3 * D.b)) *
        Real.exp (12 * ((vacuumBound : ℝ) * (P.q₁ (22 * D.e) : ℝ) ^ 2)) := by
        refine mul_le_mul hle (hz.trans_eq ?_) (norm_nonneg _) (Real.exp_nonneg _)
        rw [← Real.exp_natCast_mul]
        norm_num
    _ = Real.exp (12 * (f : ℝ) * log ((D.p₀ : ℝ) * D.p₁) + 2 * (f : ℝ) * n * log (3 * D.b) +
        12 * ((vacuumBound : ℝ) * (P.q₁ (22 * D.e) : ℝ) ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 D.exponentBudget_le

end AdmissibleData

end TauCeti.OneSidedBound
