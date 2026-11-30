/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow

/-!
# Lower bounds for prime-counting main terms with an exceptional zero

An exceptional zero at `β` can reduce the main term for primes in an arithmetic progression.
These estimates quantify how much of the main term remains, even when `β` is very close to `1`.
The retained factor is proportional to `min 1 ((1 - β) * log x)`, both for the Chebyshev main term
and for the logarithmic-integral main term. There is no dependence on the modulus before division
by its totient. Over a window `[a, b]` the corrected main term keeps the fraction
`1 - a^(β - 1)` of the ordinary increment, and over the square-root window `(√x, x]` this gives
the same `min 1 ((1 - β) * log x)` depletion factor. A scaled gap factor
`min 1 ((1 - β) * ℒ / κ)` with `ℒ ≤ log x`, as produced by Deuring–Heilbronn repulsion, is
dominated by the same remaining main term. In the polynomial range `q^8 ≤ x`, with an
inverse-level gap `d / q ≤ 1 - β`, the logarithmic-integral bound absorbs a square-root error:
`√x` is at most a constant times `exp (-√(log x))` times the main term divided by `φ(q)`.

For the role of this depletion factor in relative prime-counting errors, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339, after (29).
-/

public section

namespace TauCeti

open _root_.Real

/-- Attenuating `x` by `exp (-((1 - β) * log x))` gives the real power `x ^ β`. -/
private theorem mul_exp_neg_sub_mul_log_eq_rpow {x : ℝ} (hx : 0 < x) (β : ℝ) :
    x * exp (-((1 - β) * log x)) = x ^ β := by
  rw [rpow_def_of_pos hx]
  nth_rw 1 [← exp_log hx]
  rw [← exp_add]
  ring_nf

/-- The Chebyshev main term with exceptional coefficient `a ≤ 1` is bounded below by
`x / 4` times `min 1 ((1 - β) * log x)`, provided `x ≥ exp (2 / β)`. In particular,
`log x ≥ 4` suffices for `β ≥ 1/2`. -/
theorem mul_min_one_le_sub_mul_rpow_div {x β a : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hx : exp (2 / β) ≤ x) (ha : a ≤ 1) :
    x * (min 1 ((1 - β) * log x) / 4) ≤ x - a * (x ^ β / β) := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  have hscale := (div_le_iff₀ hβ₀).mp hlog
  let u := (1 - β) * log x
  have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hβ₁) ((by positivity : 0 ≤ 2 / β).trans hlog)
  -- The denominator `β` costs at most half the exponential decay at this cutoff.
  have hlogβ : -log β ≤ u / 2 := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hβ₀)
    rw [log_inv, inv_eq_one_div, div_sub_one hβ₀.ne'] at h
    exact h.trans ((div_le_iff₀ hβ₀).mpr (by
      dsimp [u]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hβ₁) (sub_nonneg.mpr hscale)]))
  have hrpow : x ^ β / β = x * exp (-u - log β) := by
    dsimp only [u]
    rw [exp_sub, exp_log hβ₀, ← mul_div_assoc, mul_exp_neg_sub_mul_log_eq_rpow hx₀]
  have hdecay : a * (x ^ β / β) ≤ x * exp (-(u / 2)) := by
    calc
      _ ≤ x ^ β / β := mul_le_of_le_one_left (by positivity) ha
      _ = x * exp (-u - log β) := hrpow
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hx₀.le
  have hgap : min 1 u / 4 ≤ 1 - exp (-(u / 2)) := min_one_div_four_le_one_sub_exp_neg_half hu
  calc
    _ ≤ x * (1 - exp (-(u / 2))) := mul_le_mul_of_nonneg_left hgap hx₀.le
    _ ≤ _ := by linarith only [hdecay, mul_sub x 1 (exp (-(u / 2))), mul_one x]

/-- A scaled exceptional-gap factor `min 1 ((1 - β) * ℒ / κ)`, with `ℒ ≤ log x`, is dominated by
the Chebyshev main term left after subtracting the exceptional term, up to the factor
`4 * max 1 κ⁻¹`. Here `β = none` means there is no exceptional zero: then the factor is `1`, the
main term is `x`, and the coefficient `a` is irrelevant. This turns an error carrying the gap
factor, such as a zero sum under Deuring–Heilbronn repulsion, into a relative error. -/
theorem mul_min_one_gap_div_le_mul_sub_mul_rpow_div {x ℒ κ a : ℝ} (hx : 0 < x)
    (hV : 4 ≤ log x) (hLV : ℒ ≤ log x) (hκ : 0 < κ) (β : Option ℝ) (ha : β.isSome → a ≤ 1)
    (hβ : ∀ b ∈ β, b ∈ Set.Ico (1 / 2 : ℝ) 1) :
    x * min 1 (β.elim 1 (fun b ↦ (1 - b) * ℒ / κ)) ≤
      4 * max 1 κ⁻¹ * (x - β.elim 0 (fun b ↦ a * (x ^ b / b))) := by
  rcases β with _ | b
  · simp only [Option.elim, min_self, mul_one, sub_zero]
    exact le_mul_of_one_le_left hx.le (by linarith [le_max_left (1 : ℝ) κ⁻¹])
  simp only [Option.elim]
  have hb := hβ b (by simp)
  have hb₀ : 0 < b := by linarith [hb.1]
  have hs : 2 / b ≤ log x := by
    rw [div_le_iff₀ hb₀]
    nlinarith only [hb.1, hV, mul_nonneg (sub_nonneg.mpr hV) hb₀.le]
  have hmain := mul_min_one_le_sub_mul_rpow_div hb₀ hb.2.le ((le_log_iff_exp_le hx).mp hs)
    (ha rfl)
  let M := max 1 κ⁻¹
  let u := (1 - b) * log x
  have hM : 1 ≤ M := le_max_left ..
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hb.2.le) (by linarith)
  have hscaled : (1 - b) * ℒ / κ ≤ M * u := by
    rw [div_eq_mul_inv, mul_comm M]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hLV (sub_nonneg.mpr hb.2.le)) :
      (1 - b) * ℒ ≤ u) (le_max_right (1 : ℝ) κ⁻¹) (inv_nonneg.mpr hκ.le) hu
  have hmin : min 1 ((1 - b) * ℒ / κ) ≤ M * min 1 u := by
    rw [mul_min_of_nonneg _ _ hM₀, mul_one]
    exact le_min ((min_le_left ..).trans hM) ((min_le_right ..).trans hscaled)
  calc
    _ ≤ x * (M * min 1 u) := mul_le_mul_of_nonneg_left hmin hx.le
    _ = (4 * M) * (x * (min 1 u / 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

/-- For `1 ≤ t` and `1/2 ≤ β ≤ 1`, the exceptional term `t ^ β / β` is at most `2 * t`. -/
theorem rpow_div_le_two_mul {t β : ℝ} (ht : 1 ≤ t) (hβ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) :
    t ^ β / β ≤ 2 * t :=
  calc
    t ^ β / β ≤ t / (1 / 2) :=
      div_le_div₀ (by linarith) (by simpa using rpow_le_rpow_of_exponent_le ht hβ₁)
        (by norm_num) hβ
    _ = 2 * t := by ring

namespace Real

/-- The logarithmic-integral main term with exceptional coefficient `a ≤ 1` is bounded below by
`x / (2 log x)` times `min 1 ((1 - β) * log x)` as soon as `x^β ≥ 2` and `x > 1`. -/
theorem mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow {x β a : ℝ} (hx : 1 < x)
    (hβ : β ≤ 1) (h₂ : 2 ≤ x ^ β) (ha : a ≤ 1) :
    x * (min 1 ((1 - β) * log x) / 2) / log x ≤ logIntegral x - a * logIntegral (x ^ β) := by
  have hx₀ := zero_lt_one.trans hx
  have hle : x ^ β ≤ x := by simpa using rpow_le_rpow_of_exponent_le hx.le hβ
  have hβx : 1 < x ^ β := one_lt_two.trans_le h₂
  have hlog := log_pos hx
  have hgap := min_one_div_two_le_one_sub_exp_neg
    (mul_nonneg (sub_nonneg.mpr hβ) hlog.le)
  calc
    _ ≤ x * (1 - exp (-((1 - β) * log x))) / log x := by gcongr
    _ = (x - x ^ β) / log x := by rw [mul_sub, mul_one, mul_exp_neg_sub_mul_log_eq_rpow hx₀]
    _ ≤ logIntegral x - logIntegral (x ^ β) := by
      rw [logIntegral_sub_logIntegral_eq_integral_inv_log hβx hx]
      simpa only [pow_one] using le_integral_inv_log_pow 1 hβx hle
    _ ≤ _ := sub_le_sub_left (mul_le_of_le_one_left (logIntegral_nonneg h₂) ha) _

/-- Subtracting an exceptional contribution with coefficient `c ≤ 1` from the ordinary
main term on `[a,b]` leaves at least the fraction `1 - a^(β - 1)` of the ordinary term. -/
theorem mul_logIntegral_sub_le_logIntegral_sub_mul_rpow_increment {a b β c : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hc : c ≤ 1) :
    (1 - a ^ (β - 1)) * (logIntegral b - logIntegral a) ≤
      (logIntegral b - logIntegral a) - c * (logIntegral (b ^ β) - logIntegral (a ^ β)) := by
  have hnonneg : 0 ≤ logIntegral (b ^ β) - logIntegral (a ^ β) := by
    rcases hβ₀.eq_or_lt with rfl | hβ
    · simp
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log (one_lt_rpow ha hβ)
      (one_lt_rpow (ha.trans_le hab) hβ)]
    simpa only [pow_one] using integral_inv_log_pow_nonneg 1 (one_lt_rpow ha hβ)
      (rpow_le_rpow (zero_lt_one.trans ha).le hab hβ₀)
  rw [sub_mul, one_mul]
  exact sub_le_sub_left ((mul_le_of_le_one_left hnonneg hc).trans
    (logIntegral_rpow_sub_logIntegral_rpow_le ha hab hβ₀ hβ₁)) _

/-- Over a square-root window the logarithmic-integral main term with exceptional coefficient
`c ≤ 1` retains at least `min(1, (1 - β) log x) / 8` times `x / log x`. The estimate is uniform
as `β` approaches `1`. -/
theorem mul_min_one_le_logIntegral_sub_logIntegral_sqrt_sub_mul_rpow_increment {x β c : ℝ}
    (hx : 4 ≤ x) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hc : c ≤ 1) :
    x / (8 * log x) * min 1 ((1 - β) * log x) ≤
      (logIntegral x - logIntegral (√x)) -
        c * (logIntegral (x ^ β) - logIntegral ((√x) ^ β)) := by
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 ≤ x := by linarith
  have hs : 1 < √x := lt_sqrt_of_sq_lt (by simpa using hx₁)
  have hhalf : √x ≤ x / 2 := by
    have htwo : 2 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
    nlinarith only [sq_sqrt hx₀, mul_nonneg (sub_nonneg.mpr htwo) (sqrt_nonneg x)]
  have hsx : √x ≤ x := by linarith
  have hLi : x / (2 * log x) ≤ logIntegral x - logIntegral (√x) := by
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log hs hx₁]
    have h := le_integral_inv_log_pow 1 hs hsx
    simp only [pow_one] at h
    refine le_trans ?_ h
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (log_pos hx₁).le
  have hgap : min 1 ((1 - β) * log x) / 4 ≤ 1 - (√x) ^ (β - 1) := by
    rw [rpow_def_of_pos (zero_lt_one.trans hs), log_sqrt hx₀]
    have he : log x / 2 * (β - 1) = -((1 - β) * log x / 2) := by ring
    rw [he]
    exact min_one_div_four_le_one_sub_exp_neg_half
      (mul_nonneg (sub_nonneg.mpr hβ₁) (log_pos hx₁).le)
  calc
    _ = (min 1 ((1 - β) * log x) / 4) * (x / (2 * log x)) := by ring
    _ ≤ (1 - (√x) ^ (β - 1)) * (logIntegral x - logIntegral (√x)) := by
      have hm : 0 ≤ min 1 ((1 - β) * log x) :=
        le_min zero_le_one (mul_nonneg (sub_nonneg.mpr hβ₁) (log_pos hx₁).le)
      exact mul_le_mul hgap hLi (div_nonneg hx₀ (mul_nonneg (by norm_num) (log_pos hx₁).le))
        ((div_nonneg hm (by norm_num)).trans hgap)
    _ ≤ _ := mul_logIntegral_sub_le_logIntegral_sub_mul_rpow_increment hs hsx hβ₀ hβ₁ hc

/-- A square-root error is bounded by a constant times `exp (-√(log x))` times the
prime-counting main term, uniformly when `q^8 ≤ x` and the exceptional zero has a gap at least
`d / q`. The coefficient `a = 0` gives the estimate without an exceptional term. -/
theorem sqrt_le_mul_exp_neg_sqrt_log_mul_logIntegral_sub_mul_logIntegral_rpow_div_totient
    {d : ℝ} (hd : 0 < d) {q : ℕ} (hq : 0 < q) {x β a : ℝ} (hqx : (q : ℝ) ^ 8 ≤ x)
    (hβx : 2 ≤ x ^ β) (hgap : d / q ≤ 1 - β) (ha : a ≤ 1) :
    √x ≤ (16 * exp 2 / (min 1 d * log 2)) * exp (-√(log x)) *
      ((logIntegral x - a * logIntegral (x ^ β)) / q.totient) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by positivity
  have hδ := (div_pos hd hq₀).le.trans hgap
  have hβ₁ : β ≤ 1 := by linarith
  have hx₂ : 2 ≤ x := hβx.trans (by
    simpa using rpow_le_rpow_of_exponent_le ((one_le_pow₀ hq₁).trans hqx) hβ₁)
  have hx₁ := one_lt_two.trans_le hx₂
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  have hd₀ : 0 < min 1 d := lt_min one_pos hd
  have h₂ : 0 < log 2 := log_pos one_lt_two
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hclipped : min 1 d * log 2 / q ≤ min 1 ((1 - β) * log x) := by
    refine le_min ((div_le_one hq₀).mpr ?_) ?_
    · exact (mul_le_of_le_one_right hd₀.le (by linarith [log_le_sub_one_of_pos two_pos])).trans
        ((min_le_left 1 d).trans hq₁)
    · rw [mul_div_right_comm]
      exact mul_le_mul ((by gcongr; exact min_le_right 1 d : min 1 d / q ≤ d / q).trans hgap)
        (log_le_log two_pos hx₂) h₂.le hδ
  have hmain := mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow hx₁ hβ₁ hβx ha
  have hscale : (q : ℝ) ^ 2 ≤ x ^ (1 / 4 : ℝ) := by
    have h := rpow_le_rpow (by positivity) hqx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← rpow_natCast (q : ℝ) 8, ← rpow_mul (by positivity)] at h
    norm_num [rpow_ofNat] at h ⊢
    exact h
  have hexp : exp (√(log x)) ≤ exp 2 * x ^ (1 / 8 : ℝ) := by
    rw [rpow_def_of_pos hx₀, ← exp_add, exp_le_exp]
    nlinarith [sq_sqrt hl.le, sq_nonneg (√(log x) - 4)]
  have hlog := log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1 / 8)
  have hbudget : (q : ℝ) * q.totient * log x * exp (√(log x)) ≤ 8 * exp 2 * √x := calc
    _ ≤ x ^ (1 / 4 : ℝ) * (x ^ (1 / 8 : ℝ) / (1 / 8)) * (exp 2 * x ^ (1 / 8 : ℝ)) := by
      gcongr
      exact (by gcongr; exact Nat.cast_le.mpr (Nat.totient_le q) :
        (q : ℝ) * q.totient ≤ (q : ℝ) * q).trans (by simpa only [pow_two] using hscale)
    _ = 8 * exp 2 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
    _ = _ := by rw [← rpow_add hx₀, ← rpow_add hx₀, sqrt_eq_rpow]; norm_num
  have hscaled : √x * ((q : ℝ) * q.totient * log x * exp (√(log x))) ≤ 8 * exp 2 * x := calc
    _ ≤ √x * (8 * exp 2 * √x) := mul_le_mul_of_nonneg_left hbudget (sqrt_nonneg x)
    _ = 8 * exp 2 * (√x * √x) := by ac_rfl
    _ = _ := by rw [mul_self_sqrt hx₀.le]
  calc
    √x ≤ (16 * exp 2 / (min 1 d * log 2)) * exp (-√(log x)) *
        ((x * ((min 1 d * log 2 / q) / 2) / log x) / q.totient) := by
      rw [exp_neg]
      field_simp [hd₀.ne', h₂.ne', hq₀.ne', hφ.ne', hl.ne', (exp_pos _).ne']
      nlinarith only [hscaled]
    _ ≤ _ := by gcongr; exact (by gcongr : _ ≤ _).trans hmain

/-- The logarithmic-integral main term with exceptional coefficient `a ≤ 1` is bounded below by
`x / (2 log x)` times the depletion factor, which is `min 1 ((1 - β) * log x)` when `a > 0` and `1`
when `a ≤ 0`, as soon as `x ≥ 4`, `x^β ≥ 2` and the factor is nonnegative. -/
theorem ite_mul_div_le_logIntegral_sub_mul_logIntegral_rpow {x β a : ℝ} (hx : 4 ≤ x)
    (h₂ : 2 ≤ x ^ β) (ha : a ≤ 1) (hμ : 0 ≤ if 0 < a then min 1 ((1 - β) * log x) else 1) :
    (if 0 < a then min 1 ((1 - β) * log x) else 1) * x / (2 * log x) ≤
      logIntegral x - a * logIntegral (x ^ β) := by
  have hx₁ : 1 < x := by linarith
  have hlog := log_pos hx₁
  split_ifs at hμ ⊢ with ha₀
  · have hβ : β ≤ 1 := sub_nonneg.mp (nonneg_of_mul_nonneg_left (le_min_iff.mp hμ).2 hlog)
    convert mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow hx₁ hβ h₂ ha using 1
    ring
  · calc
      _ ≤ (x - 2) / log x := by
        rw [one_mul, ← div_div]
        exact div_le_div_of_nonneg_right (by linarith) hlog.le
      _ ≤ logIntegral x := le_logIntegral (by linarith)
      _ ≤ _ := by
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha₀) (logIntegral_nonneg h₂)]

end Real
end TauCeti
