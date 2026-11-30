/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Lower bounds for prime-counting main terms with an exceptional zero

An exceptional zero at `β` can reduce the main term for primes in an arithmetic progression.
These estimates quantify how much of the main term remains, even when `β` is very close to `1`.
The retained factor is proportional to `min 1 ((1 - β) * log x)`, both for the Chebyshev main term
and for the logarithmic-integral main term. There is no dependence on the modulus before division
by its totient. A scaled gap factor `min 1 ((1 - β) * ℒ / κ)` with `ℒ ≤ log x`, as produced by
Deuring–Heilbronn repulsion, is dominated by the same remaining main term.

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
  have hmin : min 1 u / 2 ≤ min 1 (u / 2) := by
    rw [le_min_iff]
    exact ⟨by linarith [min_le_left (1 : ℝ) u], by linarith [min_le_right (1 : ℝ) u]⟩
  have hgap : min 1 u / 4 ≤ 1 - exp (-(u / 2)) := by
    calc
      _ ≤ min 1 (u / 2) / 2 := by linarith
      _ ≤ _ := min_one_div_two_le_one_sub_exp_neg (by positivity)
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

end Real
end TauCeti
