/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

import TauCeti.Analysis.SpecialFunctions.Log.Factorial
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Geometric

/-!
# Elementary Gamma bounds on the positive real axis

Monotonicity and the factorial values bound Gamma by `exp (O(x log x))`.
The recurrence extends this to every half-line with positive lower endpoint.
Consequently the Gamma moments arising from exponentially decaying Mellin kernels
are bounded by `exp (C (1+R) log (2+R))` uniformly for `R ≥ 0`.

These estimates suffice for order-one growth of split Mellin integrals.
They require no sectorial asymptotic expansion.

The two-sided bound `(x / e) ^ x ≤ Γ(x + 1) ≤ 2 (2 x / e) ^ x` holds for `x ≥ 0`, and
`Γ(1 + n / k)` and `(n!)^(1 / k)` agree up to explicit geometric factors for `k ≥ 0`.
The lower bound, together with monotonicity and the factorial form of Stirling's formula, gives
the leading term of `log Γ(x)` as `x → ∞`.

## Main results

* `Real.Gamma_le_exp_mul_log_add`: `Γ(x) ≤ exp ((x + 3) log (x + 3) + (a (a + 1))⁻¹)` for
  `0 < a ≤ x`.
* `Real.rpow_mul_exp_neg_le_Gamma_add_one`, `Real.Gamma_add_one_le_two_mul_rpow_mul_exp_neg`:
  `(x / e) ^ x ≤ Γ(x + 1) ≤ 2 (2 x / e) ^ x` for `x ≥ 0`.
* `Real.Gamma_one_add_natCast_div_le`,
  `Real.pow_mul_factorial_rpow_le_Gamma_one_add_natCast_div`: `Γ(1 + n / k)` lies between
  geometric multiples of `(n!)^(1 / k)` for `k ≥ 0`.
* `Real.tendsto_log_Gamma_div_sub_log_atTop`: `log Γ(x) = x log x - x + o(x)` as `x → ∞`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, §5.1.
-/

public section

open scoped Nat Topology
open Real Set Filter

namespace Real

/-- For real arguments at least two, Gamma is bounded by the next power of the argument. -/
theorem Gamma_le_add_one_rpow {x : ℝ} (hx : 2 ≤ x) :
    Gamma x ≤ (x + 1) ^ (x + 1) := by
  have hxc : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hcx : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
  have hn : Gamma x ≤ Gamma ((⌈x⌉₊ : ℝ) + 1) :=
    Gamma_strictMonoOn_Ici.monotoneOn hx (show 2 ≤ (⌈x⌉₊ : ℝ) + 1 by linarith)
      (show x ≤ (⌈x⌉₊ : ℝ) + 1 by linarith)
  rw [Gamma_nat_eq_factorial] at hn
  calc
    Gamma x ≤ (⌈x⌉₊.factorial : ℝ) := hn
    _ ≤ (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ := by exact_mod_cast Nat.factorial_le_pow ⌈x⌉₊
    _ = (⌈x⌉₊ : ℝ) ^ (⌈x⌉₊ : ℝ) := (rpow_natCast _ _).symm
    _ ≤ (x + 1) ^ (⌈x⌉₊ : ℝ) := rpow_le_rpow (Nat.cast_nonneg _) hcx (Nat.cast_nonneg _)
    _ ≤ (x + 1) ^ (x + 1) := rpow_le_rpow_of_exponent_le (by linarith) hcx

/-- For real arguments at least two, Gamma is bounded by `exp ((x+1) log (x+1))`. -/
theorem Gamma_le_exp_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Gamma x ≤ exp ((x + 1) * log (x + 1)) := by
  simpa only [rpow_def_of_pos (by linarith : 0 < x + 1), mul_comm] using
    Gamma_le_add_one_rpow hx

/-- A positive lower bound on the argument gives a uniform Gamma upper bound. -/
theorem Gamma_le_exp_mul_log_add {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    Gamma x ≤ exp ((x + 3) * log (x + 3) + (a * (a + 1))⁻¹) := by
  have hx : 0 < x := ha.trans_le hax
  have hden : 0 < a * (a + 1) := by positivity
  have hr : Gamma (x + 2) = x * (x + 1) * Gamma x := by
    rw [show x + 2 = (x + 1) + 1 by ring, Gamma_add_one (by positivity), Gamma_add_one hx.ne']
    ring
  have hG : Gamma x ≤ Gamma (x + 2) / (a * (a + 1)) := by
    apply (le_div_iff₀ hden).mpr
    rw [hr]
    nlinarith [Gamma_pos_of_pos hx, mul_le_mul hax (show a + 1 ≤ x + 1 by linarith)
      (by positivity : 0 ≤ a + 1) hx.le]
  calc
    Gamma x ≤ Gamma (x + 2) / (a * (a + 1)) := hG
    _ ≤ exp ((x + 3) * log (x + 3)) / (a * (a + 1)) := by
      gcongr
      convert Gamma_le_exp_mul_log (x := x + 2) (by linarith) using 1; ring_nf
    _ ≤ exp ((x + 3) * log (x + 3)) * exp ((a * (a + 1))⁻¹) := by
      rw [div_eq_mul_inv]
      gcongr
      linarith [add_one_le_exp ((a * (a + 1))⁻¹)]
    _ = _ := (exp_add _ _).symm

/-- A scaled Gamma moment has logarithmic-exponential growth in its nonnegative exponent. The
base `c` can be any real number, since `c ^ y ≤ |c| ^ y = exp (y log c)` for `c ≠ 0`. -/
theorem exists_rpow_mul_Gamma_div_le_exp_mul_log {α : ℝ} (c : ℝ) (hα : 0 < α) :
    ∃ C > 0, ∀ R ≥ 0,
      c ^ (-(R + 1) / α) * Gamma ((R + 1) / α) / α ≤
        exp (C * (1 + R) * log (2 + R)) := by
  let a := α⁻¹
  have ha : 0 < a := inv_pos.mpr hα
  let K := a + 4
  let B := (a * (a + 1))⁻¹
  have _ : 0 < B := by dsimp [B]; positivity
  let D := B + a
  let C := 2 * D + 2 * |log c| * a + K * (2 * K + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  let x := (R + 1) / α
  have hax : a ≤ x := by
    dsimp [a, x]
    exact (le_div_iff₀ hα).mpr (by rw [inv_mul_cancel₀ hα.ne']; linarith)
  have hx : 0 < x := ha.trans_le hax
  have hxeq : x = a * (1 + R) := by dsimp [x, a]; ring
  have hL := one_half_le_log_two_add hR
  -- `(x + 3) log (x + 3) ≤ (1 + t) log (2 + t)` for `t = x + 2 ≤ (a + 2) (1 + R)`.
  have hylog : (x + 3) * log (x + 3) ≤ K * (2 * K + 1) * (1 + R) * log (2 + R) := by
    have h := add_one_mul_log_add_two_le (t := x + 2) (A := a + 2) hR (by linarith)
      (by linarith) (by rw [hxeq]; nlinarith)
    calc (x + 3) * log (x + 3) ≤ (1 + (x + 2)) * log (2 + (x + 2)) := by
          rw [show 1 + (x + 2) = x + 3 by ring]
          exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) (by linarith)
      _ ≤ K * (2 * K + 1) * (1 + R) * log (2 + R) := h.trans_eq (by dsimp [K]; ring)
  have hpref : c ^ (-(R + 1) / α) ≤ exp (|log c| * x) := by
    have he : -(R + 1) / α = -x := by dsimp [x]; ring
    rw [he]
    refine (le_abs_self _).trans ((abs_rpow_le_exp_log_mul _ _).trans (exp_le_exp.mpr ?_))
    rw [mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs (log c)) hx.le
  have hGi := Gamma_le_exp_mul_log_add ha hax
  have hai : α⁻¹ ≤ exp a := by dsimp [a]; linarith [add_one_le_exp α⁻¹]
  have hbound : c ^ (-(R + 1) / α) * Gamma x / α ≤
      exp (|log c| * x + (x + 3) * log (x + 3) + D) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (exp (|log c| * x) * exp ((x + 3) * log (x + 3) + B)) * exp a :=
        mul_le_mul (mul_le_mul hpref hGi (Gamma_pos_of_pos hx).le (by positivity)) hai
          (inv_nonneg.mpr hα.le) (by positivity)
      _ = _ := by dsimp [D]; rw [← exp_add, ← exp_add]; congr 1; ring
  apply hbound.trans
  apply exp_le_exp.mpr
  have hD' : D ≤ 2 * D * (1 + R) * log (2 + R) := by
    nlinarith [mul_le_mul_of_nonneg_left (one_half_le_one_add_mul_log_two_add hR)
      (by positivity : 0 ≤ 2 * D)]
  have hx' : |log c| * x ≤ 2 * |log c| * a * (1 + R) * log (2 + R) := by
    rw [hxeq]
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * |log c| * a * (1 + R) by positivity)]
  dsimp [C]
  nlinarith

section Stirling

open MeasureTheory

/-- A Stirling-type lower bound: `(x / e) ^ x ≤ Γ(x + 1)` for `x ≥ 0`, written without the
division. -/
theorem rpow_mul_exp_neg_le_Gamma_add_one {x : ℝ} (hx : 0 ≤ x) :
    x ^ x * exp (-x) ≤ Gamma (x + 1) := by
  have hint : IntegrableOn (fun t ↦ exp (-t) * t ^ x) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := x + 1) (by linarith)
  rw [Gamma_eq_integral (by linarith), add_sub_cancel_right, ← integral_exp_neg_Ioi x,
    ← integral_const_mul]
  refine (setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).const_mul _)
    (hint.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi fun t ht ↦ ?_).trans
    (setIntegral_mono_set hint ?_ (.of_forall fun _ ht ↦ Ioi_subset_Ioi hx ht))
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx (mem_Ioi.1 ht).le hx) (exp_pos _).le
  · exact (ae_restrict_iff' measurableSet_Ioi).2 <| .of_forall fun t ht ↦
      mul_nonneg (exp_pos _).le (rpow_nonneg (mem_Ioi.1 ht).le _)

/-- A Stirling-type upper bound: `Γ(x + 1) ≤ 2 (2 x / e) ^ x` for `x ≥ 0`, written without the
division. -/
theorem Gamma_add_one_le_two_mul_rpow_mul_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    Gamma (x + 1) ≤ 2 * ((2 * x) ^ x * exp (-x)) := by
  have hint : IntegrableOn (fun t ↦ exp (-t) * t ^ x) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := x + 1) (by linarith)
  have h2 : ∫ t in Ioi (0 : ℝ), exp (-(1 / 2) * t) = 2 := by
    rw [integral_exp_mul_Ioi (by norm_num)]; norm_num
  rw [Gamma_eq_integral (by linarith), add_sub_cancel_right]
  refine (setIntegral_mono_on hint ((integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num)
    0).const_mul ((2 * x) ^ x * exp (-x))) measurableSet_Ioi fun t ht ↦ ?_).trans_eq
    (by rw [integral_const_mul, h2, mul_comm])
  have ht : 0 < t := ht
  rcases hx.eq_or_lt with rfl | hx
  · simpa using by linarith
  -- `t / (2 x) ≤ exp (t / (2 x) - 1)`, raised to the power `x`.
  have h := rpow_le_rpow (by rw [sub_add_cancel]; positivity)
    (add_one_le_exp (t / (2 * x) - 1)) hx.le
  rw [sub_add_cancel, ← exp_mul, div_rpow ht.le (by positivity), div_le_iff₀ (by positivity)] at h
  calc exp (-t) * t ^ x ≤ exp (-t) * (exp ((t / (2 * x) - 1) * x) * (2 * x) ^ x) := by gcongr
    _ = (2 * x) ^ x * (exp (-t) * exp ((t / (2 * x) - 1) * x)) := by ring
    _ = (2 * x) ^ x * exp (-x) * exp (-(1 / 2) * t) := by
      rw [← exp_add, mul_assoc, ← exp_add]
      congr 2
      field_simp
      ring

end Stirling

/-- For `k ≥ 0`, `Γ(1 + n / k)` is at most a geometric multiple of `(n!)^(1 / k)`. -/
theorem Gamma_one_add_natCast_div_le {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    Gamma (1 + n / k) ≤ 2 * ((2 / k) ^ (1 / k)) ^ n * (n ! : ℝ) ^ (1 / k) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp
  have hexp : exp (-((n : ℝ) / k)) = exp (-n) ^ (1 / k) := by
    rw [← exp_mul]
    congr 1
    ring
  have hfac : (n : ℝ) ^ n * exp (-n) ≤ n ! := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
    exact (div_le_iff₀ (by positivity)).1 (pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
  rw [add_comm]
  refine (Gamma_add_one_le_two_mul_rpow_mul_exp_neg (by positivity)).trans ?_
  rw [mul_natCast_div_rpow zero_le_two hk.le, hexp, mul_assoc _ _ (exp (-n) ^ (1 / k)),
    ← mul_rpow (by positivity) (exp_pos _).le, mul_assoc]
  gcongr

/-- For `k ≥ 0`, `Γ(1 + n / k)` is at least a geometric multiple of `(n!)^(1 / k)`. -/
theorem pow_mul_factorial_rpow_le_Gamma_one_add_natCast_div {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ((1 / k) ^ (1 / k) * exp (-(1 / k))) ^ n * (n ! : ℝ) ^ (1 / k) ≤ Gamma (1 + n / k) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp
  have h := mul_natCast_div_rpow zero_le_one hk.le n
  rw [one_mul] at h
  have hexp : exp (-(1 / k)) ^ n = exp (-((n : ℝ) / k)) := by
    rw [← exp_natCast_mul]
    congr 1
    ring
  have hfac : (n ! : ℝ) ^ (1 / k) ≤ ((n : ℝ) ^ n) ^ (1 / k) :=
    rpow_le_rpow (by positivity) (by exact_mod_cast n.factorial_le_pow) (by positivity)
  rw [add_comm]
  refine le_trans ?_ (rpow_mul_exp_neg_le_Gamma_add_one (by positivity))
  rw [h, mul_pow, hexp, mul_right_comm]
  gcongr

/-- Stirling's formula to leading order: `log Γ(x) = x log x - x + o(x)` as `x → ∞`, in the
form `log Γ(x) / x - log x → -1`. -/
theorem tendsto_log_Gamma_div_sub_log_atTop :
    Tendsto (fun x ↦ log (Gamma x) / x - log x) atTop (𝓝 (-1)) := by
  have hlog : Tendsto (fun x ↦ log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlo : Tendsto (fun x ↦ -1 - log x / x) atTop (𝓝 (-1)) := by
    simpa using tendsto_const_nhds.sub hlog
  have hhi : Tendsto (fun x ↦ -1 + log x / x / 2 + x⁻¹) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds.add (hlog.div_const 2)).add tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    -- `x ^ x e⁻ˣ ≤ Γ(x + 1) = x Γ(x)`.
    have hΓ := Gamma_pos_of_pos hx
    have h := log_le_log (by positivity) (rpow_mul_exp_neg_le_Gamma_add_one hx.le)
    rw [Gamma_add_one hx.ne', log_mul (by positivity) (exp_pos _).ne', log_rpow hx, log_exp,
      log_mul hx.ne' hΓ.ne'] at h
    have hdiff : log (Gamma x) / x - log x - (-1 - log x / x) =
        (log x + log (Gamma x) - (x * log x + -x)) / x := by
      field_simp
      ring
    exact sub_nonneg.1 (hdiff ▸ div_nonneg (sub_nonneg.2 h) hx.le)
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : 0 < x := by linarith
    have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hfl' : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl
    -- `Γ(x) ≤ Γ(⌊x⌋₊ + 1) = ⌊x⌋₊!`, since Gamma increases on `[2, ∞)`.
    have hmono : Gamma x ≤ ⌊x⌋₊ ! := by
      rw [← Gamma_nat_eq_factorial]
      exact Gamma_strictMonoOn_Ici.monotoneOn hx (show (2 : ℝ) ≤ ⌊x⌋₊ + 1 by linarith)
        (Nat.lt_floor_add_one x).le
    have h := (log_le_log (Gamma_pos_of_pos hx0) hmono).trans
      (log_floor_factorial_le (by linarith))
    have hdiff : -1 + log x / x / 2 + x⁻¹ - (log (Gamma x) / x - log x) =
        (x * log x - x + log x / 2 + 1 - log (Gamma x)) / x := by
      field_simp
      ring
    exact sub_nonneg.1 (hdiff ▸ div_nonneg (sub_nonneg.2 h) hx0.le)

end Real
