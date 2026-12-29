/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul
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

The lower bound `y ^ x e^(-y) ≤ Γ(x + 1)` holds for `x, y ≥ 0`, in particular
`(x / e) ^ x ≤ Γ(x + 1)`, and the upper bound `Γ(x + 1) ≤ a / (a - 1) (a x / e) ^ x` holds for
`x ≥ 0` and `a > 1`. Hence `Γ(1 + n / k)` and `(n!)^(1 / k)` agree up to explicit geometric factors
for `k ≥ 0`.

## Main results

* `Real.Gamma_le_exp_mul_log_add`: `Γ(x) ≤ exp ((x + 3) log (x + 3) + (a (a + 1))⁻¹)` for
  `0 < a ≤ x`.
* `Real.rpow_mul_exp_neg_le_Gamma_add_one`: `y ^ x e^(-y) ≤ Γ(x + 1)` for `x, y ≥ 0`.
* `Real.Gamma_add_one_le_mul_rpow_mul_exp_neg`: `Γ(x + 1) ≤ a / (a - 1) (a x / e) ^ x` for `x ≥ 0`
  and `a > 1`.
* `Real.Gamma_add_one_le_of_le_exp_mul`: the same upper bound in terms of `R ^ x` when
  `x ≤ e^δ R`.
* `Real.eventually_exists_exp_lt_rpow_div_Gamma`: for large `R` some term of
  `∑ R^(α k) / Γ(α k + b)` exceeds `exp ((1 - ε) R)`.
* `Real.Gamma_one_add_natCast_div_le`,
  `Real.pow_mul_factorial_rpow_le_Gamma_one_add_natCast_div`: `Γ(1 + n / k)` lies between
  geometric multiples of `(n!)^(1 / k)` for `k ≥ 0`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, §5.1.
-/

public section

open scoped Nat
open Real Set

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

open MeasureTheory Filter
open scoped Topology

/-- The maximum of `t ^ x e^(-t)` is at most `Γ(x + 1)`: `y ^ x e^(-y) ≤ Γ(x + 1)` for
`x, y ≥ 0`. At `y = x` this is the Stirling-type lower bound `(x / e) ^ x ≤ Γ(x + 1)`. -/
theorem rpow_mul_exp_neg_le_Gamma_add_one {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    y ^ x * exp (-y) ≤ Gamma (x + 1) := by
  have hint : IntegrableOn (fun t ↦ exp (-t) * t ^ x) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := x + 1) (by linarith)
  rw [Gamma_eq_integral (by linarith), add_sub_cancel_right, ← integral_exp_neg_Ioi y,
    ← integral_const_mul]
  refine (setIntegral_mono_on ((integrableOn_exp_neg_Ioi y).const_mul _)
    (hint.mono_set (Ioi_subset_Ioi hy)) measurableSet_Ioi fun t ht ↦ ?_).trans
    (setIntegral_mono_set hint ?_ (.of_forall fun _ ht ↦ Ioi_subset_Ioi hy ht))
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hy (mem_Ioi.1 ht).le hx) (exp_pos _).le
  · exact (ae_restrict_iff' measurableSet_Ioi).2 <| .of_forall fun t ht ↦
      mul_nonneg (exp_pos _).le (rpow_nonneg (mem_Ioi.1 ht).le _)

/-- A Stirling-type upper bound: `Γ(x + 1) ≤ a / (a - 1) (a x / e) ^ x` for `x ≥ 0` and `a > 1`,
written without the division by `e`. -/
theorem Gamma_add_one_le_mul_rpow_mul_exp_neg {a x : ℝ} (ha : 1 < a) (hx : 0 ≤ x) :
    Gamma (x + 1) ≤ a / (a - 1) * ((a * x) ^ x * exp (-x)) := by
  have ha0 : 0 < a := one_pos.trans ha
  have hc : -(1 - a⁻¹) < 0 := by linarith [inv_lt_one_of_one_lt₀ ha]
  have hint : IntegrableOn (fun t ↦ exp (-t) * t ^ x) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := x + 1) (by linarith)
  have h2 : ∫ t in Ioi (0 : ℝ), exp (-(1 - a⁻¹) * t) = a / (a - 1) := by
    have : a - 1 ≠ 0 := sub_ne_zero.2 ha.ne'
    rw [integral_exp_mul_Ioi hc]
    simp only [mul_zero, exp_zero]
    field_simp
  -- the maximum `(a x / e) ^ x` of `t ↦ t ^ x e^(-t / a)`
  have hmax : (x / (exp 1 * a⁻¹)) ^ x = (a * x) ^ x * exp (-x) := by
    rw [div_rpow hx (by positivity), mul_rpow (exp_pos 1).le (inv_nonneg.2 ha0.le), exp_one_rpow,
      inv_rpow ha0.le, mul_rpow ha0.le hx, exp_neg]
    field_simp
  rw [Gamma_eq_integral (by linarith), add_sub_cancel_right]
  refine (setIntegral_mono_on hint ((integrableOn_exp_mul_Ioi hc 0).const_mul
    ((a * x) ^ x * exp (-x))) measurableSet_Ioi fun t ht ↦ ?_).trans_eq
    (by rw [integral_const_mul, h2, mul_comm])
  calc exp (-t) * t ^ x = t ^ x * exp (-(a⁻¹ * t)) * exp (-(1 - a⁻¹) * t) := by
        rw [mul_assoc, ← exp_add, show -(a⁻¹ * t) + -(1 - a⁻¹) * t = -t by ring, mul_comm]
    _ ≤ (a * x) ^ x * exp (-x) * exp (-(1 - a⁻¹) * t) := by
        rw [← hmax]
        gcongr
        exact TauCeti.rpow_mul_exp_neg_mul_le (inv_pos.2 ha0) hx (le_of_lt ht)

/-- A Stirling-type upper bound for `Γ(x + 1)` when `x ≤ e^δ R`, in terms of the power `R^x`:
`Γ(x + 1) ≤ e^δ / (e^δ - 1) e^(-(1 - 2δ) x) R^x` for `δ > 0` and `x ≥ 0`. -/
theorem Gamma_add_one_le_of_le_exp_mul {δ x R : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (hxR : x ≤ exp δ * R) :
    Gamma (x + 1) ≤
      exp δ / (exp δ - 1) * (exp (-(1 - 2 * δ) * x) * R ^ x) := by
  have hδ1 : 1 < exp δ := one_lt_exp_iff.2 hδ
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right (hx.trans hxR) (exp_pos δ)
  have : 0 ≤ exp δ / (exp δ - 1) := div_nonneg (by linarith) (by linarith)
  calc Gamma (x + 1)
      ≤ exp δ / (exp δ - 1) * ((exp δ * x) ^ x * exp (-x)) :=
        Gamma_add_one_le_mul_rpow_mul_exp_neg hδ1 hx
    _ ≤ exp δ / (exp δ - 1) *
        ((exp δ * (exp δ * R)) ^ x * exp (-x)) := by gcongr
    _ = _ := by
        rw [← mul_assoc (exp δ), ← exp_add, mul_rpow (exp_pos _).le hR,
          ← exp_mul, show -(1 - 2 * δ) * x = (δ + δ) * x + -x by ring, exp_add]
        ring

/-- For `α > 0`, real `b` and `ε > 0`, every large `R` has an index `k` with `α k + b > 0` such that
the term `R^(α k) / Γ(α k + b)` of the series `∑ R^(α k) / Γ(α k + b)` exceeds `exp ((1 - ε) R)`. -/
theorem eventually_exists_exp_lt_rpow_div_Gamma {α : ℝ} (hα : 0 < α) (b : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ R in atTop, ∃ k : ℕ, 0 < α * k + b ∧
      exp ((1 - ε) * R) < R ^ (α * k) / Gamma (α * k + b) := by
  set a : ℝ := exp (ε / 4)
  have ha1 : 1 < a := one_lt_exp_iff.2 (by linarith)
  set K : ℝ := a / (a - 1)
  have : 0 < K := div_pos (by linarith) (by linarith)
  set D : ℝ := |1 - ε / 2| * (α + |b - 1|)
  have hlim : Tendsto (fun R : ℝ ↦ K * exp D * (R ^ (b - 1) * exp (-(ε / 2) * R))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b - 1) (ε / 2)
      (half_pos hε)).const_mul (K * exp D)
  filter_upwards [hlim.eventually_lt_const one_pos, eventually_ge_atTop (|b - 1| / (a - 1)),
    eventually_ge_atTop (α + |b - 1| + 1)] with R h1 h2 h3
  have hR : 0 < R := by linarith [abs_nonneg (b - 1)]
  refine ⟨⌊R / α⌋₊, ?_⟩
  set s : ℝ := α * (⌊R / α⌋₊ : ℝ)
  have hsR : s ≤ R := by
    have := Nat.floor_le (div_nonneg hR.le hα.le)
    rwa [le_div_iff₀' hα] at this
  have hRs : R < s + α := by
    have := Nat.lt_floor_add_one (R / α)
    rwa [div_lt_iff₀' hα, mul_add_one] at this
  obtain ⟨hb1, hb2⟩ := abs_le.1 (le_refl |b - 1|)
  have hx : 0 ≤ s + (b - 1) := by linarith
  refine ⟨by linarith, ?_⟩
  have hΓ : Gamma (s + b) ≤
      K * exp D * (R ^ (b - 1) * exp (-(1 - ε / 2) * R)) * R ^ s := by
    have hxR : s + (b - 1) ≤ a * R := by
      linarith [(div_le_iff₀ (sub_pos.2 ha1)).1 h2]
    have hD : -(1 - ε / 2) * (s + (b - 1)) ≤ D + -(1 - ε / 2) * R := by
      have h := (le_abs_self ((1 - ε / 2) * (R - (s + (b - 1))))).trans_eq (abs_mul _ _)
      have hd : |R - (s + (b - 1))| ≤ α + |b - 1| := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (1 - ε / 2))]
    calc Gamma (s + b) = Gamma (s + (b - 1) + 1) := by rw [add_assoc, sub_add_cancel]
      _ ≤ K * (exp (-(1 - ε / 2) * (s + (b - 1))) * R ^ (s + (b - 1))) := by
        have h := Gamma_add_one_le_of_le_exp_mul (by positivity : 0 < ε / 4) hx hxR
        rwa [show 2 * (ε / 4) = ε / 2 by ring] at h
      _ ≤ K * (exp (D + -(1 - ε / 2) * R) * R ^ (s + (b - 1))) := by gcongr
      _ = _ := by rw [exp_add, rpow_add hR]; ring
  rw [lt_div_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
  calc exp ((1 - ε) * R) * Gamma (s + b)
      ≤ exp ((1 - ε) * R) *
        (K * exp D * (R ^ (b - 1) * exp (-(1 - ε / 2) * R)) * R ^ s) := by gcongr
    _ = K * exp D * (R ^ (b - 1) * exp (-(ε / 2) * R)) * R ^ s := by
      rw [show -(ε / 2) * R = (1 - ε) * R + -(1 - ε / 2) * R by ring, exp_add]
      ring
    _ < R ^ s := mul_lt_of_lt_one_left (by positivity) h1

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
  refine (Gamma_add_one_le_mul_rpow_mul_exp_neg one_lt_two (by positivity)).trans ?_
  norm_num only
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
  refine le_trans ?_
    (rpow_mul_exp_neg_le_Gamma_add_one (y := n / k) (by positivity) (by positivity))
  rw [h, mul_pow, hexp, mul_right_comm]
  gcongr

/-- A lower bound on the decay rate of a Laplace integral converts its scaled Gamma
moment into a Gevrey bound of order `1 / k`, with geometric growth in `N`. -/
theorem exp_mul_rpow_mul_Gamma_one_add_natCast_div_le {k c X r : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hr : c * exp (-(k * X)) ≤ r) (N : ℕ) :
    exp (-(k * X)) * ((1 / r) ^ (1 + N / k) * Gamma (1 + N / k)) ≤
      2 * c⁻¹ * (c⁻¹ ^ k⁻¹ * (2 / k) ^ (1 / k)) ^ N * (N ! : ℝ) ^ (1 / k) *
        exp (N * X) := by
  set q := c * exp (-(k * X))
  have hq : 0 < q := by positivity
  have h₁ : (1 / r) ^ (1 + N / k) ≤ (1 / q) ^ (1 + N / k) :=
    rpow_le_rpow (one_div_pos.2 (hq.trans_le hr)).le (one_div_le_one_div_of_le hq hr)
      (by positivity)
  -- `(1 / q) ^ (1 + N / k) = (1 / q) (c ^ (-1 / k) exp X)ᴺ`.
  have h₂ : (1 / q) ^ (1 + N / k) = 1 / q * (c⁻¹ ^ k⁻¹ * exp X) ^ N := by
    have hq' : 1 / q = c⁻¹ * exp (k * X) := by
      rw [one_div, mul_inv, ← exp_neg, neg_neg]
    -- `(1 / q) ^ (N / k) = ((1 / q) ^ (1 / k)) ^ N`
    have h₃ : (1 / q) ^ ((N : ℝ) / k) = ((1 / q) ^ k⁻¹) ^ N := by
      rw [← rpow_mul_natCast (by positivity), inv_mul_eq_div]
    -- `(1 / q) ^ (1 / k) = c ^ (-1 / k) exp X`
    have h₄ : (1 / q) ^ k⁻¹ = c⁻¹ ^ k⁻¹ * exp X := by
      rw [hq', mul_rpow (by positivity) (by positivity), ← exp_mul, mul_comm k X,
        mul_inv_cancel_right₀ hk.ne']
    rw [rpow_add (by positivity), rpow_one, h₃, h₄]
  have hΓ := Gamma_one_add_natCast_div_le hk.le N
  calc exp (-(k * X)) *
        ((1 / r) ^ (1 + N / k) * Gamma (1 + N / k))
      ≤ exp (-(k * X)) *
          ((1 / q) ^ (1 + N / k) * (2 * ((2 / k) ^ (1 / k)) ^ N * (N ! : ℝ) ^ (1 / k))) := by
        gcongr
    _ = 2 * (exp (-(k * X)) / q) *
          (c⁻¹ ^ k⁻¹ * (2 / k) ^ (1 / k)) ^ N * (N ! : ℝ) ^ (1 / k) *
          exp X ^ N := by
        rw [h₂]
        ring
    _ = _ := by
        rw [exp_natCast_mul, div_mul_cancel_right₀ (exp_pos _).ne', one_div]

end Real
