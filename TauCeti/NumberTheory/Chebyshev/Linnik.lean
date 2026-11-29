/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm

/-!
# Lower bounds for progression counts in Linnik's range

A relative error bound for the prime count gives a lower bound even in a residue class depleted
by an exceptional zero. An effective gap for that zero then gives a polynomial bound on a cutoff
containing any prescribed number of primes in the class, uniformly in the modulus.

The relative error has the two-exponential shape of Gallagher's prime number theorem in Linnik's
range; see P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339. Here the relative error estimate is an input, not a conclusion.
-/

public section

open Filter Real

namespace Chebyshev

/-- The relative error in Linnik's range is at most one half after enlarging the exponent.
Both estimates are uniform in the modulus. -/
private theorem exists_linnikError_le_half {c C : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 2 ≤ L ∧ ∀ {q x : ℝ}, 2 ≤ q → q ^ L ≤ x →
      C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) ≤ 1 / 2 := by
  have hlim := Real.tendsto_const_mul_exp_neg_mul_atTop 1 hc
  simp only [one_mul] at hlim
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    (hlim.eventually_le_const (show 0 < 1 / (4 * max 1 C) by positivity))
  let L := max 2 (max D (D ^ 2 / log 2))
  have hL : 2 ≤ L := le_max_left ..
  refine ⟨L, hL, fun {q x} hq hx ↦ ?_⟩
  have hq₁ : 1 < q := by linarith
  have hq₀ := zero_lt_one.trans hq₁
  have hlogq := log_pos hq₁
  have hlog : L * log q ≤ log x := by
    simpa only [log_rpow hq₀] using log_le_log (rpow_pos_of_pos hq₀ _) hx
  have hL₁ : D ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hL₂ : D ^ 2 / log 2 ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hD₁ : D ≤ log x / log q := (le_div_iff₀ hlogq).mpr
    ((mul_le_mul_of_nonneg_right hL₁ hlogq.le).trans hlog)
  have hD₂ : D ≤ sqrt (log x) := by
    have hsq : D ^ 2 ≤ log x := calc
      _ ≤ L * log 2 := (div_le_iff₀ (log_pos (by norm_num))).mp hL₂
      _ ≤ L * log q := by gcongr
      _ ≤ _ := hlog
    exact (le_abs_self D).trans (by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt hsq)
  have hpos : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  calc
    _ ≤ max 1 C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    _ ≤ max 1 C * (1 / (4 * max 1 C) + 1 / (4 * max 1 C)) := by
      gcongr
      · simpa only [neg_mul] using hD _ hD₁
      · simpa only [neg_mul] using hD _ hD₂
    _ = _ := by field_simp [hpos.ne']; ring

/-- In a progression with a relative prime-counting estimate of Linnik type, the lower bound
retains the depletion factor `min 1 ((1 - β) * log x)` when the exceptional coefficient is positive.
Take the coefficient `w = 0` if there is no exceptional zero. -/
theorem exists_primeCountAP_ge_of_relative_error {c C : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {q : ℕ} (a : ZMod q) {x β w : ℝ}, 2 ≤ q →
      (q : ℝ) ^ L ≤ x → 1 / 2 ≤ β → w ≤ 1 →
      |(primeCountAP q a x : ℝ) - (TauCeti.Real.logIntegral x -
        w * TauCeti.Real.logIntegral (x ^ β)) / q.totient| ≤
        C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) *
          ((TauCeti.Real.logIntegral x - w * TauCeti.Real.logIntegral (x ^ β)) / q.totient) →
      (if 0 < w then min 1 ((1 - β) * log x) else 1) * x / (4 * q.totient * log x) ≤
        primeCountAP q a x := by
  obtain ⟨L₀, hL₀, herr⟩ := exists_linnikError_le_half (C := C) hc
  refine ⟨L₀, by linarith, fun {q} a {x β w} hq hx hβ hw hrel ↦ ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : 1 ≤ (q : ℝ) := by linarith
  have hx₄ : 4 ≤ x := calc
    4 ≤ (q : ℝ) ^ 2 := by rw [rpow_two]; nlinarith
    _ ≤ (q : ℝ) ^ L₀ := rpow_le_rpow_of_exponent_le hq₁ hL₀
    _ ≤ x := hx
  have hx₁ : 1 < x := by linarith
  have hlog := log_pos hx₁
  have hβx : 2 ≤ x ^ β := by
    calc
      2 = (4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      _ ≤ x ^ (1 / 2 : ℝ) := rpow_le_rpow (by norm_num) hx₄ (by norm_num)
      _ ≤ x ^ β := rpow_le_rpow_of_exponent_le hx₁.le hβ
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  let μ := if 0 < w then min 1 ((1 - β) * log x) else 1
  let E := (TauCeti.Real.logIntegral x - w * TauCeti.Real.logIntegral (x ^ β)) / (q.totient : ℝ)
  by_cases hμ : μ < 0
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hμ.le (by linarith)) (by positivity)).trans
      (Nat.cast_nonneg _)
  replace hμ := le_of_not_gt hμ
  have hmain : μ * x / (2 * q.totient * log x) ≤ E := by
    have hnum : μ * x / (2 * log x) ≤ TauCeti.Real.logIntegral x -
        w * TauCeti.Real.logIntegral (x ^ β) := by
      dsimp only [μ]
      split_ifs with hw₀
      · have hβ' : β ≤ 1 := by
          have hm : 0 ≤ min 1 ((1 - β) * log x) := by simpa only [μ, ite_eq_left hw₀] using hμ
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (le_min_iff.mp hm).2 hlog)
        convert TauCeti.Real.mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow
          hx₁ hβ' hβx hw using 1
        ring
      · have hw' : w ≤ 0 := le_of_not_gt hw₀
        calc
          _ ≤ (x - 2) / log x := by
            rw [one_mul, ← div_div]
            exact div_le_div_of_nonneg_right (by linarith) hlog.le
          _ ≤ TauCeti.Real.logIntegral x := TauCeti.Real.le_logIntegral (by linarith)
          _ ≤ _ := by
            linarith [mul_nonpos_of_nonpos_of_nonneg hw' (TauCeti.Real.logIntegral_nonneg hβx)]
    convert div_le_div_of_nonneg_right hnum hφ.le using 1; ring
  have hE : 0 ≤ E := (by positivity : 0 ≤ μ * x / (2 * q.totient * log x)).trans hmain
  have h := (neg_le_neg (hrel.trans (mul_le_mul_of_nonneg_right (herr hqR hx) hE))).trans
    (neg_abs_le ((primeCountAP q a x : ℝ) - E))
  calc
    μ * x / (4 * q.totient * log x) = (μ * x / (2 * q.totient * log x)) / 2 := by ring
    _ ≤ _ := by linarith

/-- An effective gap `1 - β ≥ d * q ^ (-s)` in the depleted case gives a
polynomial lower bound for the progression count. The other case pays no depletion factor. -/
theorem primeCountAP_ge_of_depletion_bound {q : ℕ} (a : ZMod q) {x β w d s : ℝ}
    (hx : 2 ≤ x) (hs : 0 ≤ s)
    (hgap : 0 < w → d * (q : ℝ) ^ (-s) ≤ 1 - β)
    (hcount : (if 0 < w then min 1 ((1 - β) * log x) else 1) * x /
      (4 * q.totient * log x) ≤ primeCountAP q a x) :
    (min 1 (d * log 2) / 4) * x / ((q : ℝ) ^ (s + 1) * log x) ≤ primeCountAP q a x := by
  by_cases hq : q = 0
  · subst q
    simp [zero_rpow (show s + 1 ≠ 0 by linarith)]
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq₁
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hx₀ : 0 ≤ x := by linarith
  have hlog₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlog := log_le_log (by norm_num : 0 < (2 : ℝ)) hx
  have hlogx := hlog₂.trans_le hlog
  by_cases hd : d ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg ((min_le_right ..).trans
          (mul_nonpos_of_nonpos_of_nonneg hd hlog₂.le)) (by norm_num)) hx₀) (by positivity)).trans
      (Nat.cast_nonneg _)
  have hd' := lt_of_not_ge hd
  have hpow : (q : ℝ) ^ (-s) ≤ 1 := by
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hq₁ (neg_nonpos.mpr hs)
  have hm : min 1 (d * log 2) * (q : ℝ) ^ (-s) ≤
      if 0 < w then min 1 ((1 - β) * log x) else 1 := by
    have h₁ : min 1 (d * log 2) * (q : ℝ) ^ (-s) ≤ 1 := by
      exact (mul_le_of_le_one_right ((lt_min zero_lt_one (mul_pos hd' hlog₂)).le) hpow).trans
        (min_le_left ..)
    split_ifs with hw
    · refine le_min h₁ ?_
      calc
        _ ≤ (d * log 2) * (q : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
        _ = (d * (q : ℝ) ^ (-s)) * log 2 := by ring
        _ ≤ _ := mul_le_mul (hgap hw) hlog hlog₂.le
          ((by positivity : 0 ≤ d * (q : ℝ) ^ (-s)).trans (hgap hw))
    · exact h₁
  calc
    _ = (min 1 (d * log 2) * (q : ℝ) ^ (-s)) * x / (4 * q * log x) := by
      rw [rpow_add hq₀, rpow_one, rpow_neg hq₀.le]
      ring
    _ ≤ (if 0 < w then min 1 ((1 - β) * log x) else 1) * x / (4 * q * log x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hx₀) (by positivity)
    _ ≤ _ := by
      have hden : 0 < 4 * (q.totient : ℝ) * log x :=
        mul_pos (mul_pos (by norm_num) hφ) hlogx
      refine le_trans (div_le_div_of_nonneg_left ?_ hden ?_) hcount
      · exact (mul_nonneg ((by positivity : 0 ≤ min 1 (d * log 2) * (q : ℝ) ^ (-s)).trans hm) hx₀)
      · have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast q.totient_le
        gcongr

/-- A uniform lower bound `c * x / (q ^ A * log x)` above a polynomial cutoff puts any prescribed
number of primes in each reduced class below a (possibly larger) power of its modulus. -/
theorem exists_le_primeCountAP_rpow {q₀ : ℕ} (hmin : 2 ≤ q₀) {A L c : ℝ} (hc : 0 < c)
    (hcount : ∀ {q : ℕ} (a : (ZMod q)ˣ) {x : ℝ}, q₀ ≤ q → (q : ℝ) ^ L ≤ x →
      c * x / ((q : ℝ) ^ A * log x) ≤ primeCountAP q a x) (r : ℕ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {q : ℕ} (a : (ZMod q)ˣ), q₀ ≤ q →
      r ≤ primeCountAP q a ((q : ℝ) ^ P) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ (r : ℝ) ≤ (c / 2) * 2 ^ k := by
    have ht := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).const_mul_atTop
      (half_pos hc)
    exact ((eventually_ge_atTop 0).and (ht.eventually_ge_atTop (r : ℝ))).exists
  let P := max 1 (max L (2 * (A + k)))
  have hP : 1 ≤ P := le_max_left ..
  have hLP : L ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hAP : 2 * (A + k) ≤ P := (le_max_right ..).trans (le_max_right ..)
  refine ⟨P, hP, fun {q} a hq ↦ ?_⟩
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hmin.trans hq
  have hq₁ : 1 < (q : ℝ) := by linarith
  have hq₀ := zero_lt_one.trans hq₁
  let x := (q : ℝ) ^ P
  have hx : 1 < x := one_lt_rpow hq₁ (by linarith)
  have hlog := log_pos hx
  have hlog' : log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    linarith [log_le_rpow_div (zero_lt_one.trans hx).le (ε := 1 / 2) (by norm_num)]
  have hcalc : x ^ (1 / 2 : ℝ) = (q : ℝ) ^ (P / 2) := by
    rw [← rpow_mul hq₀.le, div_eq_mul_inv, div_eq_mul_inv]
    simp
  exact_mod_cast (calc
    (r : ℝ) ≤ (c / 2) * 2 ^ k := hk.2
    _ ≤ (c / 2) * (q : ℝ) ^ k := by gcongr; exact hk.1
    _ ≤ (c / 2) * (q : ℝ) ^ (P / 2 - A) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hq₁.le (by linarith)) (by positivity)
    _ = c * x / ((q : ℝ) ^ A * (2 * x ^ (1 / 2 : ℝ))) := by
      rw [rpow_sub hq₀, hcalc]
      have he : x = ((q : ℝ) ^ (P / 2)) ^ 2 := by
        dsimp only [x]
        rw [← rpow_two, ← rpow_mul hq₀.le, div_mul_cancel₀ _ two_ne_zero]
      rw [he]
      field_simp
    _ ≤ c * x / ((q : ℝ) ^ A * log x) := by gcongr
    _ ≤ (primeCountAP q a x : ℝ) := hcount a hq (rpow_le_rpow_of_exponent_le hq₁.le hLP))

end Chebyshev
