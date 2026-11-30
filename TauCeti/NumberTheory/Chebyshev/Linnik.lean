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

The passage from a relative error to a polynomial cutoff follows L. Alpöge's
`exists_prime_modEq_le_rpow_of_primesRel` in his formalization of the Riemann hypothesis for
Dirichlet L-functions (2026), https://github.com/leanprover-community/riemann-hypothesis.
These statements separate its depleted lower bound, gap transfer, and prime cutoff.
-/

public section

open Filter Real

namespace Chebyshev

/-- In a progression with a relative prime-counting estimate of Linnik type, the lower bound
retains the depletion factor `min 1 ((1 - β) * log x)` when the exceptional coefficient is positive.
Take the coefficient `w = 0` if there is no exceptional zero. -/
theorem exists_primeCountAP_ge_of_relative_error {c C : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {q : ℕ} (a : ZMod q) {x β w : ℝ}, 2 ≤ q →
      (q : ℝ) ^ L ≤ x → 2 ≤ x ^ β → w ≤ 1 →
      |(primeCountAP q a x : ℝ) - (TauCeti.Real.logIntegral x -
        w * TauCeti.Real.logIntegral (x ^ β)) / q.totient| ≤
        C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) *
          ((TauCeti.Real.logIntegral x - w * TauCeti.Real.logIntegral (x ^ β)) / q.totient) →
      (if 0 < w then min 1 ((1 - β) * log x) else 1) * x / (4 * q.totient * log x) ≤
        primeCountAP q a x := by
  obtain ⟨L, hL⟩ := Real.exists_mul_exp_neg_div_add_exp_neg_sqrt_le C hc (log_pos one_lt_two)
    one_half_pos
  have hL₀ : (2 : ℝ) ≤ max 2 L := le_max_left ..
  refine ⟨max 2 L, by linarith, fun {q} a {x β w} hq hx hβx hw hrel ↦ ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : 1 ≤ (q : ℝ) := by linarith
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg hq₁
  have hx₄ : 4 ≤ x := calc
    4 ≤ (q : ℝ) ^ 2 := by rw [rpow_two]; nlinarith
    _ ≤ (q : ℝ) ^ max 2 L := rpow_le_rpow_of_exponent_le hq₁ hL₀
    _ ≤ x := hx
  have hx₁ : 1 < x := by linarith
  have hlog := log_pos hx₁
  have herr : C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) ≤ 1 / 2 := by
    refine hL (log_le_log two_pos hqR) ?_
    calc
      L * log (q : ℝ) ≤ max 2 L * log q := mul_le_mul_of_nonneg_right (le_max_right ..) hlogq
      _ = log ((q : ℝ) ^ max 2 L) := (log_rpow (by linarith) _).symm
      _ ≤ log x := log_le_log (by positivity) hx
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
  have h := (neg_le_neg (hrel.trans (mul_le_mul_of_nonneg_right herr hE))).trans
    (neg_abs_le ((primeCountAP q a x : ℝ) - E))
  calc
    μ * x / (4 * q.totient * log x) = (μ * x / (2 * q.totient * log x)) / 2 := by ring
    _ ≤ _ := by linarith

/-- An effective gap `1 - β ≥ d * q ^ (-s)` in the depleted case gives a
polynomial lower bound for the progression count. When `w ≤ 0`, the same polynomial lower bound
follows without a gap hypothesis. -/
theorem primeCountAP_ge_of_depletion_bound {q : ℕ} (a : ZMod q) {x β w d s : ℝ}
    (hx : 2 ≤ x) (hs : 0 ≤ s)
    (hgap : 0 < w → d * (q : ℝ) ^ (-s) ≤ 1 - β)
    (hcount : (if 0 < w then min 1 ((1 - β) * log x) else 1) * x /
      (4 * q.totient * log x) ≤ primeCountAP q a x) :
    (min 1 (d * log 2) / 4) * x / ((q : ℝ) ^ (s + 1) * log x) ≤ primeCountAP q a x := by
  by_cases hq : q = 0
  · subst q
    simp [zero_rpow (by linarith : s + 1 ≠ 0)]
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
  have hpow : (q : ℝ) ^ (-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hq₁ (neg_nonpos.mpr hs)
  have hm : min 1 (d * log 2) * (q : ℝ) ^ (-s) ≤
      if 0 < w then min 1 ((1 - β) * log x) else 1 := by
    have h₁ : min 1 (d * log 2) * (q : ℝ) ^ (-s) ≤ 1 :=
      (mul_le_of_le_one_right ((lt_min zero_lt_one (mul_pos hd' hlog₂)).le) hpow).trans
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

/-- A lower bound `c * x / (q ^ A * log x)` above the cutoff `q ^ L` puts any prescribed number
of primes in the class `a` below a (possibly larger) power `q ^ P` of its modulus. The exponent
`P` depends only on `A`, `L`, `c` and the number of primes, so a lower bound that is uniform
over moduli and classes gives a uniform polynomial cutoff; the bound is needed only for the
classes one cares about. -/
theorem exists_le_primeCountAP_rpow {A L c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {q : ℕ} (a : ZMod q), 2 ≤ q →
      (∀ {x : ℝ}, (q : ℝ) ^ L ≤ x → c * x / ((q : ℝ) ^ A * log x) ≤ primeCountAP q a x) →
      r ≤ primeCountAP q a ((q : ℝ) ^ P) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ (r : ℝ) ≤ (c / 2) * 2 ^ k := by
    have ht := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).const_mul_atTop
      (half_pos hc)
    exact ((eventually_ge_atTop 0).and (ht.eventually_ge_atTop (r : ℝ))).exists
  let P := max 1 (max L (2 * (A + k)))
  have hP : 1 ≤ P := le_max_left ..
  have hLP : L ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hAP : 2 * (A + k) ≤ P := (le_max_right ..).trans (le_max_right ..)
  refine ⟨P, hP, fun {q} a hq hcount ↦ ?_⟩
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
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
        rw [← hcalc, ← sqrt_eq_rpow, sq_sqrt (zero_lt_one.trans hx).le]
      rw [he]
      field_simp
    _ ≤ c * x / ((q : ℝ) ^ A * log x) := by gcongr
    _ ≤ (primeCountAP q a x : ℝ) := hcount (rpow_le_rpow_of_exponent_le hq₁.le hLP))

end Chebyshev
