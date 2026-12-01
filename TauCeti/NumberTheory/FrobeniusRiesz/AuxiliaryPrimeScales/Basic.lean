/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.FrobeniusRiesz.AdmissiblePair
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# Search scales for auxiliary prime pairs

In a two-stage search for auxiliary primes, the second progression must enforce splitting of
both the first prime and every prime up to a prescribed cutoff. Chebyshev's bound controls the
cost of the small primes in the modulus. The first prime itself is too large to affect the
small-prime factor condition for the second search. The conductor bound in the second search
can be fixed before the first prime is chosen.

The two windows are those used in Levent Alpöge's proof of the Riemann hypothesis for Dirichlet
L-functions; see `UpperTheory.Top.GChi` in the auxiliary-pair supply argument.
-/

public section

open Filter Real
open scoped Chebyshev Topology

namespace TauCeti

/-- The logarithm of the second progression modulus is bounded by the logarithmic costs
of the dyadic modulus, the chosen prime and all the primes up to `B`. -/
theorem log_admissiblePairModulus_le (B : ℝ) (q : ℕ) :
    log (admissiblePairModulus B q) ≤ log 16 + log q + θ B := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [admissiblePairModulus_def, Nat.lcm_zero_left, mul_zero, Nat.cast_zero, log_zero,
      add_zero]
    positivity [Chebyshev.theta_nonneg B]
  let S := (Nat.primesLE ⌊B⌋₊).erase 2
  have hprod : (∏ p ∈ S, p) ∣ primorial ⌊B⌋₊ := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset _ _)
  have hm : admissiblePairModulus B q ≤ 16 * (q * primorial ⌊B⌋₊) := by
    rw [admissiblePairModulus_def]
    exact Nat.le_of_dvd (by positivity [primorial_pos ⌊B⌋₊])
      (Nat.mul_dvd_mul_left _ ((Nat.lcm_dvd_mul q _).trans (Nat.mul_dvd_mul_left _ hprod)))
  have hP : (primorial ⌊B⌋₊ : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero ⌊B⌋₊
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  calc
    log (admissiblePairModulus B q) ≤ log (↑(16 * (q * primorial ⌊B⌋₊)) : ℝ) :=
      log_le_log (by exact_mod_cast admissiblePairModulus_pos B hq) (by exact_mod_cast hm)
    _ = log 16 + log q + θ B := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.cast_mul, Nat.cast_mul,
        log_mul (by norm_num) (mul_ne_zero hq' hP), log_mul hq' hP]
      push_cast
      ring

/-- The first auxiliary window with upper endpoint `exp (Y^(ε/5))` satisfies the two
logarithmic scale bounds for modulus `8` and accepts the fixed conductor bound `N`. -/
theorem eventually_first_twist_selection_scales {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      let U := exp (Y ^ (ε / 5))
      (1 / 4 : ℝ) * log Y ^ 2 * log 8 ≤ log U ∧
        Y ^ (ε / 6) ≤ log U ∧ log U ≤ Y ^ (ε / 5) * log Y ^ 2 ∧ (N : ℝ) ≤ √U := by
  have hrate : 0 < ε / 5 := by positivity
  have hpow := tendsto_rpow_atTop hrate
  have hmod := ((isLittleO_log_rpow_rpow_atTop (s := ε / 5) 2 hrate).const_mul_left
    (log 8 / 4)).eventuallyLE
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    hmod, hpow.eventually_ge_atTop (2 * log N)] with Y hY hlog hM hN
  dsimp only
  rw [log_exp, sqrt_eq_rpow, ← exp_mul]
  have hB := rpow_nonneg (zero_le_one.trans hY) (ε / 5)
  have hsq : 1 ≤ log Y ^ 2 := (one_le_sq_iff_one_le_abs _).mpr (hlog.trans (le_abs_self _))
  refine ⟨?_, rpow_le_rpow_of_exponent_le hY (by linarith),
    le_mul_of_one_le_right hB hsq, ?_⟩
  · rw [rpow_two, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hB] at hM
    calc
      _ = log 8 / 4 * log Y ^ 2 := by ring
      _ ≤ _ := hM
  by_cases h : N = 0
  · simp [h, exp_nonneg]
  have hpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact (log_le_iff_le_exp hpos).mp (by linarith only [hN])

/-- At the second auxiliary window the common conductor bound `N * exp (Y^(ε/5))`
is at most the square root of the upper endpoint. The logarithm of the product of the
conductor bound and the endpoint is at most `Y^b` for every `b > ε/5`. -/
theorem eventually_second_twist_selection_height {ε b : ℝ} (hε : 0 < ε) (hb : ε / 5 < b)
    {N : ℕ} (hN : 0 < N) :
    ∀ᶠ Y : ℝ in atTop,
      let B := Y ^ (ε / 5)
      let F := (N : ℝ) * exp B
      let U := exp (B * log Y ^ 2)
      1 ≤ F ∧ F ≤ √U ∧ log (F * U) ≤ Y ^ b := by
  have hrate : 0 < ε / 5 := by positivity
  have hcast : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by positivity
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hb)).const_mul_left 3).eventuallyLE
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    (tendsto_rpow_atTop hrate).eventually_ge_atTop (log N), hsmall] with Y hY hlog hNlog hs
  dsimp only
  have hB : 0 ≤ Y ^ (ε / 5) := rpow_nonneg (zero_le_one.trans hY) _
  rw [rpow_two, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hY) _)] at hs
  have hsq : 4 ≤ log Y ^ 2 := by nlinarith only [hlog, sq_nonneg (log Y - 2)]
  refine ⟨one_le_mul_of_one_le_of_one_le hcast (one_le_exp hB), ?_, ?_⟩
  · rw [sqrt_eq_rpow, ← exp_mul, ← exp_log hpos, ← exp_add, exp_le_exp]
    nlinarith only [hNlog, mul_nonneg hB (sub_nonneg.mpr hsq)]
  · rw [log_mul (by positivity) (exp_ne_zero _), log_mul hpos.ne' (exp_ne_zero _),
      log_exp, log_exp]
    calc
      _ ≤ Y ^ (ε / 5) * (3 * log Y ^ 2) := by
        nlinarith only [hNlog, hB, mul_nonneg hB (sub_nonneg.mpr hsq)]
      _ ≤ Y ^ (ε / 5) * Y ^ (b - ε / 5) := mul_le_mul_of_nonneg_left hs hB
      _ = Y ^ b := by rw [← rpow_add (zero_lt_one.trans_le hY), add_sub_cancel]

/-- Uniformly in the first prime `q` selected in `(√(exp B), exp B]`, the second search
uses a reduced class encoding exactly sharp admissibility. Its modulus satisfies the fixed-width
logarithmic size condition, and each prime factor is at most `B = Y^(ε/5)` or exceeds `Y^L`.
The second endpoint is `exp (B * log Y ^ 2)`. -/
theorem eventually_second_twist_selection_scales {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      let B := Y ^ (ε / 5)
      let U := exp (B * log Y ^ 2)
      Y ^ (ε / 6) ≤ log U ∧
      ∀ q : ℕ, q.Prime → q % 8 = 3 → √(exp B) < (q : ℝ) → (q : ℝ) ≤ exp B →
        let M := admissiblePairModulus B q
        0 < M ∧ 8 ∣ M ∧ (1 / 4 : ℝ) * log Y ^ 2 * log M ≤ log U ∧
          (∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ B ∨ Y ^ L < p) ∧
          ∃ a < M, a.Coprime M ∧ ∀ d : ℕ, d.Prime →
            (d ≡ a [MOD M] ↔ IsAdmissibleAuxiliaryPair B 3 q d) := by
  have hrate : 0 < ε / 5 := by positivity
  have hqsize := ((isLittleO_log_rpow_atTop hrate).const_mul_left (2 * L)).eventuallyLE
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hrate).eventually_ge_atTop 4, hqsize] with Y hY hlog hB hL
  dsimp only
  rw [log_exp]
  have hsq : 1 ≤ log Y ^ 2 := (one_le_sq_iff_one_le_abs _).mpr (hlog.trans (le_abs_self _))
  have hpow : Y ^ (ε / 6) ≤ Y ^ (ε / 5) := rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY.le
  refine ⟨hpow.trans (le_mul_of_one_le_right (rpow_nonneg hY₀ _) hsq), ?_⟩
  intro q hq hq8 hqlo hqhi
  have hqlog : log q ≤ Y ^ (ε / 5) := (log_le_iff_le_exp (by exact_mod_cast hq.pos)).mpr hqhi
  have hM : log (admissiblePairModulus (Y ^ (ε / 5)) q) ≤ 4 * Y ^ (ε / 5) := by
    have h16 : (16 : ℝ) = 4 ^ (2 : ℕ) := by norm_num
    have hlog16 : log (16 : ℝ) ≤ 4 := by
      rw [h16, log_pow]
      norm_num
      linarith [log_four_le_two]
    refine (log_admissiblePairModulus_le _ _).trans ?_
    have hθ := (Chebyshev.theta_le_log4_mul_x (rpow_nonneg hY₀ (ε / 5))).trans
      (mul_le_mul_of_nonneg_right log_four_le_two (rpow_nonneg hY₀ (ε / 5)))
    linarith
  refine ⟨admissiblePairModulus_pos _ hq.ne_zero,
    (by decide : 8 ∣ 16).trans (sixteen_dvd_admissiblePairModulus _ _), ?_, ?_,
    exists_coprime_modEq_iff_isAdmissibleAuxiliaryPair _ hq hq8⟩
  · calc
      _ ≤ (1 / 4 : ℝ) * log Y ^ 2 * (4 * Y ^ (ε / 5)) := by gcongr
      _ = _ := by ring
  intro p hp hpM
  rcases (prime_dvd_admissiblePairModulus_iff hq hp).mp hpM with rfl | rfl | hpB
  · exact .inl ((by norm_num : ((2 : ℕ) : ℝ) ≤ 4).trans hB)
  · right
    rw [Real.norm_of_nonneg (rpow_nonneg hY₀ _)] at hL
    have hL' := (le_abs_self (2 * L * log Y)).trans hL
    rw [sqrt_eq_rpow, ← exp_mul] at hqlo
    rw [rpow_def_of_pos (zero_lt_one.trans hY)]
    exact (exp_le_exp.mpr (by linarith only [hL'])).trans_lt hqlo
  · exact .inl hpB

end TauCeti
