/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.PrimeCountAP.Window
public import TauCeti.NumberTheory.LSeries.Quadratic.Depletion
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
import TauCeti.NumberTheory.PrimeCounting.WindowBudget

/-!
# Lower bounds for prime counts in square-root windows

A real zero can deplete a progression, but its effective gap from one controls the loss
in a relative prime-counting estimate. If the logarithm of the window endpoint dominates
`log Y * (log q + log Y)`, the resulting count still exceeds any fixed power below one
of the upper endpoint. This lower bound is useful when discarding primes on the strength
of an absolute power-saving count, rather than a relative estimate.

The relative estimates are inputs, in the form of P. X. Gallagher, *A large sieve density
estimate near σ = 1*, Invent. Math. 11 (1970), 329–339. The use of the prime-count lower
bound in quadratic twist selection follows Levent Alpöge's
[formalization of Dirichlet GRH][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

open Filter Finset Real TauCeti.Real

namespace Chebyshev

/-- Relative endpoint estimates on `(√U, U]` imply a lower bound of order
`U / (q * φ(q) * log U)`, including in a class depleted by a real zero. For a positive
exceptional coefficient it suffices to have a nonprincipal quadratic character at level `q`
with a zero at `β`; a nonpositive coefficient needs no character witness. The constant in the
lower bound is absolute, even when the threshold in `U` depends on the lower bound for `β`. -/
theorem exists_eventually_mul_div_le_card_primeCountAP_window_of_relative_error :
    ∃ d > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (a : ZMod q), ∀ β ∈ Set.Icc δ 1, ∀ w ≤ 1,
      (0 < w → ∃ χ : DirichletCharacter ℂ q, χ.IsQuadratic ∧ χ ≠ 1 ∧ χ.LFunction β = 0) →
      let E := fun x : ℝ ↦ (logIntegral x - w * logIntegral (x ^ β)) / (q.totient : ℝ)
      E U - E U / 5 ≤ (primeCountAP q a U : ℝ) →
      (primeCountAP q a √U : ℝ) ≤ E √U + E √U / 5 →
      d * (U / ((q : ℝ) * q.totient * log U)) ≤
        (#{p ∈ Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊ | ((p : ℕ) : ZMod q) = a} : ℝ) := by
  obtain ⟨D, hD, hgap⟩ := TauCeti.exists_pos_div_level_le_min_one_sub_mul_log_of_LFunction_eq_zero
  let d := min D 1
  refine ⟨d / 4, by positivity [lt_min hD one_pos], fun {δ} hδ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_le_card_primeCountAP_window_of_relative_error hδ]
    with U hU hcount q _ a β hβ w hw hχ E hhi hlo
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hμ : d / q ≤ if 0 < w then min 1 ((1 - β) * log U) else 1 := by
    split_ifs with h
    · obtain ⟨χ, hquad, hne, hzero⟩ := hχ h
      exact (div_le_div_of_nonneg_right (min_le_left _ _) hq₀.le).trans
        (hgap q χ hquad hne hzero hU)
    · rw [div_le_iff₀ hq₀, one_mul]
      exact (min_le_right D 1).trans (by exact_mod_cast hq)
  calc
    _ = (d / q) * U / (4 * log U * (q.totient : ℝ)) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hμ (by linarith))
      (by positivity [log_nonneg (one_le_two.trans hU)])).trans (hcount q a β hβ w hw hhi hlo)

/-- For sufficiently separated scales, a Gallagher-style relative estimate at `U` and
`√U` yields at least `U^γ` primes of the given class in `(√U, U]`, for every fixed `γ < 1`.
The threshold in `Y` is independent of the modulus, class, window endpoint and real zero.
The positive lower bound `δ` on `β` is fixed in advance. Use `w = 0` and `β = 1` for an
estimate without an exceptional term. -/
theorem eventually_rpow_le_card_primeCountAP_window_of_relative_estimate
    {c γ δ : ℝ} (hc : 0 < c) (hγ : γ < 1) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (a : ZMod q) {U : ℝ},
      2 ≤ q → 0 < U → log Y * (log q + log Y) ≤ log U →
      ∀ β ∈ Set.Icc δ 1, ∀ w ≤ 1,
      (0 < w → ∃ χ : DirichletCharacter ℂ q, χ.IsQuadratic ∧ χ ≠ 1 ∧ χ.LFunction β = 0) →
      let E := fun x : ℝ ↦ (logIntegral x - w * logIntegral (x ^ β)) / (q.totient : ℝ)
      (∀ V, V = √U ∨ V = U → |(primeCountAP q a V : ℝ) - E V| ≤
        C * (exp (-c * (log V / log q)) + exp (-c * √(log V))) * E V) →
      U ^ γ ≤ (#{p ∈ Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊ | ((p : ℕ) : ZMod q) = a} : ℝ) := by
  obtain ⟨d, hd, hwindow⟩ := exists_eventually_mul_div_le_card_primeCountAP_window_of_relative_error
  obtain ⟨T, hT⟩ := (hwindow hδ).exists_forall_of_atTop
  obtain ⟨L, hL⟩ := exists_mul_exp_neg_div_add_exp_neg_sqrt_le C hc (log_pos one_lt_two)
    (by norm_num : (0 : ℝ) < 1 / 5)
  let M := max 1 L
  have hM : 0 < 2 * M := mul_pos two_pos (zero_lt_one.trans_le (le_max_left ..))
  filter_upwards [eventually_ge_atTop (max T 4),
    (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop 2,
    eventually_log_bounds_of_log_mul_log_add_log_le_log (inv_pos.mpr hM) 1,
    TauCeti.eventually_rpow_le_mul_div_mul_totient_mul_log hd hγ]
    with Y hY hYδ hlog hpower q _ a U hq hU hsize β hβ w hw hχ E hrel
  have hlogq : log 2 ≤ log (q : ℝ) := log_le_log two_pos (by exact_mod_cast hq)
  obtain ⟨hlogqU, hlogYU⟩ := hlog q U hsize
  have hY₄ : 4 ≤ Y := (le_max_right ..).trans hY
  have hYU : Y ≤ U := (log_le_log_iff (by linarith) hU).mp
    (by simpa only [max_self, one_mul] using hlogYU)
  have hU₄ := hY₄.trans hYU
  have hUs : 2 ≤ √U := le_sqrt_of_sq_le (by norm_num; exact hU₄)
  have hUδ : 2 ≤ (√U) ^ δ := by
    rw [sqrt_eq_rpow, ← rpow_mul hU.le, one_div_mul_eq_div]
    exact hYδ.trans (rpow_le_rpow (by linarith) hYU (half_pos hδ).le)
  -- Absorb the relative error at both endpoints before applying the depleted count bound.
  have herr (V : ℝ) (hV : V = √U ∨ V = U) :
      |(primeCountAP q a V : ℝ) - E V| ≤ E V / 5 := by
    have hsU : √U ≤ U := sqrt_le_self_iff.mpr (.inr (by linarith))
    have hs : √U ≤ V := hV.elim ge_of_eq (fun h ↦ h.symm ▸ hsU)
    have hV₂ := hUs.trans hs
    have hVβ := hUδ.trans ((rpow_le_rpow (sqrt_nonneg U) hs hδ.le).trans
      (rpow_le_rpow_of_exponent_le (one_le_two.trans hV₂) hβ.1))
    have hb := mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow
      (one_lt_two.trans_le hV₂) hβ.2 hVβ hw
    have hb₀ : 0 ≤ V * (min 1 ((1 - β) * log V) / 2) / log V := by
      positivity [sub_nonneg.mpr hβ.2, log_nonneg (one_le_two.trans hV₂)]
    have hmain : 0 ≤ E V := div_nonneg (hb₀.trans hb) (Nat.cast_nonneg _)
    have hscale : L * log q ≤ log V := by
      have hs' := log_le_log (by linarith) hs
      rw [log_sqrt hU.le] at hs'
      have hb := (le_inv_mul_iff₀ hM).mp hlogqU
      nlinarith only [hb, hs', mul_le_mul_of_nonneg_right (le_max_right 1 L)
        ((log_pos one_lt_two).le.trans hlogq)]
    exact (hrel V hV).trans
      ((mul_le_mul_of_nonneg_right (hL hlogq hscale) hmain).trans_eq (by ring))
  have hhi := (neg_le_of_abs_le (herr U (.inr rfl)))
  have hlo := le_of_abs_le (herr (√U) (.inl rfl))
  exact (hpower q U (by omega) hU hsize).trans
    (hT U ((le_max_left ..).trans (hY.trans hYU)) q a β hβ w hw hχ (by linarith) (by linarith))

end Chebyshev
