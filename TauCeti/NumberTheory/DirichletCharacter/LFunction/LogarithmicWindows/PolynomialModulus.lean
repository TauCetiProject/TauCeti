/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogarithmicWindows.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.NearOne

/-!
# Primes in logarithmic windows at polynomially bounded moduli

For all sufficiently large widths `W`, the window `[U, U + W]` contains the logarithm
of a prime in every reduced class modulo `q`, uniformly for `0 ≤ U ≤ W ^ A` and
`0 < q ≤ W ^ A`. The near-one estimate for arbitrary polynomially bounded levels supplies
the disk bound used by the prime detector.

The window theorem follows `New.exists_prime_modEq_one_log_mem` in
[`Lib/Analytic/Primes.lean`][short-proof] of lsernau/grh-lean. The use of a subwindow
also permits starting points between zero and the width.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Primes.lean
-/

public section

open Filter Real Set

namespace TauCeti.LSeries

/-- For sufficiently large `W`, every interval `[U, U + W]` with `0 ≤ U ≤ W ^ A`
contains the logarithm of a prime in each reduced class modulo `q`, uniformly for
positive `q ≤ W ^ A`. The threshold depends only on `A`. -/
theorem eventually_exists_prime_log_mem_Icc (A : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ W ^ A →
      ∀ U ∈ Icc 0 (W ^ A), ∀ a : (ZMod q)ˣ,
        ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ log p ∈ Icc U (U + W) := by
  have htop : Tendsto (fun W : ℝ ↦ √(W / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hbounds := LFunctions.eventually_entireLFunction_ne_zero_and_norm_logDeriv_le_near_one
    (2 * (A + 1))
  filter_upwards [eventually_ge_atTop (2 * 2 ^ A : ℝ),
    htop.eventually (eventually_exists_prime_log_mem_Icc_of_logDeriv_bound (2 * (A + 1))),
    htop.eventually hbounds] with W hW hprime hdisk q _ hq U hU a
  have hpow : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
  have hhalf : (2 : ℝ) ^ A ≤ W / 2 := by linarith
  have hhalf₁ := hpow.trans hhalf
  have hsq : √(W / 2) ^ 2 = W / 2 := sq_sqrt (by linarith)
  have hbound : W ^ A ≤ (W / 2) ^ (A + 1) := by
    calc
      W ^ A = (W / 2) ^ A * 2 ^ A := by rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
      _ ≤ (W / 2) ^ (A + 1) := by rw [pow_succ]; gcongr
  have ht : (q.totient : ℝ) ≤ q := Nat.cast_le.mpr q.totient_le
  -- Move the left endpoint up to `W / 2` only if needed, then use width `W / 2`.
  let V := max U (W / 2)
  have hV : V ≤ (W / 2) ^ (A + 1) :=
    max_le (hU.2.trans hbound) (le_self_pow₀ hhalf₁ (Nat.succ_ne_zero A))
  rw [← hsq, ← pow_mul] at hV hbound
  have hq' := hq.trans hbound
  obtain ⟨p, hp, ha, hpI⟩ := hprime (q := q) (U := V)
    (hsq.trans_le (le_max_right _ _)) hV (ht.trans hq')
    (fun χ s hs ↦ hdisk q χ hq' s (by simpa only [one_div] using hs)) a
  refine ⟨p, hp, ha, (le_max_left _ _).trans hpI.1, hpI.2.trans ?_⟩
  rw [hsq]
  have hVle : V ≤ U + W / 2 := max_le (by linarith) (by linarith [hU.1])
  linarith only [hVle]

end TauCeti.LSeries
