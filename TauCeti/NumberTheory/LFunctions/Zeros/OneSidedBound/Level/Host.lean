/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AuxiliaryPrimes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LogarithmicWindow
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrincipalLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WindowSupply

/-!
# The auxiliary prime pair and the host level prime

The same uniform prime-window estimate supplies the two auxiliary primes and the final level
prime. The auxiliary pair has an integral norm witness in the imaginary quadratic base. Its
product enters the logarithmic endpoint for the final prime, whose norm witness is in the
cyclotomic host. The endpoint uses the actual root discriminant and two-cutoff weights.

This choice is the prime-selection step of `New.Parameters.IsLargeScale.exists_isAdmissibleData`
in `grh/src/New/Reduction/Data/Existence.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Filter NumberField NumberField.IsCMField Real Set
open scoped BigOperators

namespace TauCeti.OneSidedBound.Parameters

/-- At the two-cutoff scale, `b` is at least `2π` and at least the cyclotomic conductor. -/
private theorem eventually_host_level_scale_bounds (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      ∀ s b : ℕ, P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) → (x : ℝ) ^ ε ≤ log b →
        2 * π ≤ (b : ℝ) ∧ P.q₁ s * P.d ≤ b := by
  have htop := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := ((isLittleO_log_rpow_atTop hε).const_mul_left
    (33 * (P.q₀ * P.d : ℕ) : ℝ)).eventuallyLE
  filter_upwards [htop.eventually_ge_atTop 8, tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop (1 : ℕ)] with x hxε hlogx hx s b hs hlo
  have hlarge : 8 ≤ log b := hxε.trans hlo
  have hb : 0 < (b : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg b), log_zero] at hlarge
    linarith
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hx)
  have hs' : (P.q₂ s : ℝ) ≤ (x : ℝ) ^ (33 * (P.q₀ * P.d) : ℕ) := by exact_mod_cast hs
  rw [norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hx))),
    norm_of_nonneg (rpow_nonneg hxR.le _)] at hlogx
  have hq₂ : (P.q₂ s : ℝ) ≤ b := hs'.trans <| (log_le_log_iff (pow_pos hxR _) hb).mp <| by
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact hlogx.trans hlo
  have hq₂' : P.q₂ s ≤ b := by exact_mod_cast hq₂
  have hq₂pos : 0 < P.q₂ s := by
    rw [P.q₂_def]
    exact pow_pos (Nat.mul_pos P.q₀_pos P.prime_d.pos) _
  exact ⟨by linarith only [hlarge, Real.pi_lt_four, log_le_sub_one_of_pos hb],
    (Nat.le_of_dvd hq₂pos (P.q₁_mul_d_dvd_q₂ s)).trans hq₂'⟩

/-- For sufficiently large `x`, put `W = x^(ε/6)`. If the tower modulus `q₂(s)` satisfies
its polynomial bound in `x`, the chain length satisfies `2 ≤ m ≤ 2√x`, and the cutoffs satisfy
`x ≤ x₁`, `x^ε ≤ log b ≤ x^ε + 1`, and `(log b)^2 ≤ x`, there are two distinct auxiliary
primes in `[b^10, b^11]` and a host level prime `N` with `log N ∈ [U, U + W]` and
`W ≤ √(log b)`. The endpoint `U` is `ThetaLift.logLevelMin` applied to the chain length,
mean log of the two-cutoff weights, auxiliary prime product, host root discriminant, and
`log b`. All three primes are `1` modulo `q₂(s)^2`. The auxiliary
product is an integral norm from `ℚ(√-d)`; `N` is a conjugate product of an integer in
`ℚ(√-d, ζ_{q₁(s)})`. The threshold is uniform in the tower, cutoffs, and large-weight places. -/
theorem eventually_exists_auxiliary_prime_pair_and_host_level_prime_with_norms
    (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let W := (x : ℝ) ^ (ε / 6)
      ∀ (s m b x₁ : ℕ) (B : Finset (ZMod (P.q₁ s))ˣ),
        P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) → 2 ≤ m → (m : ℝ) ≤ 2 * √(x : ℝ) → x ≤ x₁ →
        (x : ℝ) ^ ε ≤ log b → log b ≤ (x : ℝ) ^ ε + 1 → log b ^ 2 ≤ (x : ℝ) →
        ∃ p₀ p₁ : ℕ, p₀ ≠ p₁ ∧ p₀.Prime ∧ p₁.Prime ∧
          p₀ ≡ 1 [MOD P.q₂ s ^ 2] ∧ p₁ ≡ 1 [MOD P.q₂ s ^ 2] ∧
          p₀ ∈ Icc (b ^ 10) (b ^ 11) ∧ p₁ ∈ Icc (b ^ 10) (b ^ 11) ∧
          (∃ z : 𝓞 P.baseField,
            z * ringOfIntegersComplexConj P.baseField z = (p₀ : 𝓞 P.baseField) * p₁) ∧
          let U := ThetaLift.logLevelMin m
            (𝔼 v, log ((if v ∈ B then b else x * b / x₁ : ℕ) : ℝ))
            ((p₀ : ℝ) * p₁) (rootDiscr (P.hostField s)) (log b)
          ∃ N : ℕ, N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧ log N ∈ Icc U (U + W) ∧ W ≤ √(log b) ∧
            ∃ z : 𝓞 (P.hostField s), z * ringOfIntegersComplexConj (P.hostField s) z = N := by
  obtain ⟨A, hbounds⟩ := eventually_level_prime_window_bounds (33 * (P.q₀ * P.d)) hε
  have hWtop := (tendsto_rpow_atTop (by positivity : 0 < ε / 6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [P.eventually_host_level_scale_bounds hε,
    hbounds,
    P.eventually_exists_prime_log_mem_Icc_modEq_one hε (A + 7),
    hWtop.eventually (eventually_log_window_bounds 0),
    hWtop.eventually (eventually_exists_auxiliary_prime_pair_norm P.baseField)] with
      x hscale hend hwin hwindow hpair W s m b x₁ B hs hm hmx hx₁ hlo hhi hsq
  obtain ⟨hb, hcond⟩ := hscale s b hs hlo
  have hpow : W ^ 6 = (x : ℝ) ^ ε := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg x)]
    congr 1
    norm_num
  have hlo' := hpow.trans_le hlo
  have hhi' : log b ≤ W ^ 6 + 1 := hpow ▸ hhi
  obtain ⟨hW, _, _, hbW⟩ := hwindow (log b) hlo' hhi'
  have hdvd : P.q₁ s * P.d ∣ P.q₂ s ^ 2 := (P.q₁_mul_d_dvd_q₂ s).trans (dvd_pow_self _ (by decide))
  have hQ : (discr P.baseField).natAbs ∣ P.q₂ s ^ 2 := by
    simpa only [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast] using
      (dvd_mul_left P.d (P.q₁ s)).trans hdvd
  have hwin' (U : ℝ) (hU : U ∈ Icc W (W ^ (A + 7))) :=
    hwin s hs U ⟨(zero_le_one.trans hW).trans hU.1, hU.2⟩
  obtain ⟨p₀, p₁, hp, hp₀, hp₁, hq₀, hq₁, hI₀, hI₁, z, hz⟩ := hpair b (P.q₂ s ^ 2) hlo' hbW hQ
    (fun U hU ↦ hwin' U ⟨hU.1, hU.2.trans (pow_le_pow_right₀ hW (by omega))⟩)
  have hD := P.rootDiscr_mem_Icc s (P.hostField s) P.discr_baseField
  have hD' : rootDiscr (P.hostField s) ∈ Icc 1 (b : ℝ) :=
    ⟨hD.1, hD.2.trans (by exact_mod_cast hcond)⟩
  have hU := logLevelMin_twoCutoff_weights_mem_Icc Finset.univ B hm hx₁ hb hD'
    (p₀ := (p₀ : ℝ)) (p₁ := (p₁ : ℝ))
    ⟨by exact_mod_cast hI₀.1, by exact_mod_cast hI₀.2⟩
    ⟨by exact_mod_cast hI₁.1, by exact_mod_cast hI₁.2⟩
  obtain ⟨_, _, hwidth, _, hcap⟩ := hend hs hmx hlo hsq
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hL : 1 ≤ log b := (one_le_pow₀ hW).trans hlo'
  have hWle : W ≤ W ^ 6 := by simpa using pow_le_pow_right₀ hW (by decide : 1 ≤ 6)
  have hstart := hWle.trans (hlo'.trans (le_mul_of_one_le_left (zero_le_one.trans hL) hm₁))
  have hU' : _ ∈ Icc W (W ^ (A + 7)) := ⟨hstart.trans hU.1,
    hU.2.trans (hcap.trans (pow_le_pow_right₀ hW (by omega)))⟩
  have hfour : 4 ∣ P.q₁ s := P.four_dvd_q₀.trans (P.q₀_dvd_q₁ s)
  obtain ⟨N, hN, hNQ, hNI, w, hw⟩ := ThetaLift.exists_prime_log_mem_Icc_mul_complexConj_eq
    (P.isPrimitiveRoot_hostRoot s) (P.q₁_pos s) hfour ((hfour.trans (dvd_mul_right _ _)).trans hdvd)
    hU' hwin'
  exact ⟨p₀, p₁, hp, hp₀, hp₁, hq₀, hq₁, hI₀, hI₁, ⟨z, hz⟩, N, hN, hNQ, hNI, hwidth, w, hw⟩

end TauCeti.OneSidedBound.Parameters
