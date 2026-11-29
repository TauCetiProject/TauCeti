/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LogarithmicWindow
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrincipalLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WindowSupply
import TauCeti.NumberTheory.NumberField.CMField.QuadraticNorm

/-!
# Level primes in the cyclotomic tower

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

/-- At the two-cutoff scale, both auxiliary prime searches fit below `W^7`, and the
cyclotomic conductor is at most `b`. -/
private theorem eventually_host_level_scale_bounds (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let W := (x : ℝ) ^ (ε / 6)
      ∀ s b : ℕ, P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) → W ^ 6 ≤ log b → log b ≤ W ^ 6 + 1 →
        2 * π ≤ (b : ℝ) ∧ 11 * log b ≤ W ^ 7 ∧ P.q₁ s * P.d ≤ b := by
  have hWtop := (tendsto_rpow_atTop (by positivity : 0 < ε / 6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := ((isLittleO_log_rpow_atTop hε).const_mul_left
    (33 * (P.q₀ * P.d : ℕ) : ℝ)).eventuallyLE
  filter_upwards [hWtop.eventually_ge_atTop 22, tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop (1 : ℕ)] with x hW hlogx hx W s b hs hlo hhi
  have hW' : 22 ≤ W := hW
  have hW₆ : 22 ≤ W ^ 6 := hW'.trans (by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ W) (by decide : 1 ≤ 6))
  have hb : 0 < (b : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg b), log_zero] at hlo
    linarith
  have haux : 11 * log b ≤ W ^ 7 := by
    rw [pow_succ]
    nlinarith only [hW₆, hhi, mul_le_mul_of_nonneg_left hW' (by positivity : 0 ≤ W ^ 6)]
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hx)
  have hpow : W ^ 6 = (x : ℝ) ^ ε := by
    rw [← rpow_mul_natCast hxR.le]
    congr 1
    push_cast
    ring
  have hs' : (P.q₂ s : ℝ) ≤ (x : ℝ) ^ (33 * (P.q₀ * P.d) : ℕ) := by exact_mod_cast hs
  rw [norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hx))),
    norm_of_nonneg (rpow_nonneg hxR.le _)] at hlogx
  have hq₂ : (P.q₂ s : ℝ) ≤ b := hs'.trans <| (log_le_log_iff (pow_pos hxR _) hb).mp <| by
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact hlogx.trans (hpow.ge.trans hlo)
  have hq₂' : P.q₂ s ≤ b := by exact_mod_cast hq₂
  have hq₂pos : 0 < P.q₂ s := by
    rw [P.q₂_def]
    exact pow_pos (Nat.mul_pos P.q₀_pos P.prime_d.pos) _
  exact ⟨by linarith only [hW₆, Real.pi_lt_four, log_le_sub_one_of_pos hb, hlo],
    haux, (Nat.le_of_dvd hq₂pos (P.q₁_mul_d_dvd_q₂ s)).trans hq₂'⟩

/-- At every sufficiently large cutoff `x`, choose the distinct auxiliary primes in
`[b^10, b^11]` and the final prime in the logarithmic window determined by their product.
All three are `1` modulo `q₂(s)^2`. The product of the first two is an integral norm from
`ℚ(√-d)`; the last is a conjugate product of an integer in `ℚ(√-d, ζ_{q₁(s)})`.
The threshold is uniform in the tower, the cutoffs, and the choice of large-weight places. -/
theorem eventually_exists_host_level_primes_with_norms (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let W := (x : ℝ) ^ (ε / 6)
      ∀ (s m b x₁ : ℕ) (B : Finset (ZMod (P.q₁ s))ˣ),
        P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) → 2 ≤ m → (m : ℝ) ≤ 2 * √(x : ℝ) → x ≤ x₁ →
        W ^ 6 ≤ log b → log b ≤ W ^ 6 + 1 →
        ∃ p₀ p₁ : ℕ, p₀ ≠ p₁ ∧ p₀.Prime ∧ p₁.Prime ∧
          p₀ ≡ 1 [MOD P.q₂ s ^ 2] ∧ p₁ ≡ 1 [MOD P.q₂ s ^ 2] ∧
          p₀ ∈ Icc (b ^ 10) (b ^ 11) ∧ p₁ ∈ Icc (b ^ 10) (b ^ 11) ∧
          (∃ z : 𝓞 P.baseField, Algebra.norm ℤ z = (p₀ : ℤ) * p₁) ∧
          let U := ThetaLift.logLevelMin m
            (𝔼 v, log ((if v ∈ B then b else x * b / x₁ : ℕ) : ℝ))
            ((p₀ : ℝ) * p₁) (rootDiscr (P.hostField s)) (log b)
          ∃ N : ℕ, N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧ log N ∈ Icc U (U + √(log b)) ∧
            ∃ z : 𝓞 (P.hostField s), z * ringOfIntegersComplexConj (P.hostField s) z = N := by
  let : Algebra.IsQuadraticExtension ℚ P.baseField := ⟨P.finrank_baseField⟩
  let : IsAbelianGalois ℚ P.baseField :=
    .of_algHom (IsScalarTower.toAlgHom ℚ P.baseField (P.hostField 0))
  obtain ⟨A, hA⟩ := exists_nat_ge ((66 * P.q₀ * P.d : ℝ) / (ε / 6))
  have hA' : (66 : ℝ) * P.q₀ * P.d ≤ (ε / 6) * A := by
    simpa only [mul_comm (ε / 6)] using (div_le_iff₀ (by positivity : 0 < ε / 6)).mp hA
  have hWtop := (tendsto_rpow_atTop (by positivity : 0 < ε / 6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [P.eventually_host_level_scale_bounds hε,
    P.eventually_level_prime_window_bounds hA',
    P.eventually_exists_prime_log_mem_Icc_modEq_one hε (A + 7), hWtop.eventually_ge_atTop 1,
    hWtop.eventually (eventually_exists_auxiliary_prime_pair_norm P.baseField)] with
      x hscale hend hwin hW hpair W s m b x₁ B hs hm hmx hx₁ hlo hhi
  obtain ⟨hb, hbW, hcond⟩ := hscale s b hs hlo hhi
  have hdvd : P.q₁ s * P.d ∣ P.q₂ s ^ 2 := (P.q₁_mul_d_dvd_q₂ s).trans (dvd_pow_self _ (by decide))
  have hQ : (discr P.baseField).natAbs ∣ P.q₂ s ^ 2 := by
    simpa only [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast] using
      (dvd_mul_left P.d (P.q₁ s)).trans hdvd
  have hwin' (U : ℝ) (hU : U ∈ Icc W (W ^ (A + 7))) :=
    hwin s hs U ⟨(zero_le_one.trans hW).trans hU.1, hU.2⟩
  obtain ⟨p₀, p₁, hp, hp₀, hp₁, hq₀, hq₁, hI₀, hI₁, z, hz⟩ := hpair b (P.q₂ s ^ 2) hlo hbW hQ
    (fun U hU ↦ hwin' U ⟨hU.1, hU.2.trans (pow_le_pow_right₀ hW (by omega))⟩)
  refine ⟨p₀, p₁, hp, hp₀, hp₁, hq₀, hq₁, hI₀, hI₁, ⟨z, ?_⟩, ?_⟩
  · apply (Int.cast_injective (α := 𝓞 P.baseField))
    simpa only [z.intCast_norm_eq_mul_complexConj, Int.cast_mul, Int.cast_natCast] using hz
  have hD := P.rootDiscr_mem_Icc s (P.hostField s) P.discr_baseField
  have hD' : rootDiscr (P.hostField s) ∈ Icc 1 (b : ℝ) :=
    ⟨hD.1, hD.2.trans (by exact_mod_cast hcond)⟩
  have hU := logLevelMin_twoCutoff_weights_mem_Icc Finset.univ B hm hx₁ hb hD'
    (p₀ := (p₀ : ℝ)) (p₁ := (p₁ : ℝ))
    ⟨by exact_mod_cast hI₀.1, by exact_mod_cast hI₀.2⟩
    ⟨by exact_mod_cast hI₁.1, by exact_mod_cast hI₁.2⟩
  obtain ⟨hU', hwidth, -⟩ := hend s m (log b) _ hs (by omega) hmx hlo hhi hU.1 hU.2
  have hfour : 4 ∣ P.q₁ s := ((by norm_num : 4 ∣ 18480).trans P.dvd_q₀).trans (P.q₀_dvd_q₁ s)
  exact ThetaLift.exists_prime_log_mem_Icc_mul_complexConj_eq (P.isPrimitiveRoot_hostRoot s)
    (P.q₁_pos s) hfour ((hfour.trans (dvd_mul_right _ _)).trans hdvd) hU' hwidth hwin'

end TauCeti.OneSidedBound.Parameters
