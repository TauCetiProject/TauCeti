/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrincipalLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WindowSupply

/-!
# Principal-level prime search

Uniform prime windows at the squared tower modulus give two distinct primes in the
prescribed size interval whose product is an integral norm from the imaginary quadratic
base. The resulting principal level determines the logarithmic search interval for the
third prime of a theta-lift chain.

The prime-pair choice is the step preceding the search for the third prime in
`New.Parameters.IsLargeScale.exists_isAdmissibleData` in lsernau/grh-lean,
`grh/src/New/Reduction/Data/Existence.lean` (revision `72fead1`).
-/

public section

open Filter NumberField NumberField.IsCMField Real Set
open scoped NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- At every sufficiently large cutoff `x`, each polynomially bounded tower modulus and
scale `b` with `x^ε ≤ log b` admit a principal-level prime pair. Both primes lie in `[b¹⁰,b¹¹]`
and are `1` modulo `q₂(s)²`; their product is a conjugate norm in the quadratic base.
The threshold is uniform in the tower exponent and there is no upper bound on `b`. -/
theorem eventually_exists_principal_level_prime_pair (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s b : ℕ, P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) →
      (x : ℝ) ^ ε ≤ log b →
      ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧
        p ≡ 1 [MOD P.q₂ s ^ 2] ∧ q ≡ 1 [MOD P.q₂ s ^ 2] ∧
        p ∈ Icc (b ^ 10) (b ^ 11) ∧ q ∈ Icc (b ^ 10) (b ^ 11) ∧
        ∃ z : 𝓞 P.baseField,
          z * ringOfIntegersComplexConj P.baseField z =
            (p : 𝓞 P.baseField) * (q : 𝓞 P.baseField) := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (P.eventually_exists_prime_log_mem_Icc_modEq_one hε 7)
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp
    ((eventually_exists_auxiliary_prime_pair_norm P.baseField).and (eventually_ge_atTop 11))
  have htop : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos hε (by norm_num))).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_ge_atTop W₀),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y₀)] with x hxW hx s b hs hb
  -- Choose the real scale to match the actual value of `log b`, not its lower bound.
  let y := log (b : ℝ) ^ ε⁻¹
  let W := y ^ (ε / 6)
  have hL : 0 ≤ log (b : ℝ) := (rpow_nonneg (Nat.cast_nonneg x) _).trans hb
  have hxy : (x : ℝ) ≤ y := (le_rpow_inv_iff_of_pos (Nat.cast_nonneg x) hL hε).mpr hb
  have hy : 0 ≤ y := (Nat.cast_nonneg x).trans hxy
  have hW : (x : ℝ) ^ (ε / 6) ≤ W := rpow_le_rpow (Nat.cast_nonneg x) hxy (by positivity)
  have hpow : W ^ 6 = log b := by
    dsimp only [W]
    rw [← rpow_mul_natCast hy]
    norm_num [y, rpow_inv_rpow hL hε.ne']
  obtain ⟨hpair, hW₁⟩ := hW₀ W (hxW.trans hW)
  have hbound : (P.q₂ s : ℝ) ≤ y ^ (33 * (P.q₀ * P.d)) :=
    (by exact_mod_cast hs : (P.q₂ s : ℝ) ≤ (x : ℝ) ^ (33 * (P.q₀ * P.d))).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg x) hxy _)
  have hdisc : (discr P.baseField).natAbs ∣ P.q₂ s ^ 2 := by
    rw [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast]
    exact ((dvd_mul_left P.d (P.q₁ s)).trans (P.q₁_mul_d_dvd_q₂ s)).trans
      (dvd_pow_self _ (by decide))
  refine hpair b _ hpow.le ?_ hdisc fun U hU ↦ ?_
  · rw [← hpow, pow_succ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hW₁) (pow_nonneg (by positivity : 0 ≤ W) 6)]
  · exact hy₀ y (hx.trans hxy) s hbound U ⟨(rpow_nonneg hy _).trans hU.1, hU.2⟩

end TauCeti.OneSidedBound.Parameters
