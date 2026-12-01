/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.Host
import TauCeti.NumberTheory.NumberField.CMField.QuadraticNorm

/-!
# Admissible data for the signed prime sum

At a large integer cutoff, choose the tower and sparse place labels along with the two
auxiliary primes and the level prime. The level window uses the weights of the very same
sparse set and the product of the chosen auxiliary primes. Its integral norm witness lives
in that tower's CM field, while the auxiliary norm witness lives in the quadratic base.

The data and the choice by logarithmic prime windows follow `New.Data` and
`New.eventually_exists_data` in `grh/src/New/Reduction/Data/{AdmissibleData,Existence}.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public noncomputable section

open Filter NumberField NumberField.IsCMField Real Set
open scoped BigOperators NNReal NumberField

namespace TauCeti.OneSidedBound

/-- The ranks, separated cutoffs, sparse cyclotomic place labels and primes for a theta-lift
chain at `x`. The tower exponent is `22 * e`, where the chain has length `2 ^ e`; the
parameter `vacuumBound` enters the lower bound on the size of the cutoffs. -/
@[ext]
structure AdmissibleData (P : Parameters) (vacuumBound : ℝ≥0) (x : ℕ) where
  /-- The second prime-sum cutoff. -/
  x₁ : ℕ
  /-- The large cutoff and weight on the sparse places. -/
  b : ℕ
  /-- The exponent of the dyadic chain length. -/
  e : ℕ
  /-- The exponent of the ternary target rank. -/
  e' : ℕ
  /-- The sparse set of labels where the weight is `b`. -/
  bPlaces : Finset (ZMod (P.q₁ (22 * e)))ˣ
  /-- The first auxiliary prime. -/
  p₀ : ℕ
  /-- The second auxiliary prime. -/
  p₁ : ℕ
  /-- The level prime. -/
  N : ℕ
  /-- The element of the quadratic base of norm `p₀ * p₁`. -/
  πM : 𝓞 P.baseField
  /-- The element of the host whose product with its conjugate is `N`. -/
  πN : 𝓞 (P.hostField (22 * e))
  /-- The initial cutoff is positive. -/
  x_pos : 0 < x
  /-- The second cutoff is positive. -/
  x₁_pos : 0 < x₁
  /-- The large cutoff is positive. -/
  b_pos : 0 < b
  /-- The lower scale bound coming from the fixed arithmetic constants. -/
  constant_le : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log b)
  /-- The logarithm of the large cutoff is small on the scale of `x`. -/
  log_b_pow_le : log (b : ℝ) ^ (100 : ℕ) ≤ x
  /-- The second cutoff is separated from the initial cutoff. -/
  pow_x_le_x₁ : x ^ (10 ^ 6) ≤ x₁
  /-- The large cutoff is separated from the second cutoff. -/
  pow_x₁_le_b : x₁ ^ (10 ^ 6) ≤ b
  /-- The logarithm of the large cutoff dominates the sixth power of the second logarithm. -/
  log_x₁_pow_le : log (x₁ : ℝ) ^ (6 : ℕ) ≤ log b
  /-- The chain length is a nontrivial power of two. -/
  e_pos : 0 < e
  /-- The target rank is a nontrivial power of three. -/
  e'_pos : 0 < e'
  /-- The dyadic chain length lies between `√x` and `2√x`. -/
  length_mem : (2 : ℝ) ^ e ∈ Icc (√(x : ℝ)) (2 * √(x : ℝ))
  /-- The ternary target rank lies between `x⁵` and `3x⁵`. -/
  rank_mem : (3 : ℕ) ^ e' ∈ Icc (x ^ 5) (3 * x ^ 5)
  /-- The tower exponent is bounded logarithmically in the initial cutoff. -/
  exponent_le : ((22 * e : ℕ) : ℝ) ≤ 32 * log x
  /-- The large cutoff is a multiple of the cyclotomic order times the second cutoff. -/
  order_mul_dvd_b : P.q₁ (22 * e) * x₁ ∣ b
  /-- The places satisfy sparsity up to the product of the source rank and the row step. -/
  isSparse : P.IsSparse (22 * e) ((3 ^ e' + 1 - 2 ^ e) * (5 * 3 ^ e')) bPlaces
  /-- All the sparse places have class `-1` modulo the base modulus. -/
  bPlaces_class : ∀ v ∈ bPlaces, ZMod.unitsMap (P.q₀_dvd_q₁ (22 * e)) v = -1
  /-- The sparse set is large enough to control the ratio of place counts. -/
  towerDeg_le : (towerDeg (22 * e) : ℝ) ≤ bPlaces.card * log b
  /-- The auxiliary primes must be distinct. -/
  p₀_ne_p₁ : p₀ ≠ p₁
  /-- The first auxiliary prime is prime. -/
  prime_p₀ : p₀.Prime
  /-- The second auxiliary prime is prime. -/
  prime_p₁ : p₁.Prime
  /-- The level prime is prime. -/
  prime_N : N.Prime
  /-- The progression of the first auxiliary prime. -/
  p₀_modEq : p₀ ≡ 1 [MOD P.q₂ (22 * e) ^ 2]
  /-- The progression of the second auxiliary prime. -/
  p₁_modEq : p₁ ≡ 1 [MOD P.q₂ (22 * e) ^ 2]
  /-- The progression of the level prime. -/
  N_modEq : N ≡ 1 [MOD P.q₂ (22 * e) ^ 2]
  /-- The size interval of the first auxiliary prime. -/
  p₀_mem : p₀ ∈ Icc (b ^ 10) (b ^ 11)
  /-- The size interval of the second auxiliary prime. -/
  p₁_mem : p₁ ∈ Icc (b ^ 10) (b ^ 11)
  /-- The norm witness for the product of auxiliary primes. -/
  πM_mul_conj : πM * ringOfIntegersComplexConj P.baseField πM = (p₀ : 𝓞 P.baseField) * p₁
  /-- The norm witness for the level prime. -/
  πN_mul_conj : πN * ringOfIntegersComplexConj (P.hostField (22 * e)) πN = N
  /-- The level window uses the mean logarithm of the two-cutoff weights. -/
  log_N_mem :
    let U := ThetaLift.logLevelMin (2 ^ e)
      (𝔼 v : (ZMod (P.q₁ (22 * e)))ˣ, log (if v ∈ bPlaces then b else x * b / x₁ : ℕ))
      ((p₀ : ℝ) * p₁) (rootDiscr (P.hostField (22 * e))) (log b)
    log (N : ℝ) ∈ Icc U (U + √(log b))

namespace Parameters

/-- At every sufficiently large cutoff, admissible data exist with the prescribed rounded
scales and the least dyadic and ternary ranks. The choices give the logarithmic control at
both cutoffs needed to turn the main inequality into a one-sided prime-sum bound. -/
theorem eventually_exists_admissible_data (P : Parameters) (vacuumBound : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : AdmissibleData P vacuumBound x,
      D.x₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {n : ℕ | P.q₁ (22 * D.e) * D.x₁ ∣ n ∧ exp ((x : ℝ) ^ ε) < (n : ℝ)} D.b ∧
      IsLeast {m : ℕ | (∃ i : ℕ, m = 2 ^ i) ∧ √(x : ℝ) ≤ m} (2 ^ D.e) ∧
      IsLeast {r : ℕ | (∃ i : ℕ, r = 3 ^ i) ∧ x ^ 5 ≤ r} (3 ^ D.e') ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧
      (x : ℝ) ^ ε ≤ log D.b ∧ log D.b ≤ (x : ℝ) ^ ε + 1 := by
  have hscales := P.eventually_exists_admissible_sparse_labels
    (10 ^ 12 * P.constantBound vacuumBound) hε hε'
  have hlevels := P.eventually_exists_auxiliary_prime_pair_and_host_level_prime_with_norms hε
  filter_upwards [hscales, hlevels, eventually_gt_atTop (0 : ℕ)] with x h hx hxpos
  obtain ⟨e, e', x₁, b, B, he, he', hm, hr, hm', hr', hs, _, hq₂, hx₁, hx₁pos, hbpos,
    hb, hlogx₁, hlogb, hlogb', hC, hlogbpow, hxx₁, hx₁b, hlogs, hSparse, hclass, hcard⟩ := h
  have hm₂ : 2 ≤ (2 : ℕ) ^ e := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) he
  have hm'' : ((2 ^ e : ℕ) : ℝ) ≤ 2 * √(x : ℝ) := by simpa using hm'.le
  have hxx₁' := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans hxx₁
  let W := (x : ℝ) ^ (ε / 6)
  have hW₆ : W ^ 6 = (x : ℝ) ^ ε := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg x)]
    congr 1
    norm_num
  have hlo : W ^ 6 ≤ log b := hW₆.trans_le hlogb
  have hW : 1 ≤ W := one_le_rpow (by exact_mod_cast hxpos) (by positivity)
  have hwiden : W ≤ √(log b) :=
    (le_sqrt (zero_le_one.trans hW) ((by positivity : 0 ≤ W ^ 6).trans hlo)).2
      ((pow_le_pow_right₀ hW (by decide : 2 ≤ 6)).trans hlo)
  obtain ⟨p₀, p₁, hpq, hp, hq, hpQ, hqQ, hpI, hqI, ⟨z, hz⟩, N, hN, hNQ, hNI, w, hw⟩ :=
    hx (22 * e) (2 ^ e) b x₁ B hq₂ hm₂ hm'' hxx₁' hlo (hW₆ ▸ hlogb')
  have hz' : z * ringOfIntegersComplexConj P.baseField z = (p₀ : 𝓞 P.baseField) * p₁ := by
    rw [← z.intCast_norm_eq_mul_complexConj, hz, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  exact ⟨{
    x₁ := x₁, b := b, e := e, e' := e', bPlaces := B, p₀ := p₀, p₁ := p₁, N := N,
    πM := z, πN := w, x_pos := hxpos, x₁_pos := hx₁pos, b_pos := hbpos, constant_le := hC,
    log_b_pow_le := hlogbpow, pow_x_le_x₁ := hxx₁, pow_x₁_le_b := hx₁b, log_x₁_pow_le := hlogs,
    e_pos := he, e'_pos := he', length_mem := ⟨by simpa using hm.1.2, hm'.le⟩,
    rank_mem := ⟨hr.1.2, hr'.le⟩, exponent_le := hs, order_mul_dvd_b := hb.1.1, isSparse := hSparse,
    bPlaces_class := hclass, towerDeg_le := hcard, p₀_ne_p₁ := hpq, prime_p₀ := hp, prime_p₁ := hq,
    prime_N := hN, p₀_modEq := hpQ, p₁_modEq := hqQ, N_modEq := hNQ, p₀_mem := hpI, p₁_mem := hqI,
    πM_mul_conj := hz', πN_mul_conj := hw,
    log_N_mem := ⟨hNI.1, hNI.2.trans (add_le_add_right hwiden _)⟩ },
    hx₁, hb, hm, hr, hlogx₁, hlogb, hlogb'⟩

end Parameters
end TauCeti.OneSidedBound
