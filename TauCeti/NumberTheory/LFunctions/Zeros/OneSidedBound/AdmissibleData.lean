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
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.NumberField.CMField.QuadraticNorm

/-!
# Admissible data for the signed prime sum

At a large integer cutoff, choose the tower and sparse place labels along with the two
auxiliary primes and the level prime. The level window uses the weights of the very same
sparse set and the product of the chosen auxiliary primes. Its integral norm witness lives
in that tower's CM field, while the auxiliary norm witness lives in the quadratic base.

`AdmissibleData.four_mul_log_x₁_le_log_b` compares the logarithmic cutoff scales.

The data and the choice by logarithmic prime windows follow `New.Data` and
`New.eventually_exists_data` in `grh/src/New/Reduction/Data/{AdmissibleData,Existence}.lean`
of [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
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

namespace AdmissibleData

variable {P : Parameters} {v : ℝ≥0} {x : ℕ}

/-- The long-row places, indexed by cyclotomic unit labels reducing to the identity. -/
def aPlaces (D : AdmissibleData P v x) : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1

/-- The long-row places form the identity fiber of reduction to the base modulus. -/
theorem aPlaces_def (D : AdmissibleData P v x) :
    D.aPlaces = Finset.univ.filter (fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1) := (rfl)

/-- A place carries a long row precisely when its base residue class is the identity. -/
@[simp] theorem mem_aPlaces (D : AdmissibleData P v x) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    τ ∈ D.aPlaces ↔ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 := by
  simp [aPlaces_def]

/-- The number of long-row places equals the degree of the tower. -/
theorem card_aPlaces (D : AdmissibleData P v x) : D.aPlaces.card = towerDeg (22 * D.e) := by
  rw [D.aPlaces_def, ← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]

/-- The second cutoff divides the full order of the long rows. -/
theorem x₁_dvd_mul_b (D : AdmissibleData P v x) : D.x₁ ∣ x * D.b :=
  ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x

/-- On admissible data, the integral weights agree with the two-cutoff analytic caps. -/
theorem cast_weight_eq (D : AdmissibleData P v x) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ) =
      if τ ∈ D.bPlaces then (x * D.b : ℕ) / (x : ℝ) else (x * D.b : ℕ) / (D.x₁ : ℝ) :=
  cast_twoCutoffWeight (τ ∈ D.bPlaces) D.x_pos D.x₁_dvd_mul_b

/-- Every cap is at least the full order divided by the second cutoff, and at most the full
order. -/
theorem cast_weight_mem_Icc (D : AdmissibleData P v x) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ) ∈
      Icc ((x * D.b : ℕ) / (D.x₁ : ℝ)) (x * D.b : ℕ) := by
  have hx : x ≤ D.x₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁
  have h := (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) hx D.order_mul_dvd_b).2
  refine ⟨?_, Nat.cast_le.mpr (h.2.trans (Nat.le_mul_of_pos_left _ D.x_pos))⟩
  rw [← Nat.cast_div_charZero D.x₁_dvd_mul_b]
  exact Nat.cast_le.mpr h.1

end AdmissibleData

/-- The integral norm of the auxiliary generator is the product of the two auxiliary primes. -/
theorem AdmissibleData.norm_πM {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : Algebra.norm ℤ D.πM = (D.p₀ : ℤ) * D.p₁ := by
  apply Int.cast_injective (α := 𝓞 P.baseField)
  simpa only [Int.cast_mul, Int.cast_natCast] using
    D.πM.intCast_norm_eq_mul_complexConj.trans D.πM_mul_conj

namespace AdmissibleData

/-- The separation of the two larger cutoffs gives `4 * Real.log x₁ ≤ Real.log b`. -/
theorem four_mul_log_x₁_le_log_b {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : 4 * Real.log D.x₁ ≤ Real.log D.b := by
  have hx₁ : (0 : ℝ) < D.x₁ := Nat.cast_pos.mpr D.x₁_pos
  have hpow : (D.x₁ : ℝ) ^ 4 ≤ D.b := by
    exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 4 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
  exact Real.le_log_of_pow_le hx₁ hpow

end AdmissibleData

/-- Powers of the initial cutoff up to the separation exponent are bounded by the large cutoff. -/
theorem AdmissibleData.pow_x_le_b {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {n : ℕ} (hn : n ≤ 10 ^ 6) : x ^ n ≤ D.b := calc
  _ ≤ D.x₁ := (pow_le_pow_right₀ D.x_pos hn).trans D.pow_x_le_x₁
  _ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The large cutoff of admissible data has logarithm at least `64`. -/
theorem sixty_four_le_log_b (D : AdmissibleData P vacuumBound x) : 64 ≤ log (D.b : ℝ) :=
  ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans
    (P.constantBound_le_log vacuumBound D.constant_le)

/-- At admissible scales the short cutoff is at least `3 ^ 8`. -/
theorem three_pow_eight_le_cutoff (D : AdmissibleData P vacuumBound x) : 3 ^ 8 ≤ x := by
  have hL := D.sixty_four_le_log_b
  have h : (3 : ℝ) ^ 8 ≤ x := calc
    _ ≤ (64 : ℝ) ^ 3 := by norm_num
    _ ≤ log (D.b : ℝ) ^ 3 := by gcongr
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ x := D.log_b_pow_le
  exact_mod_cast h

/-- The square of the dyadic chain length lies between the short cutoff and four times it. -/
theorem chainLength_sq_mem (D : AdmissibleData P vacuumBound x) :
    ((2 : ℕ) ^ D.e) ^ 2 ∈ Icc x (4 * x) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast (sqrt_le_iff.mp D.length_mem.1).2
  · have h := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h

/-- The order `d * q₁` of the containing rational cyclotomic field is at most `x ^ 12`. -/
theorem d_mul_q₁_le_pow_twelve (D : AdmissibleData P vacuumBound x) :
    (P.d : ℝ) * P.q₁ (22 * D.e) ≤ (x : ℝ) ^ 12 := by
  apply P.d_mul_q₁_le_pow_twelve (P.max_pow_four_le_of_cutoffs D.constant_le D.log_b_pow_le)
  exact_mod_cast (dyadicTower_bounds D.length_mem.1 D.length_mem.2).2

/-- The cyclotomic host has at most `x ^ 12` infinite places. -/
theorem host_place_count_le (D : AdmissibleData P vacuumBound x) :
    (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) ≤ (x : ℝ) ^ 12 := by
  rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
  calc
    _ ≤ (P.q₁ (22 * D.e) : ℝ) := by exact_mod_cast Nat.totient_le _
    _ ≤ (P.d : ℝ) * P.q₁ (22 * D.e) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast P.prime_d.one_lt.le)
    _ ≤ _ := D.d_mul_q₁_le_pow_twelve

end AdmissibleData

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
  have hL : 1 ≤ log (b : ℝ) := (one_le_rpow (by exact_mod_cast hxpos) hε.le).trans hlogb
  have hL₂ : log (b : ℝ) ^ 2 ≤ x := (pow_le_pow_right₀ hL (by decide : 2 ≤ 100)).trans hlogbpow
  obtain ⟨p₀, p₁, hpq, hp, hq, hpQ, hqQ, hpI, hqI, ⟨z, hz⟩, N, hN, hNQ, hNI, hwidth, w, hw⟩ :=
    hx (22 * e) (2 ^ e) b x₁ B hq₂ hm₂ hm'' hxx₁' hlogb hlogb' hL₂
  exact ⟨{
    x₁ := x₁, b := b, e := e, e' := e', bPlaces := B, p₀ := p₀, p₁ := p₁, N := N,
    πM := z, πN := w, x_pos := hxpos, x₁_pos := hx₁pos, b_pos := hbpos, constant_le := hC,
    log_b_pow_le := hlogbpow, pow_x_le_x₁ := hxx₁, pow_x₁_le_b := hx₁b, log_x₁_pow_le := hlogs,
    e_pos := he, e'_pos := he', length_mem := ⟨by simpa using hm.1.2, hm'.le⟩,
    rank_mem := ⟨hr.1.2, hr'.le⟩, exponent_le := hs, order_mul_dvd_b := hb.1.1, isSparse := hSparse,
    bPlaces_class := hclass, towerDeg_le := hcard, p₀_ne_p₁ := hpq, prime_p₀ := hp, prime_p₁ := hq,
    prime_N := hN, p₀_modEq := hpQ, p₁_modEq := hqQ, N_modEq := hNQ, p₀_mem := hpI, p₁_mem := hqI,
    πM_mul_conj := hz, πN_mul_conj := hw,
    log_N_mem := ⟨hNI.1, hNI.2.trans (add_le_add_right hwidth _)⟩ },
    hx₁, hb, hm, hr, hlogx₁, hlogb, hlogb'⟩

end Parameters
end TauCeti.OneSidedBound
