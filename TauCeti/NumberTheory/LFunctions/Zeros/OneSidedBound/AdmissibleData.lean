/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AuxiliaryPrimes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LogarithmicWindow
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrincipalLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WindowSupply

/-!
# Admissible data for the signed prime sum

At a large integer cutoff, choose the tower and sparse place labels along with the two
auxiliary primes and the level prime. The level window uses the weights of the very same
sparse set (named by `AdmissibleData.placeWeight`) and the product of the chosen auxiliary
primes. The bounds `AdmissibleData.placeWeight_mem_Icc` and
`AdmissibleData.mul_b_le_x₁_mul_placeWeight` specialize the two-valued estimates in
`WeightBounds`. The cutoff separation gives `AdmissibleData.four_mul_log_x₁_le_log_b`.
The integral norm witness lives in that tower's CM field, while the auxiliary norm witness
lives in the quadratic base.

The data and the choice by logarithmic prime windows follow `New.Data` and
`New.eventually_exists_data` in `grh/src/New/Reduction/Data/{AdmissibleData,Existence}.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1)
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

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The cap weight at `σ` is `b` on the sparse places of `D` and `x * b / x₁` elsewhere. -/
def placeWeight (D : AdmissibleData P vacuumBound x) (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The cap weight is `D.b` on the sparse set and `x * D.b / D.x₁` elsewhere.
Use this equation to apply bounds stated for the explicit conditional. -/
theorem placeWeight_eq_ite (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.placeWeight σ = if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ := by
  rw [placeWeight]

/-- At a sparse place, the cap weight is `D.b`. -/
@[simp] theorem placeWeight_of_mem (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (h : σ ∈ D.bPlaces) :
    D.placeWeight σ = D.b := by
  rw [placeWeight, ite_eq_left h]

/-- At a place outside the sparse set, the cap weight is `x * D.b / D.x₁`. -/
@[simp] theorem placeWeight_of_notMem (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (h : σ ∉ D.bPlaces) :
    D.placeWeight σ = x * D.b / D.x₁ := by
  rw [placeWeight, ite_eq_right h]

/-- The initial cutoff is at most the second cutoff by the power separation in `D`. -/
theorem x_le_x₁ (D : AdmissibleData P vacuumBound x) : x ≤ D.x₁ :=
  (Nat.le_self_pow (by norm_num : (10 : ℕ) ^ 6 ≠ 0) x).trans D.pow_x_le_x₁

/-- The second cutoff divides `x * b` by the divisibility condition on `b` in `D`. -/
theorem x₁_dvd_mul_b (D : AdmissibleData P vacuumBound x) : D.x₁ ∣ x * D.b :=
  ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).trans (dvd_mul_left D.b x)

/-- Every place weight lies between `x * b / x₁` and `b`. -/
theorem placeWeight_mem_Icc (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.placeWeight σ ∈ Icc (x * D.b / D.x₁) D.b := by
  rw [D.placeWeight_eq_ite]
  exact (dvd_and_cutoffWeight_mem_Icc (σ ∈ D.bPlaces) D.x_le_x₁ D.order_mul_dvd_b).2

/-- Scaling any place weight by `x₁` gives at least `x * b`. -/
theorem mul_b_le_x₁_mul_placeWeight (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : x * D.b ≤ D.x₁ * D.placeWeight σ := by
  rw [D.placeWeight_eq_ite]
  exact mul_le_mul_cutoffWeight (σ ∈ D.bPlaces) D.x_le_x₁ D.x₁_dvd_mul_b

/-- The cutoff separation in `D` gives `4 * log x₁ ≤ log b`, independently of the place. -/
theorem four_mul_log_x₁_le_log_b (D : AdmissibleData P vacuumBound x) :
    4 * Real.log D.x₁ ≤ Real.log D.b := by
  have hx₁ : (1 : ℝ) ≤ D.x₁ := by exact_mod_cast D.x₁_pos
  have hpow : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ D.b := by exact_mod_cast D.pow_x₁_le_b
  have hlog : (↑(10 ^ 6 : ℕ) : ℝ) * Real.log D.x₁ ≤ Real.log D.b := by
    simpa only [Real.log_pow] using
      Real.log_le_log (by positivity : 0 < (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ)) hpow
  exact (mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg hx₁)).trans hlog

end AdmissibleData

namespace Parameters

/-- At the rounded cutoffs, the root discriminant of this host fits in the scale `b`.
The exponential lower bound for `b` dominates the polynomial bound for the cyclotomic order. -/
private theorem eventually_rootDiscr_mem_Icc_cutoff (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s b : ℕ, P.q₁ s ≤ x ^ 12 → exp ((x : ℝ) ^ ε) ≤ b →
      rootDiscr (P.hostField s) ∈ Icc 1 (b : ℝ) := by
  have htop := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdecay := ((isLittleO_rpow_exp_atTop (12 / ε)).const_mul_left (P.d : ℝ)).eventuallyLE
  filter_upwards [htop.eventually hdecay] with x hx s b hs hb
  have hxn : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  have hexponent : ε * (12 / ε) = 12 := by field_simp
  have hle : (P.d : ℝ) * (x : ℝ) ^ (12 : ℕ) ≤ exp ((x : ℝ) ^ ε) := by
    simpa only [Function.comp_apply, ← rpow_mul hxn, hexponent, rpow_ofNat,
      Real.norm_of_nonneg (by positivity : 0 ≤ (P.d : ℝ) * (x : ℝ) ^ (12 : ℕ)),
      Real.norm_of_nonneg (exp_pos _).le] using hx
  have hs' : (P.q₁ s : ℝ) ≤ (x : ℝ) ^ (12 : ℕ) := by exact_mod_cast hs
  have hd := P.rootDiscr_mem_Icc s (P.hostField s) P.discr_baseField
  refine ⟨hd.1, hd.2.trans ((mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg P.d)).trans ?_)⟩
  simpa only [mul_comm] using hle.trans hb

/-- Construct both auxiliary primes and the level prime on the same tower, for the sparse
labels and cutoffs already chosen. -/
private theorem eventually_exists_admissible_levels (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ (s m x₁ b : ℕ) (B : Finset (ZMod (P.q₁ s))ˣ),
      P.q₁ s ≤ x ^ 12 → P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) → x ≤ x₁ →
      2 ≤ m → (m : ℝ) ≤ 2 * √(x : ℝ) → exp ((x : ℝ) ^ ε) ≤ b →
      log (b : ℝ) ≤ (x : ℝ) ^ ε + 1 →
      ∃ p₀ p₁ N : ℕ, ∃ πM : 𝓞 P.baseField, ∃ πN : 𝓞 (P.hostField s),
        p₀ ≠ p₁ ∧ p₀.Prime ∧ p₁.Prime ∧ N.Prime ∧
        p₀ ≡ 1 [MOD P.q₂ s ^ 2] ∧ p₁ ≡ 1 [MOD P.q₂ s ^ 2] ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
        p₀ ∈ Icc (b ^ 10) (b ^ 11) ∧ p₁ ∈ Icc (b ^ 10) (b ^ 11) ∧
        πM * ringOfIntegersComplexConj P.baseField πM = (p₀ : 𝓞 P.baseField) * p₁ ∧
        πN * ringOfIntegersComplexConj (P.hostField s) πN = N ∧
        let U := ThetaLift.logLevelMin m
          (𝔼 v : (ZMod (P.q₁ s))ˣ, log (if v ∈ B then b else x * b / x₁ : ℕ))
          ((p₀ : ℝ) * p₁) (rootDiscr (P.hostField s)) (log b)
        log (N : ℝ) ∈ Icc U (U + √(log b)) := by
  obtain ⟨A, hA⟩ := exists_nat_ge ((66 : ℝ) * P.q₀ * P.d / (ε / 6))
  have hA' : (66 : ℝ) * P.q₀ * P.d ≤ (ε / 6) * A := by
    simpa only [mul_comm (ε / 6)] using (div_le_iff₀ (by positivity : 0 < ε / 6)).mp hA
  have hWtop := (tendsto_rpow_atTop (by positivity : 0 < ε / 6)).comp tendsto_natCast_atTop_atTop
  have hEtop := (tendsto_exp_atTop.comp (tendsto_rpow_atTop hε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [P.eventually_rootDiscr_mem_Icc_cutoff hε,
    P.eventually_exists_prime_log_mem_Icc_modEq_one hε 7,
    P.eventually_exists_prime_log_mem_Icc_modEq_one hε (A + 7),
    P.eventually_level_prime_window_bounds hA', hEtop.eventually_ge_atTop (2 * π),
    hWtop.eventually (eventually_log_window_bounds 0),
    hWtop.eventually (eventually_exists_auxiliary_prime_pair_norm P.baseField)] with
    x hdisc hwin₀ hwin₁ hwidth hbπ hroom hpair s m x₁ b B hq₁ hq₂ hxx₁ hm hm' hb hb'
  let W := (x : ℝ) ^ (ε / 6)
  have hW₆ : W ^ 6 = (x : ℝ) ^ ε := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg x)]
    congr 1
    norm_num
  have hlo : W ^ 6 ≤ log b := hW₆.trans_le ((le_log_iff_exp_le ((exp_pos _).trans_le hb)).2 hb)
  have hhi : log b ≤ W ^ 6 + 1 := hW₆ ▸ hb'
  have ⟨hW, _, _, hend⟩ := hroom _ hlo hhi
  have hQ := (P.q₁_mul_d_dvd_q₂ s).trans (dvd_pow_self _ two_ne_zero)
  have hdQ := (dvd_mul_left P.d (P.q₁ s)).trans hQ
  have h₄ := (by decide : 4 ∣ 18480).trans (P.dvd_q₀.trans (P.q₀_dvd_q₁ s))
  obtain ⟨p, q, hpq, hp, hq, hpQ, hqQ, hpI, hqI, z, hz⟩ := hpair b _ hlo hend
    (by simpa using hdQ) fun U hU ↦ hwin₀ s hq₂ U ⟨(zero_le_one.trans hW).trans hU.1, hU.2⟩
  have hcast {p : ℕ} (hp : p ∈ Icc (b ^ 10) (b ^ 11)) :
      (p : ℝ) ∈ Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hU := logLevelMin_twoCutoff_weights_mem_Icc Finset.univ B hm hxx₁
    (hbπ.trans hb) (hdisc s b hq₁ hb) (hcast hpI) (hcast hqI)
  obtain ⟨hU', hw, _⟩ := hwidth s m (log b) _ hq₂ (by omega) hm' hlo hhi hU.1 hU.2
  have h₄Q := h₄.trans ((dvd_mul_right (P.q₁ s) P.d).trans hQ)
  obtain ⟨N, hN, hNQ, hNI, w, hwN⟩ := ThetaLift.exists_prime_log_mem_Icc_mul_complexConj_eq
    (P.isPrimitiveRoot_hostRoot s) (P.q₁_pos s) h₄ h₄Q hU' hw fun U hU ↦
      hwin₁ s hq₂ U ⟨(zero_le_one.trans hW).trans hU.1, hU.2⟩
  exact ⟨p, q, N, z, w, hpq, hp, hq, hN, hpQ, hqQ, hNQ, hpI, hqI, hz, hwN, hNI⟩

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
  filter_upwards [hscales, P.eventually_exists_admissible_levels hε,
    eventually_gt_atTop (0 : ℕ)] with x h hx hxpos
  obtain ⟨e, e', x₁, b, B, he, he', hm, hr, hm', hr', hs, hq₁, hq₂, hx₁, hx₁pos, hbpos,
    hb, hlogx₁, hlogb, hlogb', hC, hlogbpow, hxx₁, hx₁b, hlogs, hSparse, hclass, hcard⟩ := h
  have hm₂ : 2 ≤ (2 : ℕ) ^ e := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) he
  have hm'' : ((2 ^ e : ℕ) : ℝ) ≤ 2 * √(x : ℝ) := by simpa using hm'.le
  have hxx₁' := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans hxx₁
  obtain ⟨p₀, p₁, N, z, w, hpq, hp, hq, hN, hpQ, hqQ, hNQ, hpI, hqI, hz, hw, hNI⟩ :=
    hx (22 * e) (2 ^ e) x₁ b B hq₁ hq₂ hxx₁' hm₂ hm'' hb.1.2.le hlogb'
  exact ⟨{
    x₁ := x₁, b := b, e := e, e' := e', bPlaces := B, p₀ := p₀, p₁ := p₁, N := N,
    πM := z, πN := w, x_pos := hxpos, x₁_pos := hx₁pos, b_pos := hbpos, constant_le := hC,
    log_b_pow_le := hlogbpow, pow_x_le_x₁ := hxx₁, pow_x₁_le_b := hx₁b, log_x₁_pow_le := hlogs,
    e_pos := he, e'_pos := he', length_mem := ⟨by simpa using hm.1.2, hm'.le⟩,
    rank_mem := ⟨hr.1.2, hr'.le⟩, exponent_le := hs, order_mul_dvd_b := hb.1.1, isSparse := hSparse,
    bPlaces_class := hclass, towerDeg_le := hcard, p₀_ne_p₁ := hpq, prime_p₀ := hp, prime_p₁ := hq,
    prime_N := hN, p₀_modEq := hpQ, p₁_modEq := hqQ, N_modEq := hNQ, p₀_mem := hpI, p₁_mem := hqI,
    πM_mul_conj := hz, πN_mul_conj := hw, log_N_mem := hNI },
    hx₁, hb, hm, hr, hlogx₁, hlogb, hlogb'⟩

end Parameters
end TauCeti.OneSidedBound
