/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Level
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.PrimeBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SearchModulus
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TowerDegreeBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.NumberField.CMField.QuadraticNorm
import TauCeti.NumberTheory.NumberField.Cyclotomic.DifferentSize

/-!
# Admissible data for the signed prime sum

At a large integer cutoff, choose the tower and sparse place labels along with the two
auxiliary primes and the level prime. The level window uses the weights of the very same
sparse set and the product of the chosen auxiliary primes. Its integral norm witness lives
in that tower's CM field, while the auxiliary norm witness lives in the quadratic base.

`AdmissibleData.four_mul_log_x₁_le_log_b` compares the logarithmic cutoff scales, and
`AdmissibleData.constantBound_le_log_b` bounds the parameter constant by `log b`.
`AdmissibleData.cast_sourceRank_mem` places the source rank `3 ^ e' + 1 - 2 ^ e` between
`x ^ 5 / 2` and `3 x ^ 5`.
`AdmissibleData.pow_eleven_le_towerDeg` and `AdmissibleData.q₁_le_pow_twelve` bound the tower
degree below by `x ^ 11` and the cyclotomic level above by `x ^ 12`, and
`AdmissibleData.q₂_le` bounds the progression modulus by `x ^ (33 q₀ d)`.
`AdmissibleData.errorScale` is `f * a`, with `f` the number of cyclotomic place labels and
`a = x * b`, and `AdmissibleData.errorUnit = errorScale * (log b) ^ 3` is the unit of loss.

The data and the choice by logarithmic prime windows follow `New.Data` and
`New.eventually_exists_data` in `grh/src/New/Reduction/Data/{AdmissibleData,Existence}.lean`
of [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1)
(Apache 2.0, Copyright 2026 Anthropic, PBC). The placewise size of the different,
`AdmissibleData.apply_different_generator_mem_Icc`, follows `New.Data.hasLogBound_deltaE` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of the same formalization, as in work of
sqrt-of-2; it feeds the root-discriminant bound `x^10 ≤ rd_E ≤ x^12`.
`AdmissibleData.q₁_le_pow_twelve` and `AdmissibleData.q₂_le` follow `New.Data.q₁_le` and
`New.Data.q₂_le` in [`grh/src/New/Reduction/Data/Sizes.lean`][sizes] of the same formalization.
`AdmissibleData.errorUnit` is `New.Data.errorUnit` in
`grh/src/New/Reduction/Data/AdmissibleData.lean` of the same formalization.

[sizes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean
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

/-- The separation of the admissible cutoffs implies their weak ordering. -/
theorem AdmissibleData.x_le_x₁_and_x₁_le_b {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : x ≤ D.x₁ ∧ D.x₁ ≤ D.b :=
  ⟨(Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁,
    (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b⟩

/-- The second cutoff divides the full order of the long rows. -/
theorem AdmissibleData.x₁_dvd_mul_b {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : D.x₁ ∣ x * D.b :=
  ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x

/-- The integral norm of the auxiliary generator is the product of the two auxiliary primes. -/
theorem AdmissibleData.norm_πM {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : Algebra.norm ℤ D.πM = (D.p₀ : ℤ) * D.p₁ := by
  apply Int.cast_injective (α := 𝓞 P.baseField)
  simpa only [Int.cast_mul, Int.cast_natCast] using
    D.πM.intCast_norm_eq_mul_complexConj.trans D.πM_mul_conj

/-- At every complex embedding, the squared absolute value of the auxiliary norm witness
is the product of the two auxiliary primes. -/
theorem AdmissibleData.norm_embedding_πM_sq {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) (σ : P.baseField →+* ℂ) :
    ‖σ (D.πM : P.baseField)‖ ^ 2 = (D.p₀ : ℝ) * D.p₁ := by
  have h := congrArg (fun z ↦ ‖(σ.comp (algebraMap (𝓞 P.baseField) P.baseField)) z‖)
    D.πM_mul_conj
  simpa only [map_mul, map_natCast, RingHom.comp_apply,
    coe_ringOfIntegersComplexConj, complexEmbedding_complexConj,
    Complex.norm_conj, norm_mul, Complex.norm_natCast, pow_two] using h

/-- The conjugate of the stored quadratic norm witness, viewed in the cyclotomic host. -/
def AdmissibleData.auxiliaryLevelFactor {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : 𝓞 (P.hostField (22 * D.e)) :=
  algebraMap (𝓞 P.baseField) (𝓞 (P.hostField (22 * D.e)))
    (ringOfIntegersComplexConj P.baseField D.πM)

/-- The image of the conjugate norm witness in the host. -/
theorem AdmissibleData.auxiliaryLevelFactor_def {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : D.auxiliaryLevelFactor =
    algebraMap (𝓞 P.baseField) (𝓞 (P.hostField (22 * D.e)))
      (ringOfIntegersComplexConj P.baseField D.πM) := (rfl)

/-- The selected integral level factor is nonzero. -/
theorem AdmissibleData.πN_ne_zero {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : D.πN ≠ 0 := by
  apply left_ne_zero_of_mul (b := ringOfIntegersComplexConj _ D.πN)
  rw [D.πN_mul_conj]
  exact Nat.cast_ne_zero.mpr D.prime_N.ne_zero

namespace AdmissibleData

/-- Powers of the initial cutoff up to the separation exponent are bounded by the second cutoff. -/
theorem pow_x_le_x₁_of_le {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {n : ℕ} (hn : n ≤ 10 ^ 6) : x ^ n ≤ D.x₁ :=
  (pow_le_pow_right₀ D.x_pos hn).trans D.pow_x_le_x₁

/-- Powers of the second cutoff up to the separation exponent are bounded by the large cutoff. -/
theorem pow_x₁_le_b_of_le {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {n : ℕ} (hn : n ≤ 10 ^ 6) : D.x₁ ^ n ≤ D.b :=
  (pow_le_pow_right₀ D.x₁_pos hn).trans D.pow_x₁_le_b

/-- The separation of the two larger cutoffs gives `4 * Real.log x₁ ≤ Real.log b`. -/
theorem four_mul_log_x₁_le_log_b {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : 4 * Real.log D.x₁ ≤ Real.log D.b := by
  have hx₁ : (0 : ℝ) < D.x₁ := Nat.cast_pos.mpr D.x₁_pos
  have hpow : (D.x₁ : ℝ) ^ 4 ≤ D.b := by
    exact_mod_cast D.pow_x₁_le_b_of_le (by decide : 4 ≤ 10 ^ 6)
  exact Real.le_log_of_pow_le hx₁ hpow

end AdmissibleData

/-- Powers of the initial cutoff up to the separation exponent are bounded by the large cutoff. -/
theorem AdmissibleData.pow_x_le_b {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {n : ℕ} (hn : n ≤ 10 ^ 6) : x ^ n ≤ D.b := calc
  _ ≤ D.x₁ := D.pow_x_le_x₁_of_le hn
  _ ≤ D.b := by simpa using D.pow_x₁_le_b_of_le (by decide : 1 ≤ 10 ^ 6)

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The parameter constant is at most the logarithm of the large cutoff. -/
theorem constantBound_le_log_b (D : AdmissibleData P vacuumBound x) :
    P.constantBound vacuumBound ≤ log (D.b : ℝ) :=
  P.constantBound_le_log vacuumBound D.constant_le

/-- The logarithm of the large cutoff dominates `64` and both arithmetic parameters. -/
theorem max_le_log_b (D : AdmissibleData P vacuumBound x) :
    max 64 (max (P.d : ℝ) (P.q₀ : ℝ)) ≤ log (D.b : ℝ) :=
  (P.max_le_constantBound vacuumBound).trans D.constantBound_le_log_b

/-- The large cutoff of admissible data has logarithm at least `64`. -/
theorem sixty_four_le_log_b (D : AdmissibleData P vacuumBound x) : 64 ≤ log (D.b : ℝ) :=
  (le_max_left _ _).trans D.max_le_log_b

/-- The double logarithm of the large cutoff is at least `64 * 10 ^ 12`. -/
theorem sixty_four_mul_ten_pow_twelve_le_log_log_b (D : AdmissibleData P vacuumBound x) :
    64 * (10 : ℝ) ^ 12 ≤ log (log (D.b : ℝ)) := by
  have h64 : (64 : ℝ) ≤ P.constantBound vacuumBound :=
    (le_max_left _ _).trans (P.max_le_constantBound vacuumBound)
  linarith [D.constant_le]

/-- The logarithm of the large cutoff is at least `exp 200`. -/
theorem exp_two_hundred_le_log_b (D : AdmissibleData P vacuumBound x) :
    exp 200 ≤ log (D.b : ℝ) := by
  have h200 : (200 : ℝ) ≤ log (log (D.b : ℝ)) := by
    linarith [D.sixty_four_mul_ten_pow_twelve_le_log_log_b]
  have hlog : (0 : ℝ) < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  exact (exp_le_exp.mpr h200).trans_eq (exp_log hlog)

/-- The error scale `f * a` of the data, where `f` is the number of cyclotomic place
labels and `a = x * b`. The unit of loss per dimension is `errorUnit = errorScale * (log b) ^ 3`. -/
def errorScale (D : AdmissibleData P vacuumBound x) : ℝ :=
  (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b)

/-- The definition of the error scale. -/
theorem errorScale_def (D : AdmissibleData P vacuumBound x) :
    D.errorScale = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) :=
  (rfl)

/-- The place count `f` of the error scale is the totient of the cyclotomic level:
`errorScale = φ(q₁ (22e)) * (x * b)`. -/
theorem errorScale_eq_totient_mul (D : AdmissibleData P vacuumBound x) :
    D.errorScale = ((P.q₁ (22 * D.e)).totient : ℝ) * ((x : ℝ) * D.b) := by
  rw [errorScale_def, ZMod.card_units_eq_totient]

/-- The error scale `f * a` is positive: the place count, the short cutoff `x` and the weight
`b` are all positive. -/
theorem errorScale_pos (D : AdmissibleData P vacuumBound x) : 0 < D.errorScale := by
  rw [errorScale_def]
  have hc : (0 : ℝ) < Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ := by exact_mod_cast Fintype.card_pos
  exact mul_pos hc (mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos))

/-- The unit of loss `u_E = f * a * (log b) ^ 3` of the data, with `f` the number of
cyclotomic place labels and `a = x * b`. It is the error scale times `(log b) ^ 3`, and
bounds the loss paid per source dimension in the covolume comparison. -/
def errorUnit (D : AdmissibleData P vacuumBound x) : ℝ :=
  D.errorScale * log D.b ^ 3

/-- The error unit is the error scale times `(log b) ^ 3`. -/
theorem errorUnit_def (D : AdmissibleData P vacuumBound x) :
    D.errorUnit = D.errorScale * log D.b ^ 3 :=
  (rfl)

/-- The error unit as `f * a * (log b) ^ 3`, with `f` the totient of the cyclotomic level
and `a = x * b`. -/
theorem errorUnit_eq_totient_mul (D : AdmissibleData P vacuumBound x) :
    D.errorUnit = ((P.q₁ (22 * D.e)).totient : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 3 := by
  rw [errorUnit_def, errorScale_eq_totient_mul]

/-- The error unit is positive: the error scale is positive and `log b ≥ 64 > 0`. -/
theorem errorUnit_pos (D : AdmissibleData P vacuumBound x) : 0 < D.errorUnit := by
  rw [errorUnit_def]
  have hlog : (0 : ℝ) < log D.b := lt_of_lt_of_le (by norm_num) D.sixty_four_le_log_b
  exact mul_pos D.errorScale_pos (pow_pos hlog 3)

/-- The error unit is nonnegative. -/
theorem errorUnit_nonneg (D : AdmissibleData P vacuumBound x) : 0 ≤ D.errorUnit :=
  D.errorUnit_pos.le

/-- The logarithm of the large scale is at most the short cutoff. -/
theorem log_b_le_cutoff (D : AdmissibleData P vacuumBound x) : log (D.b : ℝ) ≤ x :=
  (le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide : 100 ≠ 0)).trans D.log_b_pow_le

/-- The upper end of the level window gives `log N ≤ 30 * m * log b`, where `m` is the
length of the chain; see `New.Data.log_N_mem_Icc` in [grh-lean][level-window].

[level-window]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/LevelAndTwists.lean
-/
theorem log_N_le (D : AdmissibleData P vacuumBound x) :
    log (D.N : ℝ) ≤ 30 * (2 : ℝ) ^ D.e * log (D.b : ℝ) := by
  have hL := D.sixty_four_le_log_b
  have hxx₁ := D.x_le_x₁_and_x₁_le_b.1
  have hd : (P.d : ℝ) ≤ D.x₁ := calc
    _ ≤ log (D.b : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans D.max_le_log_b)
    _ ≤ D.x₁ := D.log_b_le_cutoff.trans (Nat.cast_le.mpr hxx₁)
  have hq : (P.q₁ (22 * D.e) : ℝ) * D.x₁ ≤ D.b := by
    exact_mod_cast Nat.le_of_dvd D.b_pos D.order_mul_dvd_b
  have hrd := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  have hrd' : rootDiscr (P.hostField (22 * D.e)) ∈ Icc 1 (D.b : ℝ) :=
    ⟨hrd.1, hrd.2.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans hq)⟩
  have hπ : 2 * π ≤ (D.b : ℝ) := by linarith [pi_lt_four, log_le_self (Nat.cast_nonneg D.b)]
  have hm : (2 : ℕ) ≤ 2 ^ D.e := le_self_pow₀ (by decide) D.e_pos.ne'
  have hmin := logLevelMin_twoCutoff_weights_mem_Icc Finset.univ D.bPlaces hm hxx₁ hπ hrd'
    (p₀ := (D.p₀ : ℝ)) (p₁ := (D.p₁ : ℝ))
    (by simpa only [mem_Icc, ← Nat.cast_pow, Nat.cast_le] using D.p₀_mem)
    (by simpa only [mem_Icc, ← Nat.cast_pow, Nat.cast_le] using D.p₁_mem)
  have h := (log_mem_Icc_mul_of_mem_Icc_add_sqrt (pow_pos (by decide) D.e)
    (by linarith only [hL]) hmin D.log_N_mem).2
  push_cast at h
  exact h.trans (by gcongr; norm_num)

/-- The two auxiliary primes together cost at most `22 * log b` on the logarithmic scale. -/
theorem log_auxiliaryModulus_le (D : AdmissibleData P vacuumBound x) :
    log ((D.p₀ * D.p₁ : ℕ) : ℝ) ≤ 22 * log (D.b : ℝ) := by
  rw [Nat.cast_mul]
  have h₀ : (D.p₀ : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast D.p₀_mem.2
  have h₁ : (D.p₁ : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast D.p₁_mem.2
  calc
    _ ≤ log ((D.b : ℝ) ^ 11 * (D.b : ℝ) ^ 11) :=
      log_le_log (by exact_mod_cast Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos)
        (mul_le_mul h₀ h₁ (by positivity) (by positivity))
    _ = 22 * log (D.b : ℝ) := by rw [← pow_add, log_pow]; norm_num

/-- The admissibility bounds make the initial cutoff at least `(10^12)^4`. -/
theorem ten_pow_twelve_pow_four_le_cutoff (D : AdmissibleData P vacuumBound x) :
    (10 ^ 12 : ℝ) ^ 4 ≤ x :=
  (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 4).trans
    (P.max_pow_four_le_of_cutoffs D.constant_le D.log_b_pow_le)

/-- At admissible scales the short cutoff is at least `3 ^ 8`. -/
theorem three_pow_eight_le_cutoff (D : AdmissibleData P vacuumBound x) : 3 ^ 8 ≤ x := by
  have hL := D.sixty_four_le_log_b
  have h : (3 : ℝ) ^ 8 ≤ x := calc
    _ ≤ (64 : ℝ) ^ 3 := by norm_num
    _ ≤ log (D.b : ℝ) ^ 3 := by gcongr
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ x := D.log_b_pow_le
  exact_mod_cast h

/-- At admissible scales the short cutoff is at least `2`. -/
theorem two_le_cutoff (D : AdmissibleData P vacuumBound x) : 2 ≤ x :=
  (by decide : 2 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff

/-- The ninth power of the large cutoff is at least two. -/
theorem two_le_b_pow_nine (D : AdmissibleData P vacuumBound x) : 2 ≤ D.b ^ 9 := by
  have hb : (2 : ℝ) ≤ D.b := by
    linarith [Real.log_le_self (Nat.cast_nonneg D.b), D.sixty_four_le_log_b]
  exact (Nat.cast_le.mp hb).trans (Nat.le_self_pow (by decide) D.b)

/-- The square of the dyadic chain length lies between the short cutoff and four times it. -/
theorem chainLength_sq_mem (D : AdmissibleData P vacuumBound x) :
    ((2 : ℕ) ^ D.e) ^ 2 ∈ Icc x (4 * x) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast (sqrt_le_iff.mp D.length_mem.1).2
  · have h := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h

/-- At admissible scales the dyadic chain length is bounded by the short cutoff. -/
theorem chainLength_le_cutoff (D : AdmissibleData P vacuumBound x) : (2 : ℕ) ^ D.e ≤ x := by
  have hx := D.three_pow_eight_le_cutoff
  have hx₄ : 4 ≤ x := by omega
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (Nat.zero_le x)
  exact D.chainLength_sq_mem.2.trans (by nlinarith only [Nat.mul_le_mul_right x hx₄])

/-- Twice the product of the quadratic discriminant prime and the dyadic chain length is at most
the short cutoff. -/
theorem two_mul_d_mul_chainLength_le_x (D : AdmissibleData P vacuumBound x) :
    2 * P.d * 2 ^ D.e ≤ x := by
  have hd4 : (P.d : ℝ) ^ 4 ≤ (x : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_max_right _ _).trans (le_max_right _ _)) 4).trans
      (P.max_pow_four_le_of_cutoffs D.constant_le D.log_b_pow_le)
  have hd4N : P.d ^ 4 ≤ x := by exact_mod_cast hd4
  have hx256 : 256 ≤ x := (by decide : 256 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.zero_le _)
  calc (2 * P.d * 2 ^ D.e) ^ 4 = 16 * P.d ^ 4 * ((2 ^ D.e) ^ 2) ^ 2 := by ring
    _ ≤ 16 * x * (4 * x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hd4N) (Nat.pow_le_pow_left D.chainLength_sq_mem.2 2)
    _ = 256 * x ^ 3 := by ring
    _ ≤ x * x ^ 3 := Nat.mul_le_mul_right _ hx256
    _ = x ^ 4 := by ring

/-- The dyadic chain length is at most the target rank. -/
theorem chainLength_le_rank (D : AdmissibleData P vacuumBound x) : (2 : ℕ) ^ D.e ≤ 3 ^ D.e' :=
  D.chainLength_le_cutoff.trans ((Nat.le_self_pow (by decide) x).trans D.rank_mem.1)

/-- The gap `3 ^ e' + 1 - 2 ^ e` between the target rank and the dyadic chain length is
positive. -/
theorem three_pow_add_one_sub_two_pow_pos (D : AdmissibleData P vacuumBound x) :
    0 < 3 ^ D.e' + 1 - 2 ^ D.e := by
  have := D.chainLength_le_rank
  omega

/-- The rank `n_j = k + j (t + 1)` of the `j`-th definite unitary space `X_j`, where
`k = 3 ^ D.e' + 1 - 2 ^ D.e` is the source rank and `t = 5 · 3 ^ D.e'`. Defined by cases so
that stage `0` is definitionally the source rank `3 ^ D.e' + 1 - 2 ^ D.e`. -/
abbrev upperChainRank (D : AdmissibleData P vacuumBound x) : ℕ → ℕ
  | 0 => 3 ^ D.e' + 1 - 2 ^ D.e
  | j + 1 => (3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1)

/-- Unfolding lemma for `upperChainRank`. -/
theorem upperChainRank_def (D : AdmissibleData P vacuumBound x) (j : ℕ) :
    D.upperChainRank j = (3 ^ D.e' + 1 - 2 ^ D.e) + j * (5 * 3 ^ D.e' + 1) := by
  cases j <;> simp [upperChainRank]

/-- At stage `0`, the upper chain rank is the source rank `k = 3 ^ D.e' + 1 - 2 ^ D.e`. -/
theorem upperChainRank_zero (D : AdmissibleData P vacuumBound x) :
    D.upperChainRank 0 = 3 ^ D.e' + 1 - 2 ^ D.e := (rfl)

/-- Advancing one stage adds `5 · 3 ^ D.e' + 1` to the rank. -/
theorem upperChainRank_succ (D : AdmissibleData P vacuumBound x) (j : ℕ) :
    D.upperChainRank (j + 1) = D.upperChainRank j + (5 * 3 ^ D.e' + 1) := by
  rw [upperChainRank_def, upperChainRank_def, Nat.add_mul, one_mul, add_assoc]

/-- Every upper chain rank is at least the source rank `k`. -/
theorem sourceRank_le_upperChainRank (D : AdmissibleData P vacuumBound x) (j : ℕ) :
    3 ^ D.e' + 1 - 2 ^ D.e ≤ D.upperChainRank j := by
  rw [upperChainRank_def]
  exact Nat.le_add_right _ _

/-- Every upper chain rank is positive. -/
theorem upperChainRank_pos (D : AdmissibleData P vacuumBound x) (j : ℕ) :
    0 < D.upperChainRank j :=
  D.three_pow_add_one_sub_two_pow_pos.trans_le (D.sourceRank_le_upperChainRank j)

/-- The upper chain ranks are strictly increasing. -/
theorem upperChainRank_strictMono (D : AdmissibleData P vacuumBound x) :
    StrictMono D.upperChainRank :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [upperChainRank_succ]
    omega

/-- Every upper chain rank `n_j` is even, as both `k` and `5 · 3 ^ D.e' + 1` are even. -/
theorem even_upperChainRank (D : AdmissibleData P vacuumBound x) (j : ℕ) :
    Even (D.upperChainRank j) := by
  have hstep : Even (5 * 3 ^ D.e' + 1) :=
    ((by decide : Odd 5).mul (by decide : Odd 3).pow).add_odd (by decide : Odd 1)
  rw [upperChainRank_def]
  exact (even_sourceRank_of_pow D.e_pos.ne').add (hstep.mul_left j)

/-- Twice the dyadic chain length is at most the target rank. -/
theorem two_mul_chainLength_le_rank (D : AdmissibleData P vacuumBound x) :
    2 * 2 ^ D.e ≤ 3 ^ D.e' := by
  have h1 := D.chainLength_le_cutoff
  have h2 := D.rank_mem.1
  have h3 := D.three_pow_eight_le_cutoff
  have h4 : 2 * x ≤ x ^ 5 :=
    calc 2 * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- The source rank `k = 3 ^ e' + 1 - 2 ^ e` lies between `x ^ 5 / 2` and `3 x ^ 5`. -/
theorem cast_sourceRank_mem (D : AdmissibleData P vacuumBound x) :
    ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ∈ Icc ((x : ℝ) ^ 5 / 2) (3 * (x : ℝ) ^ 5) := by
  have hle := D.chainLength_le_rank
  have hx : (3 : ℝ) ^ 8 ≤ x := by exact_mod_cast D.three_pow_eight_le_cutoff
  have hr := D.rank_mem
  have hr₁ : (x : ℝ) ^ 5 ≤ (3 : ℝ) ^ D.e' := by exact_mod_cast hr.1
  have hr₂ : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast hr.2
  have hm : (2 : ℝ) ^ D.e ≤ x := by exact_mod_cast D.chainLength_le_cutoff
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D.e := one_le_pow₀ (by norm_num)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_ofNat]
  have hx5 : 4 * (x : ℝ) ≤ (x : ℝ) ^ 5 := by
    have : (4 : ℝ) ≤ (x : ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hx 4]
    nlinarith
  constructor <;> nlinarith

/-- The order `d * q₁` of the containing rational cyclotomic field is at most `x ^ 12`. -/
theorem d_mul_q₁_le_pow_twelve (D : AdmissibleData P vacuumBound x) :
    (P.d : ℝ) * P.q₁ (22 * D.e) ≤ (x : ℝ) ^ 12 := by
  apply P.d_mul_q₁_le_pow_twelve (P.max_pow_four_le_of_cutoffs D.constant_le D.log_b_pow_le)
  exact_mod_cast (dyadicTower_bounds D.length_mem.1 D.length_mem.2).2

/-- The progression modulus is at most `x ^ (33 * (q₀ * d))`. -/
theorem q₂_le (D : AdmissibleData P vacuumBound x) :
    P.q₂ (22 * D.e) ≤ x ^ (33 * (P.q₀ * P.d)) :=
  P.q₂_le (by have := D.three_pow_eight_le_cutoff; omega) D.exponent_le

/-- The cyclotomic level `q₁` is at most `x ^ 12`. -/
theorem q₁_le_pow_twelve (D : AdmissibleData P vacuumBound x) : P.q₁ (22 * D.e) ≤ x ^ 12 := by
  have h : (P.q₁ (22 * D.e) : ℝ) ≤ (P.d : ℝ) * P.q₁ (22 * D.e) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast P.prime_d.one_lt.le)
  exact_mod_cast h.trans D.d_mul_q₁_le_pow_twelve

/-- The cyclotomic host has at most `x ^ 12` infinite places. -/
theorem host_place_count_le (D : AdmissibleData P vacuumBound x) :
    (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) ≤ (x : ℝ) ^ 12 := by
  rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
  exact_mod_cast (Nat.totient_le _).trans D.q₁_le_pow_twelve

/-- The tower degree of admissible data is at least `x ^ 11`. -/
theorem pow_eleven_le_towerDeg (D : AdmissibleData P vacuumBound x) :
    x ^ 11 ≤ towerDeg (22 * D.e) :=
  (dyadicTower_bounds D.length_mem.1 D.length_mem.2).1.trans (two_pow_le_towerDeg _)

/-- The tower degree of admissible data is at most `x ^ 11 * (log b) ^ (1 / 5)`. -/
theorem towerDeg_le_pow_mul_log_rpow (D : AdmissibleData P vacuumBound x) :
    (towerDeg (22 * D.e) : ℝ) ≤ (x : ℝ) ^ 11 * log (D.b : ℝ) ^ (1 / 5 : ℝ) := by
  have hlog : 10 ^ (7 : ℕ) ≤ log (log (D.b : ℝ)) := by
    linarith only [D.sixty_four_mul_ten_pow_twelve_le_log_log_b]
  have hhi : (2 : ℝ) ^ (22 * D.e) ≤ (4 * (x : ℝ)) ^ 11 := by
    rw [mul_pow, show (4 : ℝ) ^ 11 = 2 ^ 22 by norm_num]
    exact_mod_cast (dyadicTower_bounds D.length_mem.1 D.length_mem.2).2
  have hscale : log (x : ℝ) ^ 6 ≤ log (D.b : ℝ) :=
    (pow_le_pow_left₀ (log_natCast_nonneg x) (log_le_log (Nat.cast_pos.mpr D.x_pos)
      (Nat.cast_le.mpr D.x_le_x₁_and_x₁_le_b.1)) 6).trans D.log_x₁_pow_le
  exact OneSidedBound.towerDeg_le_pow_mul_log_rpow hhi hscale hlog

/-- At every infinite place `v` of the host, the cyclotomic different expression
`u * Φ'_{q₁}(ζ) * √(-d)` has size between `x ^ 10` and `x ^ 12`, for every root of unity `u`.
The bound holds for all admissible data, with no further largeness assumption on `x`. -/
theorem apply_different_generator_mem_Icc (D : AdmissibleData P vacuumBound x)
    (v : InfinitePlace (P.hostField (22 * D.e))) {u : P.hostField (22 * D.e)}
    (hu : IsOfFinOrder u) :
    v (u * (Polynomial.cyclotomic (P.q₁ (22 * D.e)) (P.hostField (22 * D.e))).derivative.eval
        (P.hostRoot (22 * D.e)) * algebraMap P.baseField _ P.baseRoot) ∈
      Icc ((x : ℝ) ^ 10) ((x : ℝ) ^ 12) := by
  have hroot := (P.isPrimitiveRoot_hostRoot (22 * D.e)).map_of_injective v.embedding.injective
  rw [P.q₁_def] at hroot
  have hbase : (algebraMap P.baseField (P.hostField (22 * D.e)) P.baseRoot) ^ 2 =
      ((-(P.d : ℤ) : ℤ) : P.hostField (22 * D.e)) := by
    rw [← map_pow, P.baseRoot_sq]
    simp
  obtain ⟨A, hA, hsize, hAlog⟩ := v.embedding.exists_pos_norm_apply_cyclotomic_different_eq
    P.q₀_ne_zero (P.primeFactors_towerDeg_subset _) hu hroot hbase
  have h := P.mul_sqrt_mem_Icc vacuumBound D.constant_le D.log_b_pow_le
    (by exact_mod_cast D.pow_eleven_le_towerDeg)
    D.towerDeg_le_pow_mul_log_rpow hA
    (hAlog.trans (P.sum_abs_log_norm_eval_cyclotomic_derivative_le_constantBound vacuumBound))
  rw [← InfinitePlace.norm_embedding_eq, P.q₁_def, hsize]
  simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P.d)] using h

/-- The first auxiliary prime is congruent to one modulo the host splitting modulus. -/
theorem p₀_modEq_one_q₂ (D : AdmissibleData P vacuumBound x) :
    D.p₀ ≡ 1 [MOD P.q₂ (22 * D.e)] :=
  D.p₀_modEq.of_dvd (dvd_pow_self _ two_ne_zero)

/-- The second auxiliary prime is congruent to one modulo the host splitting modulus. -/
theorem p₁_modEq_one_q₂ (D : AdmissibleData P vacuumBound x) :
    D.p₁ ≡ 1 [MOD P.q₂ (22 * D.e)] :=
  D.p₁_modEq.of_dvd (dvd_pow_self _ two_ne_zero)

/-- The level prime is congruent to one modulo the host splitting modulus. -/
theorem N_modEq_one_q₂ (D : AdmissibleData P vacuumBound x) :
    D.N ≡ 1 [MOD P.q₂ (22 * D.e)] :=
  D.N_modEq.of_dvd (dvd_pow_self _ two_ne_zero)

/-- The first scale separation in logarithmic form: `100 * log (log b) ≤ log x`,
from the power-form field `log b ^ 100 ≤ x`. -/
theorem hundred_mul_log_log_b_le_log (D : AdmissibleData P vacuumBound x) :
    100 * log (log (D.b : ℝ)) ≤ log (x : ℝ) := by
  have hb : (0 : ℝ) < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have h := Real.le_log_of_pow_le hb D.log_b_pow_le
  simpa only [Nat.cast_ofNat] using h

/-- The second scale separation in logarithmic form: `10 ^ 6 * log x ≤ log x₁`,
from the power-form field `x ^ (10 ^ 6) ≤ x₁`. -/
theorem million_mul_log_le_log_x₁ (D : AdmissibleData P vacuumBound x) :
    (10 ^ 6 : ℝ) * log (x : ℝ) ≤ log (D.x₁ : ℝ) := by
  have hx : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr D.x_pos
  have hpow : (x : ℝ) ^ (10 ^ 6 : ℕ) ≤ (D.x₁ : ℝ) := by exact_mod_cast D.pow_x_le_x₁
  have h := Real.le_log_of_pow_le hx hpow
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The third scale separation in logarithmic form: `10 ^ 6 * log x₁ ≤ log b`,
from the power-form field `x₁ ^ (10 ^ 6) ≤ b`. -/
theorem million_mul_log_x₁_le_log_b (D : AdmissibleData P vacuumBound x) :
    (10 ^ 6 : ℝ) * log (D.x₁ : ℝ) ≤ log (D.b : ℝ) := by
  have hx₁ : (0 : ℝ) < (D.x₁ : ℝ) := Nat.cast_pos.mpr D.x₁_pos
  have hpow : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ (D.b : ℝ) := by exact_mod_cast D.pow_x₁_le_b
  have h := Real.le_log_of_pow_le hx₁ hpow
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The fourth scale separation in logarithmic form: `6 * log (log x₁) ≤ log (log b)`,
from the power-form field `(log x₁) ^ 6 ≤ log b`. -/
theorem six_mul_log_log_x₁_le_log_log_b (D : AdmissibleData P vacuumBound x) :
    6 * log (log (D.x₁ : ℝ)) ≤ log (log (D.b : ℝ)) := by
  have hx : 2 ≤ x := le_trans (by decide) D.three_pow_eight_le_cutoff
  have hx₁ : (1 : ℝ) < (D.x₁ : ℝ) := by
    have h1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hx)
    exact h1.trans_le (by exact_mod_cast D.x_le_x₁_and_x₁_le_b.1)
  have hlog : (0 : ℝ) < log (D.x₁ : ℝ) := Real.log_pos hx₁
  have h := Real.le_log_of_pow_le hlog D.log_x₁_pow_le
  simpa only [Nat.cast_ofNat] using h

/-- The two auxiliary primes as a `Fin 2`-family: index `0` is the first auxiliary
prime and index `1` is the second. -/
def auxiliaryPrime (D : AdmissibleData P vacuumBound x) : Fin 2 → ℕ := ![D.p₀, D.p₁]

/-- The auxiliary prime family is the two-entry vector of the auxiliary primes. -/
theorem auxiliaryPrime_def (D : AdmissibleData P vacuumBound x) :
    D.auxiliaryPrime = ![D.p₀, D.p₁] := (rfl)

/-- The auxiliary prime at index `0` is the first auxiliary prime. -/
@[simp] theorem auxiliaryPrime_zero (D : AdmissibleData P vacuumBound x) :
    D.auxiliaryPrime 0 = D.p₀ := by
  simp [auxiliaryPrime]

/-- The auxiliary prime at index `1` is the second auxiliary prime. -/
@[simp] theorem auxiliaryPrime_one (D : AdmissibleData P vacuumBound x) :
    D.auxiliaryPrime 1 = D.p₁ := by
  simp [auxiliaryPrime]

/-- The auxiliary prime family is injective, since the two auxiliary primes differ. -/
theorem auxiliaryPrime_injective (D : AdmissibleData P vacuumBound x) :
    Function.Injective D.auxiliaryPrime :=
  Matrix.injective_pair_iff_ne.mpr D.p₀_ne_p₁

/-- Every auxiliary prime is prime. -/
theorem auxiliaryPrime_prime (D : AdmissibleData P vacuumBound x) (i : Fin 2) :
    (D.auxiliaryPrime i).Prime := by
  fin_cases i
  · simpa using D.prime_p₀
  · simpa using D.prime_p₁

/-- Every auxiliary prime is congruent to `1` modulo the squared progression modulus. -/
theorem auxiliaryPrime_modEq (D : AdmissibleData P vacuumBound x) (i : Fin 2) :
    D.auxiliaryPrime i ≡ 1 [MOD P.q₂ (22 * D.e) ^ 2] := by
  fin_cases i
  · simpa using D.p₀_modEq
  · simpa using D.p₁_modEq

/-- Every auxiliary prime lies in the size interval `[b ^ 10, b ^ 11]`. -/
theorem auxiliaryPrime_mem (D : AdmissibleData P vacuumBound x) (i : Fin 2) :
    D.auxiliaryPrime i ∈ Set.Icc (D.b ^ 10) (D.b ^ 11) := by
  fin_cases i
  · simpa using D.p₀_mem
  · simpa using D.p₁_mem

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
