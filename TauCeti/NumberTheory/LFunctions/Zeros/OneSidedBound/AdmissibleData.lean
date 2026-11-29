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
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant

/-!
# Admissible data for the one-sided prime sum

At a fixed short cutoff `x`, the dyadic chain length determines the cyclotomic
host. The intermediate and large cutoffs and the sparse set of place labels together
determine the weights. These are also the inputs to the prime selection: the principal-level
pair and the weights determine the lower endpoint for the final level prime. We keep the
scale data separate so the endpoint can be computed before choosing the final prime.

The data and scale choices follow `New.Data` and `New.eventually_exists_data_of_isAdmissibleData`
in `New/Reduction/Data/{AdmissibleData,Existence}.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh) (revision `72fead1`).
-/

public noncomputable section

open Filter NumberField Real Set
open scoped BigOperators NNReal NumberField

namespace TauCeti.OneSidedBound

/-- The ranks, cutoffs and sparse cyclotomic labels before choosing level primes.
`vacuumBound` is the fixed nonnegative contribution of the integral vacuum to the parameter
constant. The label type uses the tower exponent `22 * e` determined by the chain length `2 ^ e`.
Via `Parameters.hostPlaceEquiv` these labels specify the infinite places of large weight. -/
@[ext] structure AdmissibleScales (P : Parameters) (vacuumBound : ℝ≥0) (x : ℕ) where
  /-- The intermediate cutoff. -/
  x₁ : ℕ
  /-- The large cutoff and the weight at the marked places. -/
  b : ℕ
  /-- The exponent of the dyadic chain length. -/
  e : ℕ
  /-- The exponent of the ternary target rank. -/
  e' : ℕ
  /-- The place labels of class `-1` at which the weight is `b`. -/
  bPlaces : Finset (ZMod (P.q₁ (22 * e)))ˣ
  e_pos : 0 < e
  e'_pos : 0 < e'
  log_log_b_ge : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ))
  log_b_pow_le : log (b : ℝ) ^ (100 : ℕ) ≤ x
  pow_x_le_x₁ : x ^ (10 ^ 6) ≤ x₁
  pow_x₁_le_b : x₁ ^ (10 ^ 6) ≤ b
  log_x₁_pow_le : log (x₁ : ℝ) ^ (6 : ℕ) ≤ log (b : ℝ)
  chainLength_mem_Icc : (2 : ℝ) ^ e ∈ Icc (√(x : ℝ)) (2 * √(x : ℝ))
  targetRank_mem_Icc : (3 : ℕ) ^ e' ∈ Icc (x ^ 5) (3 * x ^ 5)
  towerExponent_le : ((22 * e : ℕ) : ℝ) ≤ 32 * log (x : ℝ)
  q₁_mul_x₁_dvd_b : P.q₁ (22 * e) * x₁ ∣ b
  isSparse : P.IsSparse (22 * e) ((3 ^ e' + 1 - 2 ^ e) * (5 * 3 ^ e')) bPlaces
  class_eq_neg_one : ∀ v ∈ bPlaces, ZMod.unitsMap (P.q₀_dvd_q₁ (22 * e)) v = -1
  towerDeg_le_card_mul_log : (towerDeg (22 * e) : ℝ) ≤ bPlaces.card * log (b : ℝ)

namespace AdmissibleScales

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The tower exponent of the host, reducible for the dependent type of the place labels. -/
abbrev towerExponent (D : AdmissibleScales P vacuumBound x) : ℕ := 22 * D.e

/-- The number of theta lifts. -/
def chainLength (D : AdmissibleScales P vacuumBound x) : ℕ := 2 ^ D.e

/-- The order used for the prime sum at the short cutoff. -/
def order (D : AdmissibleScales P vacuumBound x) : ℕ := x * D.b

/-- The integral base weight of a place label. -/
def weight (D : AdmissibleScales P vacuumBound x) (v : (ZMod (P.q₁ D.towerExponent))ˣ) : ℕ :=
  if v ∈ D.bPlaces then D.b else D.order / D.x₁

/-- The chain length is the prescribed power of two. -/
theorem chainLength_def (D : AdmissibleScales P vacuumBound x) :
    D.chainLength = 2 ^ D.e := (rfl)

/-- The order is the product of the short and large cutoffs. -/
theorem order_def (D : AdmissibleScales P vacuumBound x) : D.order = x * D.b := (rfl)

/-- The short cutoff is at most the intermediate cutoff. -/
theorem x_le_x₁ (D : AdmissibleScales P vacuumBound x) : x ≤ D.x₁ :=
  (Nat.le_self_pow (by decide) _).trans D.pow_x_le_x₁

/-- The intermediate cutoff is at most the large cutoff. -/
theorem x₁_le_b (D : AdmissibleScales P vacuumBound x) : D.x₁ ≤ D.b :=
  (Nat.le_self_pow (by decide) _).trans D.pow_x₁_le_b

/-- The large cutoff absorbs the fixed parameter bound, so its logarithm is at least `64`. -/
theorem sixty_four_le_log_b (D : AdmissibleScales P vacuumBound x) :
    (64 : ℝ) ≤ log D.b :=
  (le_max_left _ _).trans ((P.max_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.log_log_b_ge))

/-- The short cutoff is positive by the logarithmic separation of the scales. -/
theorem x_pos (D : AdmissibleScales P vacuumBound x) : 0 < x := by
  have hlog := (by norm_num : (0 : ℝ) < 64).trans_le D.sixty_four_le_log_b
  exact_mod_cast (pow_pos hlog 100).trans_le D.log_b_pow_le

/-- The intermediate cutoff is positive. -/
theorem x₁_pos (D : AdmissibleScales P vacuumBound x) : 0 < D.x₁ := D.x_pos.trans_le D.x_le_x₁

/-- The large cutoff is positive. -/
theorem b_pos (D : AdmissibleScales P vacuumBound x) : 0 < D.b := D.x₁_pos.trans_le D.x₁_le_b

/-- The intermediate cutoff divides the order, so the smaller weight uses exact division. -/
theorem x₁_dvd_order (D : AdmissibleScales P vacuumBound x) : D.x₁ ∣ D.order :=
  (dvd_mul_left _ _).trans (D.q₁_mul_x₁_dvd_b.trans (dvd_mul_left _ _))

/-- The base weight equals the large cutoff at the marked labels. -/
@[simp] theorem weight_of_mem_bPlaces (D : AdmissibleScales P vacuumBound x)
    {v : (ZMod (P.q₁ D.towerExponent))ˣ} (hv : v ∈ D.bPlaces) : D.weight v = D.b := by
  simp [weight, hv]

/-- Away from the marked labels the base weight is the order divided by the intermediate cutoff. -/
@[simp] theorem weight_of_not_mem_bPlaces (D : AdmissibleScales P vacuumBound x)
    {v : (ZMod (P.q₁ D.towerExponent))ˣ} (hv : v ∉ D.bPlaces) :
    D.weight v = D.order / D.x₁ := by
  simp [weight, hv]

/-- The logarithmic lower endpoint for the final level, given the principal level modulus `M`.
The mean is over all place labels, hence over all infinite places of the host. -/
def logLevelMin (D : AdmissibleScales P vacuumBound x) (M : ℕ) : ℝ :=
  ThetaLift.logLevelMin D.chainLength (𝔼 v, log (D.weight v : ℝ)) M
    (rootDiscr (P.hostField D.towerExponent)) (log (D.b : ℝ))

/-- Evaluate the lower endpoint using the host discriminant and the mean logarithmic weight. -/
theorem logLevelMin_def (D : AdmissibleScales P vacuumBound x) (M : ℕ) :
    D.logLevelMin M = ThetaLift.logLevelMin D.chainLength (𝔼 v, log (D.weight v : ℝ)) M
      (rootDiscr (P.hostField D.towerExponent)) (log (D.b : ℝ)) := (rfl)

/-- The separated scales and sparse place labels exist at every sufficiently large integer.
The witnesses retain the least admissible dyadic and ternary ranks, and the rounded cutoffs. -/
theorem eventually_exists (P : Parameters) (vacuumBound : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : AdmissibleScales P vacuumBound x,
      IsLeast {u : ℕ | (∃ i : ℕ, u = 2 ^ i) ∧ √(x : ℝ) ≤ u} D.chainLength ∧
      IsLeast {u : ℕ | (∃ i : ℕ, u = 3 ^ i) ∧ x ^ 5 ≤ u} (3 ^ D.e') ∧
      D.x₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {n : ℕ | P.q₁ D.towerExponent * D.x₁ ∣ n ∧ exp ((x : ℝ) ^ ε) < (n : ℝ)} D.b ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧
      log (D.b : ℝ) ∈ Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) ∧
      P.q₂ D.towerExponent ≤ x ^ (33 * (P.q₀ * P.d)) := by
  filter_upwards [P.eventually_exists_admissible_sparse_labels
    (10 ^ 12 * P.constantBound vacuumBound) hε hε'] with x hx
  obtain ⟨e, e', x₁, b, B, he, he', hm, hr, hm', hr', hs, _, hq₂, hx₁, _, _,
    hb, hlogx₁, hlogb, hlogb', hC, hpow, hxx₁, hx₁b, hlogs, hSparse, hclass, hsize⟩ := hx
  have hdiv := hb.1.1
  have hm₁ : √(x : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast hm.1.2
  let D : AdmissibleScales P vacuumBound x :=
    { x₁ := x₁, b := b, e := e, e' := e', bPlaces := B
      e_pos := he, e'_pos := he', log_log_b_ge := hC, log_b_pow_le := hpow
      pow_x_le_x₁ := hxx₁, pow_x₁_le_b := hx₁b, log_x₁_pow_le := hlogs
      chainLength_mem_Icc := ⟨hm₁, hm'.le⟩, targetRank_mem_Icc := ⟨hr.1.2, hr'.le⟩
      towerExponent_le := hs, q₁_mul_x₁_dvd_b := hdiv, isSparse := hSparse
      class_eq_neg_one := hclass, towerDeg_le_card_mul_log := hsize }
  exact ⟨D, hm, hr, hx₁, hb, hlogx₁, ⟨hlogb, hlogb'⟩, hq₂⟩

end AdmissibleScales

/-- Admissible data at the short cutoff `x`: the separated scales with a principal-level
prime pair and a third prime in the final level window. The integral witnesses have the
prescribed conjugate products in the fixed complex realizations of the two fields. -/
@[ext] structure AdmissibleData (P : Parameters) (vacuumBound : ℝ≥0) (x : ℕ) where
  /-- Cutoffs, ranks and sparse places shared by the three prime choices. -/
  scales : AdmissibleScales P vacuumBound x
  /-- The first principal-level prime. -/
  p₀ : Nat.Primes
  /-- The second principal-level prime. -/
  p₁ : Nat.Primes
  /-- The final level prime. -/
  N : Nat.Primes
  /-- An integer of the quadratic base whose conjugate product is the principal level. -/
  πM : 𝓞 P.baseField
  /-- An integer of the host whose conjugate product is the final level. -/
  πN : 𝓞 (P.hostField scales.towerExponent)
  p₀_ne_p₁ : p₀ ≠ p₁
  p₀_modEq : (p₀ : ℕ) ≡ 1 [MOD P.q₂ scales.towerExponent ^ 2]
  p₁_modEq : (p₁ : ℕ) ≡ 1 [MOD P.q₂ scales.towerExponent ^ 2]
  N_modEq : (N : ℕ) ≡ 1 [MOD P.q₂ scales.towerExponent ^ 2]
  p₀_mem_Icc : (p₀ : ℕ) ∈ Icc (scales.b ^ 10) (scales.b ^ 11)
  p₁_mem_Icc : (p₁ : ℕ) ∈ Icc (scales.b ^ 10) (scales.b ^ 11)
  log_N_mem_Icc : log (N.val : ℝ) ∈
    Icc (scales.logLevelMin (p₀.val * p₁.val))
      (scales.logLevelMin (p₀.val * p₁.val) + √(log (scales.b : ℝ)))
  πM_mul_conj :
    let z : ℂ := ((πM : P.baseField) : ℂ)
    z * star z = (p₀.val * p₁.val : ℕ)
  πN_mul_conj :
    let z : ℂ := ((πN : P.hostField scales.towerExponent) : ℂ)
    z * star z = (N.val : ℕ)

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The logarithm of the final level lies between `m log b` and `30 m log b`. -/
theorem log_level_mem_Icc (D : AdmissibleData P vacuumBound x) :
    log (D.N.val : ℝ) ∈
      Icc (D.scales.chainLength * log D.scales.b) (30 * D.scales.chainLength * log D.scales.b) := by
  let S := D.scales
  have hC := P.max_le_constantBound vacuumBound
  have hClog := P.constantBound_le_log vacuumBound S.log_log_b_ge
  have h64 := S.sixty_four_le_log_b
  have hL : 1 ≤ log (S.b : ℝ) := by linarith
  have hb : 2 * π ≤ (S.b : ℝ) := by
    linarith [Real.pi_lt_four, Real.log_le_self (Nat.cast_nonneg (α := ℝ) S.b)]
  have hd : (P.d : ℝ) ≤ log S.b := (le_max_left _ _).trans ((le_max_right _ _).trans
    (hC.trans hClog))
  have hdx : P.d ≤ x := by
    have hpow : log (S.b : ℝ) ≤ log (S.b : ℝ) ^ (100 : ℕ) :=
      le_self_pow₀ hL (by decide)
    exact_mod_cast hd.trans (hpow.trans S.log_b_pow_le)
  have hdisc := P.rootDiscr_mem_Icc S.towerExponent (P.hostField S.towerExponent) P.discr_baseField
  have hdisc' : rootDiscr (P.hostField S.towerExponent) ∈ Icc 1 (S.b : ℝ) := by
    refine ⟨hdisc.1, hdisc.2.trans ?_⟩
    exact_mod_cast (Nat.mul_le_mul_left (P.q₁ S.towerExponent) (hdx.trans S.x_le_x₁)).trans
      (Nat.le_of_dvd S.b_pos S.q₁_mul_x₁_dvd_b)
  have hm : 2 ≤ S.chainLength := by
    rw [S.chainLength_def]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) S.e_pos
  have hp₀ : (D.p₀.val : ℝ) ∈ Icc ((S.b : ℝ) ^ 10) ((S.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast D.p₀_mem_Icc.1, by exact_mod_cast D.p₀_mem_Icc.2⟩
  have hp₁ : (D.p₁.val : ℝ) ∈ Icc ((S.b : ℝ) ^ 10) ((S.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast D.p₁_mem_Icc.1, by exact_mod_cast D.p₁_mem_Icc.2⟩
  have hmin : S.logLevelMin (D.p₀.val * D.p₁.val) ∈
      Icc (S.chainLength * log S.b) (24 * S.chainLength * log S.b) := by
    simpa only [S.logLevelMin_def, S.order_def, AdmissibleScales.weight, Nat.cast_mul] using
      logLevelMin_twoCutoff_weights_mem_Icc Finset.univ S.bPlaces hm S.x_le_x₁ hb hdisc' hp₀ hp₁
  refine ⟨hmin.1.trans D.log_N_mem_Icc.1, D.log_N_mem_Icc.2.trans ?_⟩
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hm' : (2 : ℝ) ≤ S.chainLength := by exact_mod_cast hm
  have hml := mul_nonneg (sub_nonneg.mpr hm') (zero_le_one.trans hL)
  linarith only [hmin.2, hsqrt, hml, hL]

end AdmissibleData

end TauCeti.OneSidedBound
