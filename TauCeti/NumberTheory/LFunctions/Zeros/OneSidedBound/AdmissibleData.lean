/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Level
public import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality

/-!
# Admissible data for the one-sided prime sum

The short and long cutoffs, the rank choices, the sparse set of large-weight places and the
three integral level primes belong to one datum. In particular the norm generators live in
the quadratic base and the cyclotomic host at the very same tower exponent that determines
the places. The window for the last prime depends on the product of the first two primes.

The data and the order of assembly follow `New.Data` and
`New.eventually_exists_data_of_isAdmissibleData` in `New/Reduction/Data/AdmissibleData.lean`
and `New/Reduction/Data/Existence.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1`. The places are represented by their cyclotomic unit coordinates.
-/

public section

open Filter NumberField Real Set
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound

/-- The base weight of a place: `b` on the sparse set and the integral quotient `xb / x₁`
elsewhere. -/
def admissibleWeight {ι : Type*} [DecidableEq ι] (B : Finset ι) (x x₁ b : ℕ) (v : ι) : ℕ :=
  if v ∈ B then b else x * b / x₁

/-- The two cases of the integral base weight. -/
theorem admissibleWeight_def {ι : Type*} [DecidableEq ι] (B : Finset ι) (x x₁ b : ℕ) (v : ι) :
    admissibleWeight B x x₁ b v = (if v ∈ B then b else x * b / x₁) := (rfl)

/-- A place in the sparse set has weight `b`. -/
@[simp] theorem admissibleWeight_of_mem {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (x x₁ b : ℕ) {v : ι} (hv : v ∈ B) : admissibleWeight B x x₁ b v = b := by
  simp [admissibleWeight_def, hv]

/-- A place outside the sparse set has weight `xb / x₁`. -/
@[simp] theorem admissibleWeight_of_notMem {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (x x₁ b : ℕ) {v : ι} (hv : v ∉ B) : admissibleWeight B x x₁ b v = x * b / x₁ := by
  simp [admissibleWeight_def, hv]

/-- The two principal-level primes and the final level prime for fixed scales and weights.
The conjugate products are taken in the fixed complex embeddings of the respective fields. -/
structure AdmissibleLevels (P : Parameters) (s m x x₁ b : ℕ)
    (B : Finset (ZMod (P.q₁ s))ˣ) where
  /-- The first principal-level prime. -/
  p₀ : ℕ
  /-- The second principal-level prime. -/
  p₁ : ℕ
  p₀_prime : p₀.Prime
  p₁_prime : p₁.Prime
  p₀_ne_p₁ : p₀ ≠ p₁
  p₀_modEq : p₀ ≡ 1 [MOD P.q₂ s ^ 2]
  p₁_modEq : p₁ ≡ 1 [MOD P.q₂ s ^ 2]
  p₀_mem_Icc : p₀ ∈ Icc (b ^ 10) (b ^ 11)
  p₁_mem_Icc : p₁ ∈ Icc (b ^ 10) (b ^ 11)
  /-- A quadratic algebraic integer with conjugate product `p₀p₁`. -/
  principalGenerator : 𝓞 P.baseField
  principalGenerator_mul_conj :
    ((principalGenerator : P.baseField) : ℂ) * star ((principalGenerator : P.baseField) : ℂ) =
      (p₀ : ℂ) * (p₁ : ℂ)
  /-- The prime at the final level. -/
  levelPrime : ℕ
  levelPrime_prime : levelPrime.Prime
  levelPrime_modEq : levelPrime ≡ 1 [MOD P.q₂ s ^ 2]
  log_levelPrime_mem_Icc :
    let U := ThetaLift.logLevelMin m
      (𝔼 v, log (admissibleWeight B x x₁ b v : ℝ)) ((p₀ : ℝ) * p₁)
      (rootDiscr (P.hostField s)) (log b)
    log levelPrime ∈ Icc U (U + √(log b))
  /-- A host algebraic integer with conjugate product equal to the final level prime. -/
  levelGenerator : 𝓞 (P.hostField s)
  levelGenerator_mul_conj :
    ((levelGenerator : P.hostField s) : ℂ) * star ((levelGenerator : P.hostField s) : ℂ) =
      (levelPrime : ℂ)

/-- Admissible data at the integer cutoff `x`. The exponents give the dyadic chain length
`2 ^ e`, the ternary target rank `3 ^ e'` and the common tower exponent `22 * e`.
`vacuumBound` is the fixed exponent budget in the parameter constant. -/
structure AdmissibleData (P : Parameters) (vacuumBound : ℝ≥0) (x : ℕ) where
  x_pos : 0 < x
  /-- The second cutoff. -/
  x₁ : ℕ
  /-- The large weight on the sparse set. -/
  b : ℕ
  /-- The dyadic exponent of the chain length. -/
  e : ℕ
  /-- The ternary exponent of the target rank. -/
  e' : ℕ
  e_pos : 0 < e
  e'_pos : 0 < e'
  sqrt_le_chainLength : √(x : ℝ) ≤ ((2 ^ e : ℕ) : ℝ)
  chainLength_le : ((2 ^ e : ℕ) : ℝ) ≤ 2 * √(x : ℝ)
  pow_le_targetRank : x ^ 5 ≤ 3 ^ e'
  targetRank_le : 3 ^ e' ≤ 3 * x ^ 5
  towerExponent_le : (22 * e : ℝ) ≤ 32 * log (x : ℝ)
  log_log_b_ge : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ))
  log_b_pow_le : log (b : ℝ) ^ (100 : ℕ) ≤ x
  x_pow_le_x₁ : x ^ (10 ^ 6) ≤ x₁
  x₁_pow_le_b : x₁ ^ (10 ^ 6) ≤ b
  log_x₁_pow_le : log (x₁ : ℝ) ^ (6 : ℕ) ≤ log b
  cutoff_dvd : P.q₁ (22 * e) * x₁ ∣ b
  /-- The sparse set of places of maximal base weight. -/
  bPlaces : Finset (ZMod (P.q₁ (22 * e)))ˣ
  bPlaces_class : ∀ v ∈ bPlaces, ZMod.unitsMap (P.q₀_dvd_q₁ (22 * e)) v = -1
  bPlaces_card : (towerDeg (22 * e) : ℝ) ≤ bPlaces.card * log b
  bPlaces_sparse : P.IsSparse (22 * e) ((3 ^ e' + 1 - 2 ^ e) * (5 * 3 ^ e')) bPlaces
  /-- The prime choices with their norm witnesses at the weights of this datum. -/
  levels : AdmissibleLevels P (22 * e) (2 ^ e) x x₁ b bPlaces

/-- Assemble admissible data from the availability of the level primes at the selected
scales. The level supplier is tested at the same rank and cutoffs used to construct the
sparse set, with the polynomial bound for the progression modulus. The construction retains
the least rank choices, the rounding rule for `b` and the logarithmic scale estimates. -/
theorem Parameters.eventually_exists_admissibleData_of_levels (P : Parameters)
    (vacuumBound : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 100)
    (hlevels : ∀ᶠ x : ℕ in atTop, ∀ e x₁ b : ℕ,
      √(x : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) → ((2 ^ e : ℕ) : ℝ) ≤ 2 * √(x : ℝ) → x ≤ x₁ →
      P.q₁ (22 * e) * x₁ ∣ b → P.q₂ (22 * e) ≤ x ^ (33 * (P.q₀ * P.d)) →
      (x : ℝ) ^ ε ≤ log b → log b ≤ (x : ℝ) ^ ε + 1 →
      ∀ B : Finset (ZMod (P.q₁ (22 * e)))ˣ,
        Nonempty (AdmissibleLevels P (22 * e) (2 ^ e) x x₁ b B)) :
    ∀ᶠ x : ℕ in atTop, ∃ D : AdmissibleData P vacuumBound x,
      IsLeast {u : ℕ | (∃ i : ℕ, u = 2 ^ i) ∧ √(x : ℝ) ≤ u} (2 ^ D.e) ∧
      IsLeast {u : ℕ | (∃ i : ℕ, u = 3 ^ i) ∧ x ^ 5 ≤ u} (3 ^ D.e') ∧
      D.x₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {u : ℕ | P.q₁ (22 * D.e) * D.x₁ ∣ u ∧ exp ((x : ℝ) ^ ε) < (u : ℝ)} D.b ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ (x : ℝ) ^ ε ≤ log D.b ∧
      log D.b ≤ (x : ℝ) ^ ε + 1 := by
  obtain ⟨_, -, hscale⟩ := P.eventually_exists_admissible_ranks_and_scales
    (10 ^ 12 * P.constantBound vacuumBound) hε hε'
  filter_upwards [hscale, hlevels, eventually_gt_atTop (0 : ℕ)] with x hx hchoose hxpos
  obtain ⟨e, e', x₁, b, H, he, he', hm, hr, hm', hr', hs, -, hq₂, hsparse, hx₁, -, -, hb,
    hlogx₁, hlogb, hlogb', hC, hsep, hxpow, hx₁pow, hlogsep, -, hfit, hsize⟩ := hx
  obtain ⟨B, hBcard, hBsparse, hBclass⟩ := P.exists_large_sparse_place_labels hfit hsparse
  have hBsize : (towerDeg (22 * e) : ℝ) ≤ B.card * log b :=
    hsize.trans (mul_le_mul_of_nonneg_right hBcard (log_natCast_nonneg b))
  have hxle : x ≤ x₁ := (Nat.le_self_pow (by decide : (10 : ℕ) ^ 6 ≠ 0) x).trans hxpow
  obtain ⟨levels⟩ := hchoose e x₁ b hm.1.2 hm'.le hxle hb.1.1 hq₂ hlogb hlogb' B
  let D : AdmissibleData P vacuumBound x :=
    { x_pos := hxpos
      x₁ := x₁
      b := b
      e := e
      e' := e'
      e_pos := he
      e'_pos := he'
      sqrt_le_chainLength := hm.1.2
      chainLength_le := hm'.le
      pow_le_targetRank := hr.1.2
      targetRank_le := hr'.le
      towerExponent_le := by exact_mod_cast hs
      log_log_b_ge := hC
      log_b_pow_le := hsep
      x_pow_le_x₁ := hxpow
      x₁_pow_le_b := hx₁pow
      log_x₁_pow_le := hlogsep
      cutoff_dvd := hb.1.1
      bPlaces := B
      bPlaces_class := hBclass
      bPlaces_card := hBsize
      bPlaces_sparse := hBsparse
      levels := levels }
  exact ⟨D, hm, hr, hx₁, hb, hlogx₁, hlogb, hlogb'⟩

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The second cutoff is no smaller than the first. -/
theorem le_x₁ (D : AdmissibleData P vacuumBound x) : x ≤ D.x₁ :=
  (Nat.le_self_pow (by decide : (10 : ℕ) ^ 6 ≠ 0) x).trans D.x_pow_le_x₁

/-- The large weight is at least the second cutoff. -/
theorem x₁_le_b (D : AdmissibleData P vacuumBound x) : D.x₁ ≤ D.b :=
  (Nat.le_self_pow (by decide : (10 : ℕ) ^ 6 ≠ 0) D.x₁).trans D.x₁_pow_le_b

/-- A bound on the place remainder at an admissible datum gives the short-cutoff bound.
The scale, cardinality budget and residue classes are supplied by the datum itself. -/
theorem primeRemainder_le (D : AdmissibleData P vacuumBound x)
    (hmain : ((2 ^ D.e : ℕ) : ℝ) * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b)
      (x * D.b : ℕ) x D.x₁ ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (x * D.b : ℕ) * log (D.b : ℝ) ^ 5) :
    primeRemainder P.d P.q₀ x ≤
      (P.q₀.totient : ℝ) * log (D.b : ℝ) ^ 6 / ((2 ^ D.e : ℕ) : ℝ) +
        |primeRemainder P.d P.q₀ D.x₁| + log D.b * |primeRemainder P.d 1 D.x₁| := by
  have hx₁ : 0 < D.x₁ := D.x_pos.trans_le D.le_x₁
  have hb := hx₁.trans_le D.x₁_le_b
  have hcut : ⌊max (x : ℝ) (D.x₁ : ℝ)⌋₊ ≤ x * D.b := by
    rw [max_eq_right (Nat.cast_le.mpr D.le_x₁), Nat.floor_natCast]
    exact D.x₁_le_b.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have hcard : ((Finset.univ.filter
      fun v ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) v = 1).card : ℝ) ≤
      D.bPlaces.card * log D.b := by
    rw [← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]
    exact D.bPlaces_card
  exact P.primeRemainder_le_of_totalRemainder_bound D.bPlaces_class
    (Nat.cast_pos.mpr (Nat.mul_pos D.x_pos hb)) (Nat.cast_pos.mpr D.x_pos)
    (Nat.cast_pos.mpr hx₁) hcut (by positivity) hcard hmain

end AdmissibleData

end TauCeti.OneSidedBound
