/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host

/-!
# Transported data of an admissible datum

The fields of `AdmissibleData` are stored in power form; this file records the
logarithmic forms in which the short-spanning construction consumes them. With
`X₀ = log x`, `X₁ = log x₁` and `B = log b`, every admissible datum satisfies
`100 * log B ≤ X₀`, `10 ^ 6 * X₀ ≤ X₁`, `10 ^ 6 * X₁ ≤ B` and `6 * log X₁ ≤ log B`.
The remaining scale inequality of the construction, the one involving the parameter
constant, is not a transport of the power-form fields and is not recorded here.

The sparse set `bPlaces` is stored as a set of cyclotomic labels. Read on the
infinite places of the host through `Parameters.hostPlaceEquiv`, the same set is
`bPlacesPlaces`; its cardinality, its class `-1` property and its sparsity are the
transported ones. The two auxiliary primes are packaged as the `Fin 2`-family
`auxiliaryPrime`, with primality, the progression and the size interval at every
index, and the mean of the logarithmic cutoff weights is the same over the places
as over the labels.

The transported forms follow the data of `New.Data` in
`grh/src/New/Reduction/Data/AdmissibleData.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the auxiliary prime family is
called `levelPrime`; in TauCeti the level prime is `N`.
-/

public noncomputable section

open Real Set
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The first scale separation in logarithmic form: `100 * log (log b) ≤ log x`,
from the power-form field `log b ^ 100 ≤ x`. -/
theorem hundred_mul_log_log_b_le_log : 100 * log (log (D.b : ℝ)) ≤ log (x : ℝ) := by
  have hb : (0 : ℝ) < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have h := Real.le_log_of_pow_le hb D.log_b_pow_le
  simpa only [Nat.cast_ofNat] using h

/-- The second scale separation in logarithmic form: `10 ^ 6 * log x ≤ log x₁`,
from the power-form field `x ^ (10 ^ 6) ≤ x₁`. -/
theorem million_mul_log_le_log_x₁ : (10 ^ 6 : ℝ) * log (x : ℝ) ≤ log (D.x₁ : ℝ) := by
  have hx : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr D.x_pos
  have hpow : (x : ℝ) ^ (10 ^ 6 : ℕ) ≤ (D.x₁ : ℝ) := by exact_mod_cast D.pow_x_le_x₁
  have h := Real.le_log_of_pow_le hx hpow
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The third scale separation in logarithmic form: `10 ^ 6 * log x₁ ≤ log b`,
from the power-form field `x₁ ^ (10 ^ 6) ≤ b`. -/
theorem million_mul_log_x₁_le_log_b : (10 ^ 6 : ℝ) * log (D.x₁ : ℝ) ≤ log (D.b : ℝ) := by
  have hx₁ : (0 : ℝ) < (D.x₁ : ℝ) := Nat.cast_pos.mpr D.x₁_pos
  have hpow : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ (D.b : ℝ) := by exact_mod_cast D.pow_x₁_le_b
  have h := Real.le_log_of_pow_le hx₁ hpow
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The fourth scale separation in logarithmic form: `6 * log (log x₁) ≤ log (log b)`,
from the power-form field `(log x₁) ^ 6 ≤ log b`. -/
theorem six_mul_log_log_x₁_le_log_log_b :
    6 * log (log (D.x₁ : ℝ)) ≤ log (log (D.b : ℝ)) := by
  have hx : 2 ≤ x := le_trans (by decide) D.three_pow_eight_le_cutoff
  have hx₁ : (1 : ℝ) < (D.x₁ : ℝ) := by
    have h1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hx)
    exact h1.trans_le (by exact_mod_cast D.x_le_x₁_and_x₁_le_b.1)
  have hlog : (0 : ℝ) < log (D.x₁ : ℝ) := Real.log_pos hx₁
  have h := Real.le_log_of_pow_le hlog D.log_x₁_pow_le
  simpa only [Nat.cast_ofNat] using h

/-- The four scale separations of an admissible datum, in logarithmic form. -/
theorem log_form_scale_inequalities :
    100 * log (log (D.b : ℝ)) ≤ log (x : ℝ) ∧
      (10 ^ 6 : ℝ) * log (x : ℝ) ≤ log (D.x₁ : ℝ) ∧
      (10 ^ 6 : ℝ) * log (D.x₁ : ℝ) ≤ log (D.b : ℝ) ∧
      6 * log (log (D.x₁ : ℝ)) ≤ log (log (D.b : ℝ)) :=
  ⟨D.hundred_mul_log_log_b_le_log, D.million_mul_log_le_log_x₁,
    D.million_mul_log_x₁_le_log_b, D.six_mul_log_log_x₁_le_log_log_b⟩

/-- The sparse places of the host: the sparse labels read on the infinite places
through `Parameters.hostPlaceEquiv`. -/
def bPlacesPlaces : Finset (NumberField.InfinitePlace (P.hostField (22 * D.e))) :=
  D.bPlaces.map (P.hostPlaceEquiv (22 * D.e)).symm.toEmbedding

/-- A place is sparse exactly when its label is a sparse label. -/
@[simp] theorem mem_bPlacesPlaces
    {w : NumberField.InfinitePlace (P.hostField (22 * D.e))} :
    w ∈ D.bPlacesPlaces ↔ P.hostPlaceEquiv (22 * D.e) w ∈ D.bPlaces := by
  simp only [bPlacesPlaces, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    simpa using hτ
  · intro h
    exact ⟨_, h, (P.hostPlaceEquiv (22 * D.e)).symm_apply_apply w⟩

/-- The sparse places have the same cardinality as the sparse labels. -/
theorem card_bPlacesPlaces : D.bPlacesPlaces.card = D.bPlaces.card :=
  Finset.card_map _

/-- Every sparse place has class `-1` modulo the base modulus, through its label. -/
theorem bPlacesPlaces_class
    {w : NumberField.InfinitePlace (P.hostField (22 * D.e))} (hw : w ∈ D.bPlacesPlaces) :
    ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) (P.hostPlaceEquiv (22 * D.e) w) = -1 :=
  D.bPlaces_class _ (D.mem_bPlacesPlaces.mp hw)

/-- Sparsity of the sparse labels, transported to the sparse places: the image of
the sparse places under `Parameters.hostPlaceEquiv` is sparse. -/
theorem isSparse_image_bPlacesPlaces :
    P.IsSparse (22 * D.e) ((3 ^ D.e' + 1 - 2 ^ D.e) * (5 * 3 ^ D.e'))
      ((P.hostPlaceEquiv (22 * D.e)) '' ↑D.bPlacesPlaces) := by
  have h : (P.hostPlaceEquiv (22 * D.e)) '' ↑D.bPlacesPlaces = ↑D.bPlaces := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using D.mem_bPlacesPlaces.mp hw
    · intro hτ
      refine ⟨(P.hostPlaceEquiv (22 * D.e)).symm τ, ?_, Equiv.apply_symm_apply _ _⟩
      change (P.hostPlaceEquiv (22 * D.e)).symm τ ∈ D.bPlacesPlaces
      rw [D.mem_bPlacesPlaces, Equiv.apply_symm_apply]
      simpa using hτ
  rw [h]
  exact D.isSparse

/-- The two auxiliary primes as a `Fin 2`-family: index `0` is the first auxiliary
prime and index `1` is the second. -/
def auxiliaryPrime : Fin 2 → ℕ := ![D.p₀, D.p₁]

/-- The auxiliary prime at index `0` is the first auxiliary prime. -/
@[simp] theorem auxiliaryPrime_zero : D.auxiliaryPrime 0 = D.p₀ := by
  simp [auxiliaryPrime]

/-- The auxiliary prime at index `1` is the second auxiliary prime. -/
@[simp] theorem auxiliaryPrime_one : D.auxiliaryPrime 1 = D.p₁ := by
  simp [auxiliaryPrime]

/-- The auxiliary prime family is injective, since the two auxiliary primes differ. -/
theorem auxiliaryPrime_injective : Function.Injective D.auxiliaryPrime := by
  intro i j h
  have h01 : D.auxiliaryPrime 0 ≠ D.auxiliaryPrime 1 := by
    simp only [auxiliaryPrime_zero, auxiliaryPrime_one]
    exact D.p₀_ne_p₁
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every auxiliary prime is prime. -/
theorem auxiliaryPrime_prime (i : Fin 2) : (D.auxiliaryPrime i).Prime := by
  fin_cases i
  · simpa using D.prime_p₀
  · simpa using D.prime_p₁

/-- Every auxiliary prime is congruent to `1` modulo the squared progression modulus. -/
theorem auxiliaryPrime_modEq (i : Fin 2) :
    D.auxiliaryPrime i ≡ 1 [MOD P.q₂ (22 * D.e) ^ 2] := by
  fin_cases i
  · simpa using D.p₀_modEq
  · simpa using D.p₁_modEq

/-- Every auxiliary prime lies in the size interval `[b ^ 10, b ^ 11]`. -/
theorem auxiliaryPrime_mem (i : Fin 2) :
    D.auxiliaryPrime i ∈ Set.Icc (D.b ^ 10) (D.b ^ 11) := by
  fin_cases i
  · simpa using D.p₀_mem
  · simpa using D.p₁_mem

/-- The product of the two auxiliary primes is the auxiliary level `p₀ * p₁`. -/
theorem auxiliaryPrime_zero_mul_one :
    D.auxiliaryPrime 0 * D.auxiliaryPrime 1 = D.p₀ * D.p₁ := by
  simp

/-- The mean of the logarithmic cutoff weights over the infinite places of the host
equals the mean over the cyclotomic labels. -/
theorem expect_log_cutoffWeight_places :
    (𝔼 w : NumberField.InfinitePlace (P.hostField (22 * D.e)),
        log (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) w) : ℝ)) =
      𝔼 τ, log (D.cutoffWeight τ : ℝ) :=
  Fintype.expect_equiv (P.hostPlaceEquiv (22 * D.e)) _ _ fun _ ↦ rfl

end TauCeti.OneSidedBound.AdmissibleData
