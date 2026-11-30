/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LogCard
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TowerDegreeBounds
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# The order of the auxiliary reduction group

At the auxiliary places, the product of the finite general linear group orders bounds the
orders of class stabilizers that inject into this product. Its logarithm also controls the
cost of scaling a projection by the group order. For these upper bounds the rational ideal
`(p₀p₁)` already bounds the product of the selected residue-field sizes; a precise factorization
of the auxiliary ideal is not needed.

The polynomial bound is that of `New.Data.log_chosenGroupOrder_le` in
[lsernau/grh-lean, `grh/src/New/UpperBound/Objects/LiftChains.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public noncomputable section

open Ideal IsDedekindDomain Matrix Module NumberField NumberField.IsCMField Real
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)
local notation "πaux" => algebraMap (𝓞 P.baseField) (𝓞 E)
  (ringOfIntegersComplexConj P.baseField D.πM)

private theorem auxiliaryFactor_mul :
    algebraMap (𝓞 P.baseField) (𝓞 E) D.πM * πaux = ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) := by
  simpa only [map_mul, map_natCast, Nat.cast_mul] using
    congrArg (algebraMap (𝓞 P.baseField) (𝓞 E)) D.πM_mul_conj

/-- The chosen auxiliary places of the host: the primes dividing the conjugate of the stored
quadratic norm witness. -/
def auxiliaryPrimePlaces : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  have hπ : πaux ≠ 0 := by
    apply right_ne_zero_of_mul (a := algebraMap (𝓞 P.baseField) (𝓞 E) D.πM)
    rw [D.auxiliaryFactor_mul, Nat.cast_ne_zero]
    exact Nat.mul_ne_zero D.prime_p₀.ne_zero D.prime_p₁.ne_zero
  have := Ideal.finite_heightOneSpectrum_le (span_singleton_eq_bot.not.mpr hπ)
  exact Set.Finite.toFinset {w : HeightOneSpectrum (𝓞 E) | span {πaux} ≤ w.asIdeal}.toFinite

/-- Membership in the auxiliary place set is equivalent to containing the chosen generator. -/
@[simp] theorem mem_auxiliaryPrimePlaces_iff {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ D.auxiliaryPrimePlaces ↔ πaux ∈ w.asIdeal := by
  classical
  simp only [auxiliaryPrimePlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    span_singleton_le_iff_mem]

/-- Bound the log order of the auxiliary reduction group of any rank `n` by the rational
auxiliary modulus. -/
theorem log_natCard_auxiliaryReduction_le (n : ℕ) :
    log (Nat.card ((w : D.auxiliaryPrimePlaces) → GL (Fin n) (𝓞 E ⧸ w.val.asIdeal))) ≤
      (n : ℝ) ^ 2 * (finrank ℚ E * log ((D.p₀ : ℝ) * D.p₁)) := by
  classical
  let S := D.auxiliaryPrimePlaces
  have hS (w) (hw : w ∈ S) : w.asIdeal ∣ span {((D.p₀ * D.p₁ : ℕ) : 𝓞 E)} := by
    rw [Ideal.dvd_iff_le, span_singleton_le_iff_mem, ← D.auxiliaryFactor_mul]
    exact w.asIdeal.mul_mem_left _ (D.mem_auxiliaryPrimePlaces_iff.mp hw)
  have hI : span {((D.p₀ * D.p₁ : ℕ) : 𝓞 E)} ≠ ⊥ := by
    simp [D.prime_p₀.ne_zero, D.prime_p₁.ne_zero]
  let (w : S) : Finite (𝓞 E ⧸ w.val.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  calc
    _ ≤ (n : ℝ) ^ 2 * ∑ w : S, log (Nat.card (𝓞 E ⧸ w.val.asIdeal)) := by
      simpa using (Matrix.GeneralLinearGroup.log_natCard_pi_le (n := Fin n)
        (R := fun w : S ↦ 𝓞 E ⧸ w.val.asIdeal))
    _ = (n : ℝ) ^ 2 * ∑ w ∈ S, log (absNorm w.asIdeal) := by
      simp only [← absNorm_eq_natCard]
      congr 1
      exact Finset.sum_attach S (fun w ↦ log (absNorm w.asIdeal))
    _ ≤ (n : ℝ) ^ 2 * log (absNorm (span {((D.p₀ * D.p₁ : ℕ) : 𝓞 E)})) :=
      mul_le_mul_of_nonneg_left (sum_log_absNorm_le_log_absNorm hI S hS) (sq_nonneg _)
    _ = _ := by rw [absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, log_pow, Nat.cast_mul]

private theorem hostDegree_le : (finrank ℚ E : ℝ) ≤ 2 * (x : ℝ) ^ 11 * log (D.b : ℝ) ^ 2 := by
  have hL := D.sixty_four_le_log_b
  have hC : (64 : ℝ) ≤ P.constantBound C := (le_max_left _ _).trans (P.max_le_constantBound C)
  have hdeep : (10 : ℝ) ^ 7 ≤ log (log (D.b : ℝ)) := by linarith only [D.constant_le, hC]
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hscale : log (x : ℝ) ^ 6 ≤ log (D.b : ℝ) :=
    (pow_le_pow_left₀ (log_natCast_nonneg x)
      (log_le_log (Nat.cast_pos.mpr D.x_pos) (Nat.cast_le.mpr hxx₁)) 6).trans D.log_x₁_pow_le
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ (4 * (x : ℝ)) ^ 11 := by
    have hsq : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := by
      calc
        _ ≤ (2 * √(x : ℝ)) ^ 2 := by gcongr; exact D.length_mem.2
        _ = _ := by rw [mul_pow, sq_sqrt (by positivity)]; norm_num
    calc
      _ = (((2 : ℝ) ^ D.e) ^ 2) ^ 11 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 22 D.e]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsq 11
  have hϕ : (P.q₀.totient : ℝ) ≤ log (D.b : ℝ) :=
    (P.totient_le_constantBound C).trans (P.constantBound_le_log C D.constant_le)
  have hplaces : Fintype.card (InfinitePlace E) = InfinitePlace.nrComplexPlaces E := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  rw [IsTotallyComplex.finrank, Nat.cast_mul, Nat.cast_two, ← hplaces,
    Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient, P.totient_q₁,
    Nat.cast_mul]
  calc
    _ ≤ 2 * ((x : ℝ) ^ 11 * log (D.b : ℝ) ^ (1 / 5 : ℝ) * log (D.b : ℝ)) := by
      gcongr
      exact towerDeg_le_pow_mul_log_rpow hdyadic hscale hdeep
    _ ≤ _ := by
      have h : log (D.b : ℝ) ^ (1 / 5 : ℝ) ≤ log (D.b : ℝ) :=
        rpow_le_self_of_one_le (by linarith) (by norm_num)
      rw [sq, mul_assoc ((x : ℝ) ^ 11), mul_assoc 2]
      gcongr

private theorem log_auxiliaryModulus_le : log ((D.p₀ : ℝ) * D.p₁) ≤ 22 * log (D.b : ℝ) := by
  have h₀ : (D.p₀ : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast D.p₀_mem.2
  have h₁ : (D.p₁ : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast D.p₁_mem.2
  calc
    _ ≤ log ((D.b : ℝ) ^ 11 * (D.b : ℝ) ^ 11) :=
      log_le_log (by exact_mod_cast Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos)
        (mul_le_mul h₀ h₁ (by positivity) (by positivity))
    _ = 22 * log (D.b : ℝ) := by rw [← pow_add, log_pow]; norm_num

/-- The log order of the auxiliary reduction group is at most `x^32` in ranks through `r * t`,
where `r = 3^e'` is the target rank and `t = 5r` is the row step. In rank `r * t` the group
order is the common stabilizer denominator used in congruence bounds. -/
theorem log_natCard_auxiliaryReduction_le_cutoff_pow {n : ℕ}
    (hn : n ≤ 5 * ((3 : ℕ) ^ D.e') ^ 2) :
    log (Nat.card ((w : D.auxiliaryPrimePlaces) → GL (Fin n) (𝓞 E ⧸ w.val.asIdeal))) ≤
      (x : ℝ) ^ 32 := by
  let L := log (D.b : ℝ)
  have hL : 64 ≤ L := D.sixty_four_le_log_b
  have hr : ((3 : ℕ) ^ D.e' : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hn' : (n : ℝ) ≤ 45 * (x : ℝ) ^ 10 := calc
    (n : ℝ) ≤ 5 * ((3 : ℕ) ^ D.e' : ℝ) ^ 2 := by exact_mod_cast hn
    _ ≤ 5 * (3 * (x : ℝ) ^ 5) ^ 2 := by gcongr
    _ = _ := by ring
  have hlog : 0 ≤ log ((D.p₀ : ℝ) * D.p₁) := by rw [← Nat.cast_mul]; exact log_natCast_nonneg _
  have hbudget : 89100 * L ^ 3 ≤ x := calc
    _ ≤ L ^ 3 * L ^ 3 := by
      have h : (89100 : ℝ) ≤ L ^ 3 := (by norm_num : (89100 : ℝ) ≤ 64 ^ 3).trans (by gcongr)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = L ^ 6 := by ring
    _ ≤ L ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ x := D.log_b_pow_le
  calc
    _ ≤ (n : ℝ) ^ 2 * (finrank ℚ E * log ((D.p₀ : ℝ) * D.p₁)) :=
      D.log_natCard_auxiliaryReduction_le n
    _ ≤ (45 * (x : ℝ) ^ 10) ^ 2 * ((2 * (x : ℝ) ^ 11 * L ^ 2) * (22 * L)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hn' 2)
        (mul_le_mul D.hostDegree_le D.log_auxiliaryModulus_le hlog (by positivity))
        (mul_nonneg (by positivity) hlog) (by positivity)
    _ = (x : ℝ) ^ 31 * (89100 * L ^ 3) := by ring
    _ ≤ (x : ℝ) ^ 31 * x := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end TauCeti.OneSidedBound.AdmissibleData
