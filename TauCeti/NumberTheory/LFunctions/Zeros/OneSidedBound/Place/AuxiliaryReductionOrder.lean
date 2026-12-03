/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LogCard
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TowerDegreeBounds
import TauCeti.NumberTheory.ModularForms.ThetaLift.ChosenGroupOrder
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# The order of the auxiliary reduction group

At the auxiliary places, the product of the finite general linear group orders bounds the
orders of class stabilizers that inject into this product. Its logarithm also controls the
cost of scaling a projection by the group order. For these upper bounds the rational ideal
`(p₀p₁)` already bounds the product of the selected residue-field sizes; a precise factorization
of the auxiliary ideal is not needed. For the passage to a product of completions, the chosen
places and their conjugates give exactly the support of the auxiliary modulus. This identifies
the places outside which the reciprocal level is integral. The corresponding integrality step is
`New.Filling.inv_ideleM_mem_integralOff` in
[lsernau/grh-lean, `New/Spanning/Unfolding/Moments.lean`][moments].

The polynomial bound is that of `New.Data.log_chosenGroupOrder_le` in
[lsernau/grh-lean, `grh/src/New/UpperBound/Objects/LiftChains.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
[moments]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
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

/-- The rational auxiliary modulus belongs to the prime ideal at every chosen auxiliary place. -/
theorem natCast_mem_of_mem_auxiliaryPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  rw [← D.auxiliaryFactor_mul]
  exact w.asIdeal.mul_mem_left _ (D.mem_auxiliaryPrimePlaces_iff.mp hw)

/-- The primes of the rational auxiliary modulus are exactly the chosen auxiliary primes
and their conjugates. This identifies the places needed to localize at the auxiliary level. -/
theorem mem_conjClosure_auxiliaryPrimePlaces_iff {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ conjClosure D.auxiliaryPrimePlaces ↔ ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  let z : 𝓞 E := πaux
  have hconj : ringOfIntegersComplexConj E z =
      algebraMap (𝓞 P.baseField) (𝓞 E) D.πM := by
    apply RingOfIntegers.ext
    rw [coe_ringOfIntegersComplexConj]
    simp [z, RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E]
  rw [← D.auxiliaryFactor_mul, Ideal.IsPrime.mul_mem_iff_mem_or_mem w.isPrime, or_comm]
  simp only [conjClosure, Set.mem_union, Set.mem_preimage, Finset.mem_coe,
    D.mem_auxiliaryPrimePlaces_iff]
  exact or_congr_right ((w.mem_asIdeal_conjPlace_iff z).trans (by rw [hconj]))

/-- The diagonal reciprocal of the auxiliary level is integral outside `S` precisely when
`S` contains the chosen places and their conjugates. In particular one can work with just
those completions when admitting this denominator. -/
theorem inv_auxiliaryModulus_mem_sIntegralAdeles_iff {S : Set (HeightOneSpectrum (𝓞 E))} :
    algebraMap E (FiniteAdeleRing (𝓞 E) E) ((D.p₀ * D.p₁ : ℕ) : E)⁻¹ ∈
      FiniteAdeleRing.sIntegralAdeles (𝓞 E) E S ↔ conjClosure D.auxiliaryPrimePlaces ⊆ S := by
  have hM : ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero D.prime_p₀.ne_zero D.prime_p₁.ne_zero
  simpa only [map_natCast, Set.subset_def, Set.mem_ofPred_eq,
    D.mem_conjClosure_auxiliaryPrimePlaces_iff] using
    (FiniteAdeleRing.algebraMap_inv_mem_sIntegralAdeles_iff (K := E) (S := S) hM)

private theorem prod_natCard_auxiliaryResidue_le :
    (∏ w : D.auxiliaryPrimePlaces, Nat.card (𝓞 E ⧸ w.val.asIdeal)) ≤
      (D.p₀ * D.p₁) ^ finrank ℚ E := by
  classical
  let S := D.auxiliaryPrimePlaces
  let I : Ideal (𝓞 E) := span {((D.p₀ * D.p₁ : ℕ) : 𝓞 E)}
  let e : HeightOneSpectrum (𝓞 E) ↪ Ideal (𝓞 E) :=
    ⟨HeightOneSpectrum.asIdeal, HeightOneSpectrum.asIdeal_injective⟩
  have hI : I ≠ ⊥ := by simp [I, D.prime_p₀.ne_zero, D.prime_p₁.ne_zero]
  have hprime : ∀ J ∈ S.map e, Prime J := by
    intro J hJ
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hJ
    exact w.prime
  have hdvd : ∀ J ∈ S.map e, J ∣ I := by
    intro J hJ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hJ
    rw [Ideal.dvd_iff_le, span_singleton_le_iff_mem]
    exact D.natCast_mem_of_mem_auxiliaryPrimePlaces hw
  calc
    _ = ∏ J ∈ S.map e, absNorm J := by
      simp only [Finset.prod_map, ← absNorm_eq_natCard, e, Function.Embedding.coeFn_mk]
      exact Finset.prod_attach S (fun w ↦ absNorm w.asIdeal)
    _ ≤ absNorm I := prod_absNorm_le_absNorm hI hprime hdvd
    _ = _ := by
      dsimp only [I]
      rw [absNorm_span_natCast, RingOfIntegers.rank]

/-- Bound the log order of the auxiliary reduction group of any rank `n` by the rational
auxiliary modulus. -/
theorem log_natCard_auxiliaryReduction_le (n : ℕ) :
    log (Nat.card ((w : D.auxiliaryPrimePlaces) → GL (Fin n) (𝓞 E ⧸ w.val.asIdeal))) ≤
      (n : ℝ) ^ 2 * (finrank ℚ E * log ((D.p₀ : ℝ) * D.p₁)) := by
  classical
  let R (w : D.auxiliaryPrimePlaces) := 𝓞 E ⧸ w.val.asIdeal
  let (w : D.auxiliaryPrimePlaces) : Finite (R w) :=
    Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  have hprod : log (∏ w, (Nat.card (R w) : ℝ)) ≤ finrank ℚ E * log ((D.p₀ : ℝ) * D.p₁) := by
    rw [← log_pow, ← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_prod]
    refine log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun w _ ↦ Nat.card_pos (α := R w))) ?_
    exact Nat.cast_le.mpr D.prod_natCard_auxiliaryResidue_le
  simpa only [Nat.card_fin] using
    (log_natCard_pi_GL_le (n := Fin n) R).trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))

private theorem twiceTowerDeg_le :
    ((2 * towerDeg (22 * D.e) : ℕ) : ℝ) ≤ (x : ℝ) ^ 11 * log (D.b : ℝ) := by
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
  -- Count the quadratic base in the tower bound: the logarithmic exponent leaves room for two.
  have hsqrt : 2 ≤ √(log (D.b : ℝ)) := le_sqrt_of_sq_le (by linarith)
  have hroot : log (D.b : ℝ) ^ (1 / 5 : ℝ) ≤ √(log (D.b : ℝ)) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog : 2 * log (D.b : ℝ) ^ (1 / 5 : ℝ) ≤ log (D.b : ℝ) := calc
    _ ≤ √(log (D.b : ℝ)) * √(log (D.b : ℝ)) :=
      mul_le_mul hsqrt hroot (by positivity) (sqrt_nonneg _)
    _ = _ := by rw [← sq, sq_sqrt (by linarith)]
  push_cast
  calc
    _ ≤ 2 * ((x : ℝ) ^ 11 * log (D.b : ℝ) ^ (1 / 5 : ℝ)) := by
      gcongr
      exact towerDeg_le_pow_mul_log_rpow hdyadic hscale hdeep
    _ = (x : ℝ) ^ 11 * (2 * log (D.b : ℝ) ^ (1 / 5 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

private theorem log_auxiliaryModulus_le :
    log ((D.p₀ * D.p₁ : ℕ) : ℝ) ≤ 22 * log (D.b : ℝ) := by
  rw [Nat.cast_mul]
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
  classical
  let R (w : D.auxiliaryPrimePlaces) := 𝓞 E ⧸ w.val.asIdeal
  let (w : D.auxiliaryPrimePlaces) : Finite (R w) :=
    Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  let r := (3 : ℕ) ^ D.e'
  let T := 2 * towerDeg (22 * D.e)
  have hL : (2 : ℝ) ≤ log (D.b : ℝ) := (by norm_num : (2 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
  have hr : (r : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hϕ : (P.q₀.totient : ℝ) ≤ log (D.b : ℝ) :=
    (P.totient_le_constantBound C).trans (P.constantBound_le_log C D.constant_le)
  have hdegree : finrank ℚ E = P.q₀.totient * T := by
    rw [P.finrank_hostField, P.totient_q₁]
    dsimp only [T]
    ac_rfl
  have hres : (∏ w, Nat.card (R w)) ≤ (D.p₀ * D.p₁) ^ (P.q₀.totient * T) :=
    hdegree ▸ D.prod_natCard_auxiliaryResidue_le
  have hn' : n ≤ r * (5 * r) := hn.trans_eq (by dsimp only [r]; ring)
  have hcard := Nat.le_of_dvd Nat.card_pos ((Fin.castLEEmb hn').natCard_pi_GL_dvd R)
  calc
    _ ≤ log (Nat.card (∀ w, GL (Fin (r * (5 * r))) (R w))) :=
      log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hcard)
    _ ≤ _ := ThetaLift.log_natCard_pi_GL_le_pow R hL D.log_b_pow_le hr hϕ
      D.twiceTowerDeg_le D.log_auxiliaryModulus_le hres

end TauCeti.OneSidedBound.AdmissibleData
