/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LogCard
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.ModularForms.ThetaLift.ChosenGroupOrder
import TauCeti.NumberTheory.NumberField.CMField.AbsNorm
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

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

/-- The rational auxiliary modulus belongs to the prime ideal at every chosen auxiliary place. -/
theorem natCast_mem_of_mem_auxiliaryPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  rw [Nat.cast_mul, ← D.auxiliaryLevelFactor_mul]
  exact w.asIdeal.mul_mem_right _ (D.mem_auxiliaryPrimePlaces_iff.mp hw)

/-- The complex conjugate of the auxiliary factor is the stored norm witness `π_M`. -/
@[simp] theorem ringOfIntegersComplexConj_auxiliaryLevelFactor :
    ringOfIntegersComplexConj E D.auxiliaryLevelFactor =
      algebraMap (𝓞 P.baseField) (𝓞 E) D.πM := by
  apply RingOfIntegers.ext
  rw [coe_ringOfIntegersComplexConj, D.coe_auxiliaryLevelFactor, complexConj_algebraMap,
    complexConj_apply_apply]
  simp only [RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) (𝓞 E) E,
    ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E]

/-- No chosen auxiliary place is the conjugate of a chosen auxiliary place: a prime containing
the auxiliary factor and its conjugate `π_M` would contain `p₀ p₁` in its square. -/
theorem conjPlace_notMem_auxiliaryPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : w.conjPlace ∉ D.auxiliaryPrimePlaces := by
  intro hc
  rw [D.mem_auxiliaryPrimePlaces_iff, w.mem_asIdeal_conjPlace_iff,
    D.ringOfIntegersComplexConj_auxiliaryLevelFactor] at hc
  rw [D.mem_auxiliaryPrimePlaces_iff] at hw
  exact D.natCast_mul_notMem_sq_of_auxiliaryLevelFactor_mem hw
    (D.auxiliaryLevelFactor_mul ▸ pow_two w.asIdeal ▸ Ideal.mul_mem_mul hw hc)

/-- The primes of the rational auxiliary modulus are exactly the chosen auxiliary primes
and their conjugates. This identifies the places needed to localize at the auxiliary level. -/
theorem mem_conjClosure_auxiliaryPrimePlaces_iff {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ conjClosure D.auxiliaryPrimePlaces ↔ ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  have hconj := D.ringOfIntegersComplexConj_auxiliaryLevelFactor
  rw [Nat.cast_mul, ← D.auxiliaryLevelFactor_mul,
    Ideal.IsPrime.mul_mem_iff_mem_or_mem w.isPrime]
  simp only [conjClosure, Set.mem_union, Set.mem_preimage, Finset.mem_coe,
    D.mem_auxiliaryPrimePlaces_iff]
  exact or_congr_right ((w.mem_asIdeal_conjPlace_iff _).trans (by rw [hconj]))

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

/-- The product of the cardinalities of the completed residue fields at the chosen auxiliary
places is `(p₀ * p₁) ^ f`, where `f` is the number of infinite places of the host field: the
chosen places are the squarefree prime factors of `D.auxiliaryLevelFactor`, whose norm is
`(p₀ * p₁) ^ f`. -/
theorem prod_natCard_auxiliaryResidueField_eq :
    (∏ w : D.auxiliaryPrimePlaces,
      Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))) =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
  have hnorm : absNorm (span {D.auxiliaryLevelFactor}) =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
    refine TauCeti.absNorm_span_singleton_of_mul_complexConj_eq_natCast ?_
    have hc : complexConj E (D.auxiliaryLevelFactor : E) =
        (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM : E) := by
      rw [← coe_ringOfIntegersComplexConj, D.ringOfIntegersComplexConj_auxiliaryLevelFactor]
    have h := congrArg ((↑) : 𝓞 E → E) D.auxiliaryLevelFactor_mul
    push_cast at h ⊢
    rw [hc, h]
  calc
    (∏ w : D.auxiliaryPrimePlaces,
        Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)))
      = ∏ w : D.auxiliaryPrimePlaces, absNorm w.val.asIdeal :=
        Finset.prod_congr rfl fun w _ ↦ w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm
    _ = ∏ w ∈ D.auxiliaryPrimePlaces, absNorm w.asIdeal :=
        Finset.prod_coe_sort D.auxiliaryPrimePlaces (fun w ↦ absNorm w.asIdeal)
    _ = absNorm (∏ w ∈ D.auxiliaryPrimePlaces, w.asIdeal) := (map_prod absNorm _ _).symm
    _ = absNorm (span {D.auxiliaryLevelFactor}) := by
        rw [D.prod_asIdeal_eq_span_auxiliaryLevelFactor fun _ ↦ D.mem_auxiliaryPrimePlaces_iff]
    _ = (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := hnorm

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
      exact D.towerDeg_le_pow_mul_log_rpow
    _ = (x : ℝ) ^ 11 * (2 * log (D.b : ℝ) ^ (1 / 5 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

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
    (P.totient_le_constantBound C).trans D.constantBound_le_log_b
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
