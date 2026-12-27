/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.LiftBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.ClassCount
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NegligibleNumbers
public import TauCeti.NumberTheory.ThetaLift.Clearing.Bound
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Size
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.OddClassBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.ThetaLift.Clearing.Budget

/-!
# The budget of the clearing bounds for admissible data

For admissible data `D` with host field `E`, chain length `m = 2 ^ D.e`, target rank
`r = 3 ^ D.e'`, source rank `k = r + 1 - m`, spacing parameter `t = 5 r` and half-gap `h = r ^ 8`,
this file instantiates the primewise clearing constants of `TauCeti.ThetaLift.ClearingParameters`
using the auxiliary reduction group order `D.chosenGroupOrder` and any odd-class bound `o`
satisfying the cyclotomic size estimate `o ≤ 2 ^ (4 * (d * q₁ + t + 3) ^ 27) * h_E`.

It proves:

* the `log p`-weighted sum of the local defect bounds is at most
  `4 · 10⁶ · e¹⁸⁰ · f · (m / k) · b · log b` (`AdmissibleData.sum_localDefectBound_mul_log_le`);
* the prime multiplicities of `o`, the twist allowance, the denominator error, and the prime
  multiplicities of the `U(1)` class count at any level containing the principal congruence
  subgroup of level `(D.auxiliaryLevelFactor * D.πN)` are negligible with exponents `2000`, `999`,
  `4000` and `30` (`AdmissibleData.isNegligible_oddClass_factorization`,
  `AdmissibleData.isNegligible_twistAllowance`, `AdmissibleData.isNegligible_denominatorError`,
  `AdmissibleData.isNegligible_factorization_natCard_doubleCosetQuotient`);
* the `log p`-weighted sum of the clearing bounds and the `U(1)` class-count multiplicities over
  any finite set of natural numbers is at most `D.denominatorBudget`
  (`AdmissibleData.sum_clearingBound_add_factorization_mul_log_le_denominatorBudget`, and
  `AdmissibleData.sum_clearingBound_add_factorization_chosenLevel_mul_log_le_denominatorBudget`
  at the chosen level `(D.auxiliaryLevelFactor)`).

## Provenance

Adapted from `New.Selmer.sum_localDefectBound_mul_log_le`,
`New.Selmer.isNegligible_padicValNat_oddClassBound`, `New.Selmer.isNegligible_twistError`,
`New.Selmer.isNegligible_denominatorError`, `New.Selmer.isNegligible_padicValNat_card_stdClasses`,
and `New.Selmer.sum_clearingBound_add_padicValNat_le` in
`grh/src/New/Congruences/FitTwistsExist.lean`, and `New.Data.chosenGroupOrder` in
`grh/src/New/UpperBound/Objects/LiftChains.lean`, of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1) (commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the odd-class bound `o` is supplied explicitly
with its size estimate, and the prime-weighted sums hold over any finite set of natural numbers
using `Nat.factorization`.
-/

public noncomputable section

open Finset NumberField Real TauCeti.ThetaLift
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- The product, over the chosen auxiliary places of `D`, of the orders of `GL (r * t)` over the
residue fields, where `r = 3 ^ D.e'` and `t = 5 * r`. -/
def chosenGroupOrder : ℕ :=
  Nat.card ((w : D.auxiliaryPrimePlaces) →
    GL (Fin (3 ^ D.e' * (5 * 3 ^ D.e'))) (𝓞 E ⧸ w.val.asIdeal))

/-- The definition of the auxiliary reduction group order. -/
theorem chosenGroupOrder_def :
    D.chosenGroupOrder =
      Nat.card ((w : D.auxiliaryPrimePlaces) →
        GL (Fin (3 ^ D.e' * (5 * 3 ^ D.e'))) (𝓞 E ⧸ w.val.asIdeal)) :=
  (rfl)

/-- The logarithm of the auxiliary reduction group order is at most `x ^ 32`. -/
theorem log_chosenGroupOrder_le : log (D.chosenGroupOrder : ℝ) ≤ (x : ℝ) ^ 32 := by
  rw [chosenGroupOrder_def]
  exact D.log_natCard_auxiliaryReduction_le_cutoff_pow (by ring_nf; exact le_rfl)

/-- The clearing parameters of admissible data `D` with odd-class bound `o`. -/
def clearingParameters (o : ℕ) : ClearingParameters where
  f := Fintype.card (InfinitePlace E)
  m := 2 ^ D.e
  k := 3 ^ D.e' + 1 - 2 ^ D.e
  M := D.p₀ * D.p₁
  h := (3 ^ D.e') ^ 8
  b := D.b
  r := 3 ^ D.e'
  t := 5 * 3 ^ D.e'
  oddClass := o
  groupOrder := D.chosenGroupOrder

/-- The place count of `D.clearingParameters o` is the number of infinite places of the host. -/
@[simp] theorem clearingParameters_f (o : ℕ) :
    (D.clearingParameters o).f = Fintype.card (InfinitePlace E) := (rfl)

/-- The chain length of `D.clearingParameters o` is `2 ^ D.e`. -/
@[simp] theorem clearingParameters_m (o : ℕ) :
    (D.clearingParameters o).m = 2 ^ D.e := (rfl)

/-- The source rank of `D.clearingParameters o` is `3 ^ D.e' + 1 - 2 ^ D.e`. -/
@[simp] theorem clearingParameters_k (o : ℕ) :
    (D.clearingParameters o).k = 3 ^ D.e' + 1 - 2 ^ D.e := (rfl)

/-- The auxiliary level of `D.clearingParameters o` is `D.p₀ * D.p₁`. -/
@[simp] theorem clearingParameters_M (o : ℕ) :
    (D.clearingParameters o).M = D.p₀ * D.p₁ := (rfl)

/-- The half-gap of `D.clearingParameters o` is `(3 ^ D.e') ^ 8`. -/
@[simp] theorem clearingParameters_h (o : ℕ) :
    (D.clearingParameters o).h = (3 ^ D.e') ^ 8 := (rfl)

/-- The large weight of `D.clearingParameters o` is `D.b`. -/
@[simp] theorem clearingParameters_b (o : ℕ) :
    (D.clearingParameters o).b = D.b := (rfl)

/-- The target rank of `D.clearingParameters o` is `3 ^ D.e'`. -/
@[simp] theorem clearingParameters_r (o : ℕ) :
    (D.clearingParameters o).r = 3 ^ D.e' := (rfl)

/-- The spacing parameter of `D.clearingParameters o` is `5 * 3 ^ D.e'`. -/
@[simp] theorem clearingParameters_t (o : ℕ) :
    (D.clearingParameters o).t = 5 * 3 ^ D.e' := (rfl)

/-- The odd-class bound of `D.clearingParameters o` is `o`. -/
@[simp] theorem clearingParameters_oddClass (o : ℕ) :
    (D.clearingParameters o).oddClass = o := (rfl)

/-- The reduction group order of `D.clearingParameters o` is `D.chosenGroupOrder`. -/
@[simp] theorem clearingParameters_groupOrder (o : ℕ) :
    (D.clearingParameters o).groupOrder = D.chosenGroupOrder := (rfl)

include D in
private theorem two_le_cutoff : 2 ≤ x :=
  le_trans (by decide : 2 ≤ 3 ^ 8) D.three_pow_eight_le_cutoff

private theorem halfGap_pow_six_le_b : ((3 ^ D.e') ^ 8) ^ 6 ≤ D.b := by
  have hx : 3 ≤ x := le_trans (by decide : 3 ≤ 3 ^ 8) D.three_pow_eight_le_cutoff
  have hr : 3 ^ D.e' ≤ x ^ 6 := by
    calc 3 ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
      _ ≤ x * x ^ 5 := Nat.mul_le_mul_right _ hx
      _ = x ^ 6 := by ring
  calc ((3 ^ D.e') ^ 8) ^ 6 = (3 ^ D.e') ^ 48 := by ring
    _ ≤ (x ^ 6) ^ 48 := Nat.pow_le_pow_left hr 48
    _ = x ^ 288 := by ring
    _ ≤ D.b := D.pow_x_le_b (by decide)

/-- **The local defect budget for admissible data.** Over any finite set `S` of natural numbers,
the `log p`-weighted sum of the local defect bounds of `D` is at most
`4 · 10⁶ · e¹⁸⁰ · f · (m / k) · b · log b`. -/
theorem sum_localDefectBound_mul_log_le (S : Finset ℕ) :
    ∑ p ∈ S, localDefectBound (Fintype.card (InfinitePlace E)) (2 ^ D.e)
        (3 ^ D.e' + 1 - 2 ^ D.e) (D.p₀ * D.p₁) ((3 ^ D.e') ^ 8) D.b p * log p ≤
      4 * 10 ^ 6 * exp 180 * Fintype.card (InfinitePlace E) *
        (((2 ^ D.e : ℕ) : ℝ) / (3 ^ D.e' + 1 - 2 ^ D.e : ℕ)) * D.b * log D.b := by
  have hb : 2 ≤ D.b :=
    D.two_le_cutoff.trans (D.x_le_x₁_and_x₁_le_b.1.trans D.x_le_x₁_and_x₁_le_b.2)
  have hM : D.p₀ * D.p₁ ≤ D.b ^ 22 := by
    calc D.p₀ * D.p₁ ≤ D.b ^ 11 * D.b ^ 11 := Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
      _ = D.b ^ 22 := by ring
  exact ThetaLift.sum_localDefectBound_mul_log_le S hb D.halfGap_pow_six_le_b hM

private theorem sum_oddClass_factorization_mul_log_le {o : ℕ}
    (ho : o ≤ 2 ^ (4 * (P.d * P.q₁ (22 * D.e) + 5 * 3 ^ D.e' + 3) ^ 27) *
      NumberField.classNumber E) (S : Finset ℕ) :
    ∑ p ∈ S, (o.factorization p : ℝ) * log p ≤ (x : ℝ) ^ 2000 := by
  classical
  have hx : (2 : ℝ) ≤ x := by exact_mod_cast D.two_le_cutoff
  have hN : ((P.d * P.q₁ (22 * D.e) : ℕ) : ℝ) ≤ (x : ℝ) ^ 13 := by
    push_cast
    exact D.d_mul_q₁_le_pow_twelve.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have ht : ((5 * 3 ^ D.e' : ℕ) : ℝ) ≤ 15 * (x : ℝ) ^ 5 := by
    have hr : ((3 ^ D.e' : ℕ) : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
    push_cast at hr ⊢
    linarith
  let f : {p : ℕ // p ∈ S.filter Nat.Prime} ↪ Nat.Primes :=
    ⟨fun q ↦ ⟨q.val, (Finset.mem_filter.mp q.property).2⟩, fun _ _ h ↦
      Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩
  let Sp : Finset Nat.Primes := (S.filter Nat.Prime).attach.map f
  have hsum : ∑ p ∈ S, (o.factorization p : ℝ) * log p =
      ∑ p ∈ Sp, (padicValNat p.val o : ℝ) * log p.val := by
    rw [← Finset.sum_filter_of_ne (p := Nat.Prime) fun p _ hp ↦ by
      by_contra hnot
      exact hp (by simp [Nat.factorization_eq_zero_of_not_prime o hnot])]
    rw [Finset.sum_map, ← Finset.sum_attach (S.filter Nat.Prime)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : q.val.Prime := (Finset.mem_filter.mp q.property).2
    have hfq : (f q : ℕ) = q.val := rfl
    rw [hfq, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hq]
  rw [hsum]
  exact sum_padicValNat_oddClassBound_mul_log_le hx hN ht D.log_classNumber_hostField_le ho

/-- Any odd-class bound `o` satisfying the cyclotomic size estimate has prime multiplicities
negligible with exponent `2000` against `x`. -/
theorem isNegligible_oddClass_factorization {o : ℕ}
    (ho : o ≤ 2 ^ (4 * (P.d * P.q₁ (22 * D.e) + 5 * 3 ^ D.e' + 3) ^ 27) *
      NumberField.classNumber E) :
    IsNegligible x 2000 (fun ℓ ↦ (o.factorization ℓ : ℝ)) where
  nonneg _ _ := Nat.cast_nonneg _
  sum_mul_log_le T _ := D.sum_oddClass_factorization_mul_log_le ho T

/-- The twist allowance of admissible data `D` is negligible with exponent `999` against `x`. -/
theorem isNegligible_twistAllowance :
    IsNegligible x 999 (fun ℓ ↦
      twistAllowance (Fintype.card (InfinitePlace E)) (3 ^ D.e') D.chosenGroupOrder ℓ) where
  nonneg ℓ _ := (twistAllowance_pos _ _ _ ℓ).le
  sum_mul_log_le T _ :=
    ThetaLift.sum_twistAllowance_mul_log_le_pow D.two_le_cutoff
      (by exact_mod_cast D.host_place_count_le) D.rank_mem.2 D.log_chosenGroupOrder_le T

/-- The denominator error of admissible data `D` with an odd-class bound `o` satisfying the
cyclotomic size estimate is negligible with exponent `4000` against `x`. -/
theorem isNegligible_denominatorError {o : ℕ}
    (ho : o ≤ 2 ^ (4 * (P.d * P.q₁ (22 * D.e) + 5 * 3 ^ D.e' + 3) ^ 27) *
      NumberField.classNumber E) :
    IsNegligible x 4000 (fun ℓ ↦
      (denominatorError (Fintype.card (InfinitePlace E)) (5 * 3 ^ D.e') ((3 ^ D.e') ^ 8)
        o D.chosenGroupOrder ℓ : ℝ)) where
  nonneg _ _ := Nat.cast_nonneg _
  sum_mul_log_le T _ :=
    ThetaLift.sum_denominatorError_mul_log_le T (by exact_mod_cast D.two_le_cutoff)
      D.host_place_count_le (by exact_mod_cast D.rank_mem.2)
      (D.sum_oddClass_factorization_mul_log_le ho T)
      ((D.chosenGroupOrder.sum_factorization_mul_log_le_log T).trans D.log_chosenGroupOrder_le)

private theorem sum_factorization_natCard_doubleCosetQuotient_mul_log_le
    {K : Subgroup (finiteAdelicUnitaryGroup E Unit)}
    (hK : principalUnitaryLevel E Unit (Ideal.span {D.auxiliaryLevelFactor * D.πN}) ≤ K)
    (S : Finset ℕ) :
    ∑ p ∈ S, ((Nat.card (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E Unit)) K)).factorization p : ℝ) * log p ≤ (x : ℝ) ^ 30 := by
  have hn : Fintype.card Unit ≤
      2 * (3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e * (5 * 3 ^ D.e' + 1)) := by
    have hk := D.three_pow_add_one_sub_two_pow_pos
    simp only [Fintype.card_unit]
    omega
  obtain ⟨hfin, hcard⟩ :=
    D.finite_and_natCard_doubleCosetQuotient_standard_le_exp_of_principalUnitaryLevel_le hn hK
  have : Finite (DoubleCoset.Quotient
    ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E Unit)) K) := hfin
  have hpos : (0 : ℝ) < Nat.card (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E Unit)) K) :=
    Nat.cast_pos.mpr Nat.card_pos
  exact (Nat.sum_factorization_mul_log_le_log _ S).trans
    ((log_le_iff_le_exp hpos).mpr hcard)

/-- The prime multiplicities of the `U(1)` class count at any level containing the principal
congruence subgroup of level `(D.auxiliaryLevelFactor * D.πN)` are negligible with exponent `30`
against `x`. -/
theorem isNegligible_factorization_natCard_doubleCosetQuotient
    {K : Subgroup (finiteAdelicUnitaryGroup E Unit)}
    (hK : principalUnitaryLevel E Unit (Ideal.span {D.auxiliaryLevelFactor * D.πN}) ≤ K) :
    IsNegligible x 30 (fun ℓ ↦
      ((Nat.card (DoubleCoset.Quotient
        ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E Unit)) K)).factorization ℓ : ℝ)) where
  nonneg _ _ := Nat.cast_nonneg _
  sum_mul_log_le T _ := D.sum_factorization_natCard_doubleCosetQuotient_mul_log_le hK T

private theorem exp_200_le_log_b : exp 200 ≤ log (D.b : ℝ) := by
  have h64 : (64 : ℝ) ≤ P.constantBound vacuumBound :=
    (le_max_left _ _).trans (P.max_le_constantBound vacuumBound)
  have h200 : (200 : ℝ) ≤ log (log (D.b : ℝ)) := by linarith [D.constant_le]
  have hlog : (0 : ℝ) < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  exact (exp_le_exp.mpr h200).trans_eq (exp_log hlog)

private theorem clearingBound_clearingParameters_eq (o p : ℕ) :
    (D.clearingParameters o).clearingBound p =
      localDefectBound (Fintype.card (InfinitePlace E)) (2 ^ D.e)
        (3 ^ D.e' + 1 - 2 ^ D.e) (D.p₀ * D.p₁) ((3 ^ D.e') ^ 8) D.b p +
        (1 + 10 * ((3 ^ D.e' : ℕ) : ℝ)) *
          twistAllowance (Fintype.card (InfinitePlace E)) (3 ^ D.e') D.chosenGroupOrder p +
        (denominatorError (Fintype.card (InfinitePlace E)) (5 * 3 ^ D.e')
          ((3 ^ D.e') ^ 8) o D.chosenGroupOrder p : ℝ) +
        (D.chosenGroupOrder.factorization p : ℝ) := by
  rw [ClearingParameters.clearingBound_def]
  simp only [clearingParameters_f, clearingParameters_m, clearingParameters_k,
    clearingParameters_M, clearingParameters_h, clearingParameters_b, clearingParameters_r,
    clearingParameters_t, clearingParameters_oddClass, clearingParameters_groupOrder]
  push_cast
  ring

/-- **The clearing bounds fit the denominator budget.** For any odd-class bound `o` satisfying
the cyclotomic size estimate and any level `K` of `U(1)` containing the principal congruence
subgroup of level `(D.auxiliaryLevelFactor * D.πN)`, the `log p`-weighted sum over any finite set
`S` of natural numbers of the clearing bound and the `U(1)` class-count multiplicity is at most
`D.denominatorBudget`. -/
theorem sum_clearingBound_add_factorization_mul_log_le_denominatorBudget {o : ℕ}
    (ho : o ≤ 2 ^ (4 * (P.d * P.q₁ (22 * D.e) + 5 * 3 ^ D.e' + 3) ^ 27) *
      NumberField.classNumber E)
    {K : Subgroup (finiteAdelicUnitaryGroup E Unit)}
    (hK : principalUnitaryLevel E Unit (Ideal.span {D.auxiliaryLevelFactor * D.πN}) ≤ K)
    (S : Finset ℕ) :
    ∑ p ∈ S, ((D.clearingParameters o).clearingBound p * log p +
      ((Nat.card (DoubleCoset.Quotient
        ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E Unit)) K)).factorization p : ℝ) * log p) ≤
      D.denominatorBudget := by
  have hrhs :
      (Fintype.card (InfinitePlace E) : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 3 /
        (((2 ^ D.e : ℕ) : ℝ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ)) = D.denominatorBudget := by
    rw [denominatorBudget_def, errorScale_def, Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))]
  rw [← hrhs]
  simp_rw [D.clearingBound_clearingParameters_eq]
  exact ThetaLift.sum_clearing_cost_mul_log_le S
    (groupCost := fun p ↦ (D.chosenGroupOrder.factorization p : ℝ))
    (classCost := fun p ↦ ((Nat.card (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E Unit)) K)).factorization p : ℝ))
    (defect := localDefectBound (Fintype.card (InfinitePlace E)) (2 ^ D.e)
      (3 ^ D.e' + 1 - 2 ^ D.e) (D.p₀ * D.p₁) ((3 ^ D.e') ^ 8) D.b)
    (allowance := twistAllowance (Fintype.card (InfinitePlace E)) (3 ^ D.e') D.chosenGroupOrder)
    (err := fun p ↦ (denominatorError (Fintype.card (InfinitePlace E)) (5 * 3 ^ D.e')
      ((3 ^ D.e') ^ 8) o D.chosenGroupOrder p : ℝ))
    (hx := by exact_mod_cast D.two_le_cutoff)
    (hb := by exact_mod_cast D.pow_x_le_b (by decide : 4010 ≤ 10 ^ 6))
    (hL := D.exp_200_le_log_b)
    (hf := by exact_mod_cast Fintype.card_pos (α := InfinitePlace E))
    (hm₀ := by positivity)
    (hk₀ := by exact_mod_cast D.three_pow_add_one_sub_two_pow_pos)
    (hm := by exact_mod_cast D.chainLength_sq_mem.2)
    (hkr := by
      have hm : (1 : ℕ) ≤ 2 ^ D.e := Nat.one_le_two_pow
      exact_mod_cast (Nat.sub_le_of_le_add (Nat.add_le_add_left hm (3 ^ D.e'))))
    (hr := by exact_mod_cast D.rank_mem.2)
    (hdefect := D.sum_localDefectBound_mul_log_le S)
    (hallowance := ThetaLift.sum_twistAllowance_mul_log_le_pow D.two_le_cutoff
      (by exact_mod_cast D.host_place_count_le) D.rank_mem.2 D.log_chosenGroupOrder_le S)
    (herr := ThetaLift.sum_denominatorError_mul_log_le S (by exact_mod_cast D.two_le_cutoff)
      D.host_place_count_le (by exact_mod_cast D.rank_mem.2)
      (D.sum_oddClass_factorization_mul_log_le ho S)
      ((D.chosenGroupOrder.sum_factorization_mul_log_le_log S).trans D.log_chosenGroupOrder_le))
    (hGL := (D.chosenGroupOrder.sum_factorization_mul_log_le_log S).trans D.log_chosenGroupOrder_le)
    (hclass := D.sum_factorization_natCard_doubleCosetQuotient_mul_log_le hK S)

/-- **The clearing bounds at the chosen level fit the denominator budget.** Specializes
`sum_clearingBound_add_factorization_mul_log_le_denominatorBudget` to the chosen level
`principalUnitaryLevel E Unit (Ideal.span {D.auxiliaryLevelFactor})`. -/
theorem sum_clearingBound_add_factorization_chosenLevel_mul_log_le_denominatorBudget {o : ℕ}
    (ho : o ≤ 2 ^ (4 * (P.d * P.q₁ (22 * D.e) + 5 * 3 ^ D.e' + 3) ^ 27) *
      NumberField.classNumber E)
    (S : Finset ℕ) :
    ∑ p ∈ S, ((D.clearingParameters o).clearingBound p * log p +
      ((Nat.card (DoubleCoset.Quotient
        ((FramedHermitianSpace.standard E Unit).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E Unit))
        (principalUnitaryLevel E Unit (Ideal.span {D.auxiliaryLevelFactor})))).factorization p :
          ℝ) * log p) ≤
      D.denominatorBudget :=
  D.sum_clearingBound_add_factorization_mul_log_le_denominatorBudget ho
    (principalUnitaryLevel_mono E Unit
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _))) S

end TauCeti.OneSidedBound.AdmissibleData
