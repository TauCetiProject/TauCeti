/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Direction.PredictedDivisibility.Basic
import TauCeti.NumberTheory.ThetaLift.Direction.FiniteValuation

/-!
# Predicted divisibility for height-one columns at a single place

Put `m` columns in the distinguished height-one block `none` at `t`, with all other counts zero.
Each exponent in `partnerExponents d p` fixing `t` deducts `v(π_p) m / p^e` from `m γ_p`.
The exponent zero occurs precisely when `p = d`.

If zero moves `t` when `p = d`, the prediction is `m γ_p` when every positive partner exponent
moves `t`, and zero when every such exponent fixes it. For residue labels with `p ≠ d` and
`p ≡ -1` modulo `q`, the signed partner `-p^e t` gives zero. The unsigned partner `p^e t`
gives `m γ_p` when `-t ≠ t`.

For the source of `predictedDivisibility_def` and its deduction formula
`mul_tsum_directionDeduction`, see
`TauCeti.NumberTheory.ThetaLift.Direction.PredictedDivisibility.Basic`.
For the series evaluation `hasSum_div_pow_positivePartnerExponents`, see
`TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime`.
-/

public section

open Finset

namespace TauCeti

open ComplexMultiplication

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
  {d p : ℕ} [Fact d.Prime] (height : ι → ℕ) (t : τ) (m : ℕ) (partner : ℕ → τ → τ)

/-- For `m` columns in block `none` at `t` and zero counts elsewhere, the prediction is `m γ_p`
less the weighted deductions at the fixing exponents, including zero when `p = d`. -/
theorem predictedDivisibility_single_none :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)) partner =
      m * gammaPrime d p - piPrimeValuation d p * ∑' e : partnerExponents d p,
        if partner e t = t then (m : ℝ) / p ^ (e : ℕ) else 0 := by
  let a : τ → Option ι → ℕ := Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)
  have hB : ∑ s, (directionBoxCount height (a s) : ℝ) = m := by
    rw [sum_eq_single t]
    · simp [a, directionBoxCount_def]
    · intro s _ hs
      simp [a, hs, directionBoxCount_def]
    · simp
  have hD := mul_tsum_directionDeduction d p height a partner
  rw [hB, ← _root_.tsum_subtype, mul_comm (gammaPrime d p)] at hD
  suffices hsum : (∑' e : partnerExponents d p, directionDeduction p height a partner
      (fun _ ↦ false) e) = ∑' e : partnerExponents d p,
        if partner e t = t then (m : ℝ) / p ^ (e : ℕ) else 0 by
    rw [← hsum]
    simp only [a] at hD ⊢
    linarith only [hD]
  refine tsum_congr fun e ↦ ?_
  rw [directionDeduction_def, sum_eq_single t]
  · rw [directionDeductionCost_div]
    by_cases h : partner e t = t
    · simpa [a, h] using
        div_nat_le_self_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (p ^ (e : ℕ))
    · have hm : 0 ≤ (m : ℝ) / p ^ (e : ℕ) := by positivity
      simpa [a, h] using hm
  · intro s _ hs
    by_cases h : partner e s = t <;> simp [a, hs, h, directionDeductionCost_def]
  · simp

omit [Fintype τ] in
private theorem tsum_fixing_partnerExponents (h₀ : p = d → partner 0 t ≠ t) :
    (∑' e : partnerExponents d p, if partner e t = t then (m : ℝ) / p ^ (e : ℕ) else 0) =
      ∑' e : positivePartnerExponents d p,
        if partner e t = t then (m : ℝ) / p ^ (e : ℕ) else 0 := by
  let f (e : ℕ) := if partner e t = t then (m : ℝ) / p ^ e else 0
  have hzero : ∀ e ∈ partnerExponents d p ∩ {0}, f e = 0 := by
    rintro e ⟨he, rfl⟩
    simp [f, h₀ (by simpa using he)]
  have hset : partnerExponents d p \ (partnerExponents d p ∩ {0}) =
      positivePartnerExponents d p := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff,
      mem_positivePartnerExponents_iff, Nat.pos_iff_ne_zero]
    tauto
  exact (tsum_setElem_eq_tsum_setElem_sdiff _ _ hzero).trans (by rw [hset])

/-- If no positive partner exponent fixes `t`, and zero moves it in the ramified case, each of
the `m` columns in block `none` at `t` contributes `γ_p` when all other counts vanish. -/
theorem predictedDivisibility_single_none_eq_mul_gammaPrime_of_forall_ne
    (h₀ : p = d → partner 0 t ≠ t)
    (h : ∀ e ∈ positivePartnerExponents d p, partner e t ≠ t) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)) partner =
      m * gammaPrime d p := by
  rw [predictedDivisibility_single_none, tsum_fixing_partnerExponents t m partner h₀]
  simp [fun e : positivePartnerExponents d p ↦ h e e.property]

/-- If every positive partner exponent fixes `t`, and zero moves it in the ramified case, the
prediction for `m` columns in block `none` at `t` and zero counts elsewhere vanishes. -/
theorem predictedDivisibility_single_none_eq_zero_of_forall_eq
    (h₀ : p = d → partner 0 t ≠ t)
    (h : ∀ e ∈ positivePartnerExponents d p, partner e t = t) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)) partner = 0 := by
  rw [predictedDivisibility_single_none, tsum_fixing_partnerExponents t m partner h₀, sub_eq_zero,
    tsum_congr fun e : positivePartnerExponents d p ↦ ite_eq_left (h e e.property),
    (hasSum_div_pow_positivePartnerExponents (m : ℝ)).tsum_eq,
    mul_div_cancel₀ _ piPrimeValuation_pos.ne']

section Labels

variable {q : ℕ}

private theorem pow_eq_neg_one_of_mem_positivePartnerExponents (hpd : p ≠ d)
    (hq : (p : ZMod q) = -1) {e : ℕ} (he : e ∈ positivePartnerExponents d p) :
    (p : ZMod q) ^ e = -1 := by
  have he' := (mem_positivePartnerExponents_iff.mp he).1
  obtain ⟨_, hodd⟩ := (mem_partnerExponents_iff.mp he').resolve_left hpd
  rw [hq, hodd.neg_one_pow]

variable [NeZero q] (t : ZMod q)

/-- At `p ≠ d` with `p ≡ -1` modulo `q`, the signed partner fixes the occupied label at every
positive partner exponent. The prediction for `m` columns in block `none` at `t` alone is zero. -/
theorem predictedDivisibility_single_none_neg_pow_mul_eq_zero (hpd : p ≠ d)
    (hq : (p : ZMod q) = -1) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0))
      (fun e u ↦ -(p : ZMod q) ^ e * u) = 0 := by
  apply predictedDivisibility_single_none_eq_zero_of_forall_eq _ _ _ _ (fun h ↦ (hpd h).elim)
  intro e he
  simp [pow_eq_neg_one_of_mem_positivePartnerExponents hpd hq he]

/-- At `p ≠ d` with `p ≡ -1` modulo `q`, the unsigned partner moves `t` when `-t ≠ t`.
The prediction for `m` columns in block `none` at `t` alone is then `m γ_p`. -/
theorem predictedDivisibility_single_none_pow_mul_eq_mul_gammaPrime (hpd : p ≠ d)
    (hq : (p : ZMod q) = -1) (ht : -t ≠ t) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0))
      (fun e u ↦ (p : ZMod q) ^ e * u) = m * gammaPrime d p := by
  apply predictedDivisibility_single_none_eq_mul_gammaPrime_of_forall_ne _ _ _ _
    (fun h ↦ (hpd h).elim)
  intro e he
  simpa [pow_eq_neg_one_of_mem_positivePartnerExponents hpd hq he] using ht

end Labels

end TauCeti
