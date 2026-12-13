/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
public import TauCeti.NumberTheory.ThetaLift.Direction.Congruences
import TauCeti.NumberTheory.ThetaLift.Direction.FiniteValuation

/-!
# The predicted divisibility of theta jets

A diagram assigns to each place `t` the numbers `a t h` of columns in the blocks `h : Option ι`:
`a t none` columns of height one and `a t (some i)` columns of height `height i`. A partner rule
`partner e t` pairs the place `t` with a place at each exponent `e`, and `mark` marks some places.

* `TauCeti.directionBoxCount height (a t)`: the number of boxes at `t`.
* `TauCeti.eraseMarkedColumns mark a`: the diagram without its block `none` (its distinguished
  height-one columns) at the marked places.
* `TauCeti.directionDeduction p height a partner mark e`: the sum over the places `t` of the
  congruence cost `directionDeductionCost` of `t` and `partner e t`, divided by `p ^ e`.
* `TauCeti.predictedDivisibility d p height a partner`: the predicted divisibility `D_p` at a prime
  `p` for `ℚ(√-d)`, a sum over the positive partner exponents `e ∈ I_p` of per-place positive
  parts, less half the deduction at `e = 0` when `p = d`.

The main results are `TauCeti.mul_tsum_directionDeduction`, which says that `D_p` is `γ_p` per box
less `v(π_p)` times the sum of the unmarked deductions over `e ∈ I_p°`, and
`TauCeti.mul_sum_directionDeduction_le`, which bounds `v(π_p)` times a finite sum of marked
deductions by the same expression for the diagram with the block `none` erased at the marked
places.

## References

The definitions and results are ported from `New.heightOneColumns`, `New.lowColumnCount`,
`New.lowBoxCount`, `New.eraseHeightOne`, `New.predictedDivisibility`, `New.deductionAt`,
`New.deductionTerm_eraseHeightOne`, `New.boxes_eq_sum`, `New.summable_deductionAt`,
`New.mul_tsum_deductionAt` and `New.mul_sum_deductionTerm_le` in
`src/New/Derivatives/Divisibility/Count.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean.
-/

public section

open Finset

namespace TauCeti

open ComplexMultiplication

variable {ι τ : Type*}

section

variable [Fintype ι]

/-- The number of boxes of a diagram at one place: `a none` columns of height one, and
`a (some i)` columns of height `height i`. -/
def directionBoxCount (height : ι → ℕ) (a : Option ι → ℕ) : ℕ :=
  a none + ∑ i, a (some i) * height i

/-- The box count is `a none` plus `height i` boxes for each column in the block `some i`. -/
theorem directionBoxCount_def (height : ι → ℕ) (a : Option ι → ℕ) :
    directionBoxCount height a = a none + ∑ i, a (some i) * height i := (rfl)

end

/-- The diagram `a` without its height-one columns (the block `none`) at the places marked by
`mark`. -/
def eraseMarkedColumns (mark : τ → Bool) (a : τ → Option ι → ℕ) (t : τ) (h : Option ι) : ℕ :=
  h.elim (if mark t then 0 else a t none) (fun i ↦ a t (some i))

/-- Erasing keeps the ordinary blocks and empties the block `none` at marked places. -/
theorem eraseMarkedColumns_def (mark : τ → Bool) (a : τ → Option ι → ℕ) (t : τ) (h : Option ι) :
    eraseMarkedColumns mark a t h =
      h.elim (if mark t then 0 else a t none) (fun i ↦ a t (some i)) := (rfl)

/-- Erasing empties the block `none` at marked places and keeps it elsewhere. -/
@[simp] theorem eraseMarkedColumns_none (mark : τ → Bool) (a : τ → Option ι → ℕ) (t : τ) :
    eraseMarkedColumns mark a t none = if mark t then 0 else a t none := (rfl)

/-- Erasing keeps the ordinary blocks `some i`. -/
@[simp] theorem eraseMarkedColumns_some (mark : τ → Bool) (a : τ → Option ι → ℕ) (t : τ) (i : ι) :
    eraseMarkedColumns mark a t (some i) = a t (some i) := (rfl)

/-- Without marked places nothing is erased. -/
@[simp] theorem eraseMarkedColumns_false (a : τ → Option ι → ℕ) :
    eraseMarkedColumns (fun _ ↦ false) a = a := by
  ext t h
  cases h <;> simp

/-- The box count of the erased diagram at `t`: the block `none` counts only when `t` is
unmarked, and the ordinary blocks are unchanged. -/
theorem directionBoxCount_eraseMarkedColumns [Fintype ι] (height : ι → ℕ) (mark : τ → Bool)
    (a : τ → Option ι → ℕ) (t : τ) :
    directionBoxCount height (eraseMarkedColumns mark a t) =
      (if mark t then 0 else a t none) + ∑ i, a t (some i) * height i := by
  simp [directionBoxCount_def]

variable [Fintype ι] [Fintype τ]

/-- The deduction at the exponent `e`: the sum over the places `t` of the congruence cost
`directionDeductionCost` between `t` and its partner `partner e t`, for the modulus `p ^ e`,
divided by `p ^ e`. -/
noncomputable def directionDeduction (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) (e : ℕ) : ℝ :=
  ∑ t, (directionDeductionCost height (a t) (a (partner e t)) (p ^ e) (mark t)
    (mark (partner e t)) : ℝ) / (p ^ e : ℕ)

/-- The deduction at `e` is the sum of the place costs divided by `p ^ e`. -/
theorem directionDeduction_def (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) (e : ℕ) :
    directionDeduction p height a partner mark e =
      ∑ t, (directionDeductionCost height (a t) (a (partner e t)) (p ^ e) (mark t)
        (mark (partner e t)) : ℝ) / (p ^ e : ℕ) := (rfl)

/-- The deduction is nonnegative. -/
theorem directionDeduction_nonneg (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) (e : ℕ) :
    0 ≤ directionDeduction p height a partner mark e := by
  rw [directionDeduction_def]
  positivity

/-- Marking places has the same effect on the deduction as erasing their block `none`. -/
theorem directionDeduction_eraseMarkedColumns (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) (e : ℕ) :
    directionDeduction p height (eraseMarkedColumns mark a) partner (fun _ ↦ false) e =
      directionDeduction p height a partner mark e := by
  simp only [directionDeduction_def, directionDeductionCost_eq_unmarked height (a _)]
  -- `eraseMarkedColumns mark a t` is by definition the diagram in
  -- `directionDeductionCost_eq_unmarked`.
  rfl

/-- The deduction at `e` is at most `p⁻ᵉ` times the number of boxes and of columns in the
ordinary (`some`) blocks. -/
theorem directionDeduction_le (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) (e : ℕ) :
    directionDeduction p height a partner mark e ≤
      (∑ t, (directionBoxCount height (a t) + ∑ i, a t (some i) : ℕ)) * ((p : ℝ)⁻¹) ^ e := by
  rw [directionDeduction_def, Nat.cast_sum, Finset.sum_mul]
  refine sum_le_sum fun t _ ↦ ?_
  rw [inv_pow, ← div_eq_mul_inv, ← Nat.cast_pow]
  gcongr
  rw [directionDeductionCost_def, directionBoxCount_def]
  have : (if mark t then 0 else a t none) ≤ a t none := by split <;> simp
  grind

variable (d : ℕ) [Fact d.Prime]

/-- The deductions over the exponents in `I_p° = partnerExponents d p` are summable. -/
theorem summable_indicator_directionDeduction (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) :
    Summable ((partnerExponents d p).indicator (directionDeduction p height a partner mark)) := by
  by_cases hp : 1 < p
  · have hp' : (1 : ℝ) < p := mod_cast hp
    refine (((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp')).mul_left
      _).of_nonneg_of_le (fun e ↦ directionDeduction_nonneg ..)
      (fun e ↦ directionDeduction_le p height a partner mark e)).indicator _
  · convert summable_zero (α := ℝ)
    exact Set.indicator_of_notMem (fun he ↦ hp (one_lt_of_mem_partnerExponents he)) _

/-- The predicted divisibility `D_p` of a diagram at a prime `p` for `ℚ(√-d)`. With `a t none`
columns of height one in the block `none`, `a' t = ∑ i, a t (some i)` columns in the ordinary
(`some`) blocks, `l t = ∑ i, a t (some i) * height i` boxes in the ordinary blocks (leaving out
the `a t none` boxes of the block `none`) at the place `t`, and `t' = partner e t`, the number
`D_p` is
`v(π_p) ∑_{e ∈ I_p} ∑_t ((a t none / p^e - a' t' - a t' none)₊ + (l t / p^e - l t')₊ - a' t / p^e)`
less half the unmarked deduction at `e = 0` when `p = d`. Here `v(π_p) = piPrimeValuation d p` and
`I_p = positivePartnerExponents d p`. -/
noncomputable def predictedDivisibility (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) : ℝ :=
  piPrimeValuation d p * ∑' e : positivePartnerExponents d p, ∑ t,
    ((((a t none : ℝ) / p ^ (e : ℕ) -
        ((∑ i, a (partner e t) (some i) + a (partner e t) none : ℕ) : ℝ))⁺ +
      (((∑ i, a t (some i) * height i : ℕ) : ℝ) / p ^ (e : ℕ) -
        ((∑ i, a (partner e t) (some i) * height i : ℕ) : ℝ))⁺) -
      ((∑ i, a t (some i) : ℕ) : ℝ) / p ^ (e : ℕ)) -
  if p = d then directionDeduction p height a partner (fun _ ↦ false) 0 / 2 else 0

/-- The defining formula of the predicted divisibility. -/
theorem predictedDivisibility_def (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) :
    predictedDivisibility d p height a partner =
      piPrimeValuation d p * ∑' e : positivePartnerExponents d p, ∑ t,
        ((((a t none : ℝ) / p ^ (e : ℕ) -
            ((∑ i, a (partner e t) (some i) + a (partner e t) none : ℕ) : ℝ))⁺ +
          (((∑ i, a t (some i) * height i : ℕ) : ℝ) / p ^ (e : ℕ) -
            ((∑ i, a (partner e t) (some i) * height i : ℕ) : ℝ))⁺) -
          ((∑ i, a t (some i) : ℕ) : ℝ) / p ^ (e : ℕ)) -
      if p = d then directionDeduction p height a partner (fun _ ↦ false) 0 / 2 else 0 := (rfl)

/-- At one exponent, the box credit `B / p ^ e` less the unmarked deduction is the sum over the
places of the two positive parts less the columns in the ordinary (`some`) blocks, divided by
`p ^ e`. -/
theorem sum_directionBoxCount_div_sub_directionDeduction (p : ℕ) (height : ι → ℕ)
    (a : τ → Option ι → ℕ) (partner : ℕ → τ → τ) (e : ℕ) :
    (∑ t, (directionBoxCount height (a t) : ℝ)) / p ^ e -
        directionDeduction p height a partner (fun _ ↦ false) e =
      ∑ t, ((((a t none : ℝ) / p ^ e -
          ((∑ i, a (partner e t) (some i) + a (partner e t) none : ℕ) : ℝ))⁺ +
        (((∑ i, a t (some i) * height i : ℕ) : ℝ) / p ^ e -
          ((∑ i, a (partner e t) (some i) * height i : ℕ) : ℝ))⁺) -
        ((∑ i, a t (some i) : ℕ) : ℝ) / p ^ e) := by
  have h_posPart (u u' : ℝ) : (u - u')⁺ = u - min u u' := by
    rw [posPart_def, ← max_sub_sub_left, sub_self, max_comm]
  rw [directionDeduction_def, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  have h_div := directionDeductionCost_div (F := ℝ) height (a t) (a (partner e t)) (p ^ e)
    false false
  rw [Nat.cast_pow] at h_div ⊢
  rw [h_div]
  simp only [directionBoxCount_def, Bool.false_eq_true, ite_false, h_posPart, Nat.cast_add,
    Nat.cast_sum, Nat.cast_mul, add_div, sum_div]
  ring

/-- The predicted divisibility is `γ_p = gammaPrime d p` per box less `v(π_p)` times the sum of
the unmarked deductions over the exponents in `I_p° = partnerExponents d p`. -/
theorem mul_tsum_directionDeduction (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) :
    piPrimeValuation d p * ∑' e : ℕ, (partnerExponents d p).indicator
        (directionDeduction p height a partner fun _ ↦ false) e =
      gammaPrime d p * ∑ t, (directionBoxCount height (a t) : ℝ) -
        predictedDivisibility d p height a partner := by
  rw [predictedDivisibility_def, tsum_congr fun e : positivePartnerExponents d p ↦
    (sum_directionBoxCount_div_sub_directionDeduction p height a partner e).symm]
  set D := directionDeduction p height a partner fun _ ↦ false
  set B := ∑ t, (directionBoxCount height (a t) : ℝ)
  have hD := summable_indicator_directionDeduction d p height a partner fun _ ↦ false
  -- Split off the exponent `0`, which lies in `I_p°` exactly when `p = d`.
  have h_split : (partnerExponents d p).indicator D =
      (positivePartnerExponents d p).indicator D + Pi.single 0 (if p = d then D 0 else 0) := by
    ext e
    rcases e.eq_zero_or_pos with rfl | he
    · by_cases hpd : p = d <;> simp [hpd, Set.indicator, mem_partnerExponents_iff]
    · simp [Set.indicator, he.ne', he]
  have h_sub : positivePartnerExponents d p ⊆ partnerExponents d p :=
    fun e he ↦ (mem_positivePartnerExponents_iff.mp he).1
  have hD' : Summable ((positivePartnerExponents d p).indicator D) := by
    simpa only [Set.indicator_indicator, Set.inter_eq_left.mpr h_sub] using
      hD.indicator (positivePartnerExponents d p)
  -- Over `I_p`, the box credit sums to `B γ_p / v(π_p)`.
  have h_pos : HasSum (fun e : positivePartnerExponents d p ↦ B / p ^ (e : ℕ) - D e)
      (B * gammaPrime d p / piPrimeValuation d p - ∑' e : positivePartnerExponents d p, D e) :=
    (hasSum_div_pow_positivePartnerExponents B).sub
      (summable_subtype_iff_indicator.mpr hD').hasSum
  have h_tsum : ∑' e, (partnerExponents d p).indicator D e =
      ∑' e, (positivePartnerExponents d p).indicator D e + if p = d then D 0 else 0 := by
    rw [h_split]
    exact (hD'.hasSum.add (hasSum_pi_single 0 _)).tsum_eq
  rw [h_tsum, ← _root_.tsum_subtype, h_pos.tsum_eq]
  have hv := (piPrimeValuation_pos (d := d) (p := p)).ne'
  split_ifs with hpd
  · subst hpd
    rw [piPrimeValuation_self]
    field_simp
    ring
  · field_simp
    ring

/-- Let `s` be a finite set of exponents in `I_p° = partnerExponents d p`. Then `v(π_p)` times the
sum over `s` of the deductions with the places marked by `mark` is at most `γ_p` per box less the
predicted divisibility, both for the diagram without its block `none` (its distinguished height-one
columns) at the marked places. -/
theorem mul_sum_directionDeduction_le (p : ℕ) (height : ι → ℕ) (a : τ → Option ι → ℕ)
    (partner : ℕ → τ → τ) (mark : τ → Bool) (s : Finset ℕ)
    (hs : ∀ e ∈ s, e ∈ partnerExponents d p) :
    piPrimeValuation d p * ∑ e ∈ s, directionDeduction p height a partner mark e ≤
      gammaPrime d p * ∑ t, (directionBoxCount height (eraseMarkedColumns mark a t) : ℝ) -
        predictedDivisibility d p height (eraseMarkedColumns mark a) partner := by
  rw [← mul_tsum_directionDeduction]
  refine mul_le_mul_of_nonneg_left ?_ piPrimeValuation_pos.le
  calc
    _ = ∑ e ∈ s, (partnerExponents d p).indicator
          (directionDeduction p height (eraseMarkedColumns mark a) partner fun _ ↦ false) e :=
      sum_congr rfl fun e he ↦ by
        rw [Set.indicator_of_mem (hs e he), directionDeduction_eraseMarkedColumns]
    _ ≤ _ := (summable_indicator_directionDeduction ..).sum_le_tsum s fun e _ ↦
      Set.indicator_nonneg (fun e _ ↦ directionDeduction_nonneg ..) e

end TauCeti
