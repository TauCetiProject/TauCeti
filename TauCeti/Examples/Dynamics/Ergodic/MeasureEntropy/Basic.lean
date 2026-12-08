/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.InformationTheory.PartitionEntropy.Finite
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Worked examples: partition entropy and Kolmogorov–Sinai entropy

These examples check the conventions of `TauCeti.countablePartitionEntropy`,
`TauCeti.conditionalPartitionEntropy`, `TauCeti.iteratedPartitionLabel` and
`TauCeti.measureEntropy`.

* A one-atom label has entropy `0`; a fair binary label has entropy `log 2`; the uniform
  probability on `Bool × Bool` with the identity label has entropy `2 log 2`.
* Independent fair binary labels have conditional entropy `log 2`, while conditioning a label on
  itself gives `0`. The zero measure gives entropy `0`.
* Iterating a binary label under the identity gives `(i, i, i)`; iterating the two-point flip
  from `false` gives `(false, true, false)`. The length-zero itinerary is the empty function.
* The identity and the two-point flip have entropy `0`, and every map has entropy `0` under a
  Dirac probability or the zero measure.
* Joining two fair bits obeys subadditivity `H(a ∨ b) ≤ H(a) + H(b)`.
-/

public section

open MeasureTheory Real TauCeti
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The fair bit: the uniform probability on `Bool`. -/
noncomputable abbrev fairBit : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

/-- Each point has mass `1 / 2` under the fair bit. -/
theorem fairBit_singleton (b : Bool) : fairBit {b} = 2⁻¹ := by
  simp

theorem fairBit_real_singleton (b : Bool) : fairBit.real {b} = 1 / 2 := by
  simp [Measure.real]

instance instIsProbabilityMeasureFairBit : IsProbabilityMeasure fairBit :=
  ⟨by
    rw [smul_apply, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel]⟩

/-- Two independent fair bits: the uniform probability on `Bool × Bool`. -/
noncomputable abbrev twoBits : Measure (Bool × Bool) := fairBit.prod fairBit

theorem twoBits_real_cell (i j : Bool) :
    twoBits.real (Prod.fst ⁻¹' {i} ∩ Prod.snd ⁻¹' {j}) = 1 / 4 := by
  rw [← Set.prod_eq, measureReal_prod_prod, fairBit_real_singleton,
    fairBit_real_singleton]
  norm_num

theorem twoBits_real_snd (j : Bool) : twoBits.real (Prod.snd ⁻¹' {j}) = 1 / 2 := by
  rw [show Prod.snd ⁻¹' {j} = (Set.univ : Set Bool) ×ˢ ({j} : Set Bool) by ext; simp,
    measureReal_prod_prod, fairBit_real_singleton, probReal_univ, one_mul]

/-- A fair binary label has entropy `log 2`. -/
theorem countablePartitionEntropy_fairBit_id :
    countablePartitionEntropy fairBit id = ENNReal.ofReal (log 2) := by
  rw [countablePartitionEntropy_eq_ofReal_labelEntropy, labelEntropy_def]
  simp only [Set.preimage_id, fairBit_real_singleton, Fintype.sum_bool, negMulLog, one_div,
    log_inv]
  congr 1
  ring

/-- The uniform probability on `Bool × Bool` with the identity label has entropy `2 log 2`. -/
example : countablePartitionEntropy twoBits id = ENNReal.ofReal (2 * log 2) := by
  rw [countablePartitionEntropy_eq_ofReal_labelEntropy, labelEntropy_def]
  have h : ∀ p : Bool × Bool, twoBits.real (id ⁻¹' {p}) = 1 / 4 := fun ⟨i, j⟩ ↦ by
    rw [Set.preimage_id, ← twoBits_real_cell i j, ← Set.prod_eq,
      Set.singleton_prod_singleton]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    negMulLog, one_div, log_inv, nsmul_eq_mul]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  congr 1
  push_cast
  ring

/-- A one-atom label has entropy `0`, whatever empty atoms its alphabet carries. -/
example : countablePartitionEntropy fairBit (fun _ ↦ (7 : ℕ)) = 0 :=
  countablePartitionEntropy_const 7

/-- Independent fair binary labels have conditional entropy `log 2`. -/
example : conditionalPartitionEntropy twoBits Prod.fst Prod.snd = ENNReal.ofReal (log 2) := by
  rw [conditionalPartitionEntropy_def, tsum_fintype]
  simp only [twoBits_real_cell, twoBits_real_snd, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

/-- Conditioning a label on itself gives `0`. -/
example : conditionalPartitionEntropy twoBits Prod.fst Prod.fst = 0 :=
  conditionalPartitionEntropy_self _ _

/-- The zero measure gives entropy `0`. -/
example : countablePartitionEntropy (0 : Measure Bool) id = 0 :=
  countablePartitionEntropy_zero_measure id

/-- Iterating a binary label under the identity repeats it. -/
example (x : Bool) : iteratedPartitionLabel id id 3 x = ![x, x, x] := by
  ext k
  fin_cases k <;> simp

/-- Iterating the two-point flip from `false` gives `(false, true, false)`. -/
example : iteratedPartitionLabel not id 3 false = ![false, true, false] := by
  ext k
  fin_cases k <;> simp

/-- The length-zero itinerary is the empty function. -/
example (T : Bool → Bool) (x : Bool) : iteratedPartitionLabel T id 0 x = Fin.elim0 := by
  simp

/-- The identity has entropy `0`. -/
example : measureEntropy fairBit id = 0 :=
  measureEntropy_id

/-- Every map has entropy `0` under a Dirac probability and under the zero measure. -/
example (T : Bool → Bool) :
    measureEntropy (Measure.dirac true) T = 0 ∧ measureEntropy (0 : Measure Bool) T = 0 :=
  ⟨measureEntropy_dirac true T, measureEntropy_zero_measure T⟩

/-- The two-point flip preserves the fair bit. -/
theorem measurePreserving_not_fairBit : MeasurePreserving not fairBit fairBit := by
  refine ⟨measurable_of_finite _, Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  cases b <;> simp [Set.preimage]

/-- The two-point flip has entropy `0`: it squares to the identity. -/
theorem measureEntropy_not_fairBit : measureEntropy fairBit not = 0 :=
  measureEntropy_eq_zero_of_iterate_eq_id measurePreserving_not_fairBit two_pos
    (funext fun b ↦ by cases b <;> rfl)

/-- Joining two independent fair bits does not exceed the sum of their entropies:
`H(fst ∨ snd) ≤ H(fst) + H(snd)`. -/
example : countablePartitionEntropy twoBits (fun x ↦ (x.1, x.2)) ≤
    countablePartitionEntropy twoBits Prod.fst + countablePartitionEntropy twoBits Prod.snd :=
  countablePartitionEntropy_pair_le_add measurable_fst measurable_snd

end TauCeti.MeasureEntropyExamples
