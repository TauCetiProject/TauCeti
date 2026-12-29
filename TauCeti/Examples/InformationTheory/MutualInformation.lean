/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.MutualInformation.Finite
public import TauCeti.Examples.InformationTheory.CondExpPartitionEntropy
public import TauCeti.Examples.InformationTheory.LabelEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Worked examples: mutual information

These examples check the conventions of `TauCeti.finiteMutualInformation`, for finite labels.

* A constant label and a fair bit have mutual information `0`.
* A fair bit has mutual information `log 2` with itself, also when its alphabet is enlarged by an
  unused value.
* Two independent fair bits have mutual information `0`.
* For the asymmetric joint law on `Bool × Bool` with masses `1/2` at `(false, false)`, `1/4` at
  `(true, false)` and `1/4` at `(true, true)`, the mutual information of the coordinates is
  `(3/2) log 2 - (3/4) log 3`, about `0.2158`. This is the joint law of a uniform input and the
  output of the Z channel, which transmits `false` faithfully and turns `true` into `false` with
  probability `1/2`. The value is positive, and less than the entropy `log 2` of the input.

The last examples check `MeasureTheory.Measure.mutualInfo`, for laws on arbitrary spaces: it is
`log 2` for a fair bit paired with itself, and infinite for a uniform point of `[0, 1]` paired with
itself.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti
open scoped ENNReal

namespace TauCeti.LabelEntropyExamples

/-- A constant label and a fair bit have mutual information `0`. -/
example : finiteMutualInformation fairBit (fun _ ↦ true) id = 0 :=
  finiteMutualInformation_const_left true id

/-- A fair bit paired with itself has mutual information `log 2`. -/
example : finiteMutualInformation fairBit id id = log 2 := by
  rw [finiteMutualInformation_self, fairBit_labelEntropy]

/-- Enlarging both alphabets by an unused value leaves the mutual information unchanged. -/
example : finiteMutualInformation fairBit (some ∘ id) (some ∘ id) = log 2 := by
  rw [finiteMutualInformation_comp_of_injective _ _ (Option.some_injective Bool)
    (Option.some_injective Bool), finiteMutualInformation_self, fairBit_labelEntropy]

/-- Two independent fair bits have mutual information `0`. -/
example : finiteMutualInformation (fairBit.prod fairBit) Prod.fst Prod.snd = 0 :=
  (finiteMutualInformation_eq_zero_iff_indepFun measurable_fst measurable_snd).mpr
    (indepFun_prod measurable_id measurable_id)

/-- The coordinates of the asymmetric joint law have mutual information
`(3/2) log 2 - (3/4) log 3`. -/
example : finiteMutualInformation skewLaw Prod.fst Prod.snd = 3 / 2 * log 2 - 3 / 4 * log 3 := by
  have h34 : log (3 / 4) = log 3 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), log_four_eq]
  rw [finiteMutualInformation_def, skewLaw_labelEntropy_pair]
  simp only [labelEntropy_def, Fintype.sum_bool, skewLaw_real]
  norm_num [Set.mem_preimage, negMulLog]
  simp only [one_div, log_inv, log_four_eq, h34]
  ring

/-- As a divergence between laws, the mutual information of a fair bit with itself is `log 2`. -/
example : (fairBit.map fun b ↦ (b, b)).mutualInfo = ENNReal.ofReal (log 2) := by
  rw [Measure.mutualInfo_map_prodMk_eq_ofReal_finiteMutualInformation measurable_id' measurable_id',
    finiteMutualInformation_self]
  exact congrArg ENNReal.ofReal fairBit_labelEntropy

/-- A uniform point of the unit interval has infinite mutual information with itself: the law of the
pair is carried by the diagonal, a null set of the square. -/
example : ((volume : Measure unitInterval).map fun x ↦ (x, x)).mutualInfo = ∞ :=
  Measure.mutualInfo_map_diag_eq_top volume

end TauCeti.LabelEntropyExamples
