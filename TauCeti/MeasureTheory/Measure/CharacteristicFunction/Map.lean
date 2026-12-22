/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Characteristic functions of projections and of sums of independent draws

Let `P` be a measure on a real inner product space `E`. The law of the projection `⟪y, u⟫` has
characteristic function `s ↦ charFun P (s • u)`, the restriction of that of `P` to the line `ℝ u`.
For a σ-finite measure `Q`, the image of the product measure `Measure.pi fun _ : ι ↦ Q` under the
sum map, which for a probability law `Q` is the law of the sum of independent draws from `Q`, has
characteristic function `(charFun Q) ^ card ι`; Mathlib's `charFun_map_sum_pi_eq_prod` is the form
for distinct probability laws, and `TauCeti.charFun_iidSumLaw` is the case `ι = Fin n`.

## Main results

* `MeasureTheory.charFun_map_inner`: `charFun (P.map ⟪·, u⟫) s = charFun P (s • u)`.
* `MeasureTheory.charFun_map_sum_pi_eq_pow`: the characteristic function of the image of a product
  measure under the sum map is a power of the characteristic function of the factor.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The characteristic function of the law of `⟪y, u⟫` is that of `P` along the line `ℝ u`. -/
theorem charFun_map_inner (P : Measure E) (u : E) (s : ℝ) :
    charFun (P.map fun y ↦ ⟪y, u⟫) s = charFun P (s • u) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_smul_right, Complex.ofReal_mul]

/-- For a σ-finite measure `Q`, the image of the product measure `Measure.pi fun _ : ι ↦ Q` under
`p ↦ ∑ i, p i` (for a probability law `Q`, the law of the sum of independent draws from `Q`) has
characteristic function `(charFun Q) ^ card ι`. -/
theorem charFun_map_sum_pi_eq_pow [MeasurableAdd₂ E] (Q : Measure E) [SigmaFinite Q]
    {ι : Type*} [Fintype ι] (t : E) :
    charFun ((Measure.pi fun _ : ι ↦ Q).map fun p ↦ ∑ i, p i) t =
      charFun Q t ^ Fintype.card ι := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  simp_rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  exact integral_fintype_prod_eq_pow fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)

end MeasureTheory
