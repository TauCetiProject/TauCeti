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
# Characteristic functions of projections, translates and sums of independent draws

Let `P` be a measure on a real inner product space `E`. The law of the projection `⟪y, u⟫` has
characteristic function `s ↦ charFun P (s • u)`, the restriction of that of `P` to the line `ℝ u`.
The law of `X - m` has the characteristic function of `X` multiplied by the phase `exp (-i ⟪m, t⟫)`.
For a σ-finite measure `Q`, the image of the product measure `Measure.pi fun _ : ι ↦ Q` under the
sum map, which for a probability law `Q` is the law of the sum of independent draws from `Q`, has
characteristic function `(charFun Q) ^ card ι`; Mathlib's `charFun_map_sum_pi_eq_prod` is the form
for distinct probability laws, and `TauCeti.charFun_iidSumLaw` is the case `ι = Fin n`.

## Main results

* `MeasureTheory.charFun_map_inner`: `charFun (P.map ⟪·, u⟫) s = charFun P (s • u)`.
* `AEMeasurable.charFun_map_sub_const`:
  `charFun (P.map fun ω ↦ X ω - m) t = exp (-i ⟪m, t⟫) * charFun (P.map X) t`.
* `MeasureTheory.charFun_map_sum_pi_eq_pow`: the characteristic function of the image of a product
  measure under the sum map is a power of the characteristic function of the factor.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The characteristic function of the law of `⟪y, u⟫` is that of `P` along the line `ℝ u`. The norm
on `E` may be a seminorm. -/
theorem charFun_map_inner (P : Measure E) (u : E) (s : ℝ) :
    charFun (P.map fun y ↦ ⟪y, u⟫) s = charFun P (s • u) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_smul_right, Complex.ofReal_mul]

/-- Centring at `m` multiplies the characteristic function by the phase `exp (-i ⟪m, t⟫)`. -/
theorem _root_.AEMeasurable.charFun_map_sub_const [MeasurableAdd E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (m t : E) :
    charFun (P.map fun ω ↦ X ω - m) t =
      Complex.exp (-(⟪m, t⟫ * Complex.I)) * charFun (P.map X) t := by
  have h : (P.map fun ω ↦ X ω - m) = (P.map X).map (· + -m) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    simp only [Function.comp_def, sub_eq_add_neg]
  rw [h, charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  rw [← Complex.exp_add, inner_add_left, inner_neg_left]
  congr 1
  push_cast
  ring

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
