/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong measurability on products

Applying a jointly strongly measurable family of continuous linear maps to a.e. strongly
measurable data in the second coordinate gives an a.e. strongly measurable function on the
product. This supplies joint measurability for parameter-dependent operator integrals.

For a.e. strongly measurable functions `f` and `g` of the two coordinates with values in a
seminormed group, every real power of `‖f x - g y‖` is a.e. strongly measurable for the product
measure. With `f` and `g` the identity of a second-countable seminormed group this applies to the
powers of the distance `‖x - y‖`, and so to differences of functions divided by such a power, as in
fractional Sobolev seminorms.

## Main results

* `MeasureTheory.StronglyMeasurable.aestronglyMeasurable_prod_clm_apply`: joint a.e. strong
  measurability of `(x, y) ↦ A x y (g y)`.
* `MeasureTheory.AEStronglyMeasurable.norm_fst_sub_snd_rpow`: a.e. strong measurability of
  `(x, y) ↦ ‖f x - g y‖ ^ a`.
* `MeasureTheory.AEStronglyMeasurable.inv_norm_sub_rpow_mul_norm_fst_sub_snd`: a.e. strong
  measurability of `(x, y) ↦ (‖x - y‖ ^ a)⁻¹ * ‖f x - g y‖`.
-/

public section

namespace MeasureTheory

variable {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Applying a jointly strongly measurable family of continuous linear maps to a.e. strongly
measurable data in the second coordinate gives a jointly a.e. strongly measurable function. -/
theorem StronglyMeasurable.aestronglyMeasurable_prod_clm_apply
    {μ : Measure α} {ν : Measure β} {A : α → β → E →L[𝕜] F}
    (hA : StronglyMeasurable (Function.uncurry A)) {g : β → E}
    (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun z : α × β ↦ A z.1 z.2 (g z.2)) (μ.prod ν) := by
  exact hg.comp_snd.clm_apply_of_forall fun x ↦
    (continuous_eval_const x).comp_aestronglyMeasurable hA.aestronglyMeasurable

section NormSub

variable {G H : Type*} [SeminormedAddCommGroup G] [SeminormedAddCommGroup H]

/-- For a.e. strongly measurable `f` and `g` with values in a seminormed group and every real
exponent `a`, the function `(x, y) ↦ ‖f x - g y‖ ^ a` is a.e. strongly measurable for the product
measure. -/
theorem AEStronglyMeasurable.norm_fst_sub_snd_rpow {μ : Measure α} {ν : Measure β} {f : α → G}
    {g : β → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) (a : ℝ) :
    AEStronglyMeasurable (fun z : α × β ↦ ‖f z.1 - g z.2‖ ^ a) (μ.prod ν) :=
  ((hf.comp_fst.sub hg.comp_snd).norm.aemeasurable.pow_const a).aestronglyMeasurable

/-- Let `f` and `g` be a.e. strongly measurable functions on a second-countable seminormed group
whose open sets are measurable. For every real exponent `a`, the function
`(x, y) ↦ (‖x - y‖ ^ a)⁻¹ * ‖f x - g y‖` is a.e. strongly measurable for the product measure. -/
theorem AEStronglyMeasurable.inv_norm_sub_rpow_mul_norm_fst_sub_snd [MeasurableSpace G]
    [OpensMeasurableSpace G] [SecondCountableTopology G] {μ ν : Measure G} {f g : G → H}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) (a : ℝ) :
    AEStronglyMeasurable (fun z : G × G ↦ (‖z.1 - z.2‖ ^ a)⁻¹ * ‖f z.1 - g z.2‖) (μ.prod ν) :=
  (aestronglyMeasurable_id.norm_fst_sub_snd_rpow aestronglyMeasurable_id
    a).aemeasurable.inv.aestronglyMeasurable.mul (hf.comp_fst.sub hg.comp_snd).norm

end NormSub

end MeasureTheory
