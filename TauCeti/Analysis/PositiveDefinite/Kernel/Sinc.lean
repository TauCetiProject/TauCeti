/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Characteristic
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite

/-!
# The sinc kernel is not characteristic

The kernel `sinc (x - y)` on `ℝ` is positive definite, with the uniform law on `[-1, 1]` as its
spectral measure. This measure does not charge every nonempty open set, so by the Fourier criterion
the kernel is not characteristic: different probability measures have the same mean embedding.

## Main results

* `TauCeti.ofReal_sinc_sub_eq_charFun`: the spectral measure of the sinc kernel.
* `TauCeti.posSemidef_sinc`: the sinc kernel is positive definite.
* `TauCeti.not_isCharacteristic_sinc`: the sinc kernel is not characteristic.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti

/-- The spectral measure of the kernel `sinc (x - y)` is the uniform law on `[-1, 1]`. -/
theorem ofReal_sinc_sub_eq_charFun (x y : ℝ) :
    ((Real.sinc (x - y) : ℝ) : ℂ) = charFun (uniformMeasure (-1) 1) (x - y) :=
  (charFun_uniformMeasure_neg_one_one _).symm

/-- The kernel `sinc (x - y)` is positive definite. -/
theorem posSemidef_sinc : Matrix.PosSemidef fun x y : ℝ ↦ Real.sinc (x - y) :=
  .of_charFun ofReal_sinc_sub_eq_charFun

/-- The kernel `sinc (x - y)` is not characteristic: its spectral measure does not charge
`(2, 3)`. -/
theorem not_isCharacteristic_sinc : ¬ posSemidef_sinc.IsCharacteristic := by
  rw [posSemidef_sinc.isCharacteristic_iff_isOpenPosMeasure ofReal_sinc_sub_eq_charFun]
  intro h
  refine isOpen_Ioo.measure_ne_zero (uniformMeasure (-1) 1) (U := Set.Ioo (2 : ℝ) 3)
    ⟨5 / 2, by norm_num, by norm_num⟩ ?_
  refine measure_mono_null (t := (Set.Ioc (-1 : ℝ) 1)ᶜ) (fun x hx hx' ↦ ?_)
    (by simp [uniformMeasure_def, cond_apply])
  linarith [hx.1, hx'.2]

end TauCeti
