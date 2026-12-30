/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# `Lᵖ` seminorms of `[0, ∞]`-valued functions

Weights naturally take values in `[0, ∞]`. This file relates their `Lᵖ` seminorms to those of real
functions, and computes them for powers and finite linear combinations.

* A function `f : α → ℝ≥0∞` that is finite almost everywhere has the same `Lᵖ` seminorms as the real
  function `x ↦ (f x).toReal` (`MeasureTheory.eLpNorm_toReal`). For `p ≠ 0` this applies to every
  `f` with finite `Lᵖ` seminorm, so its real values define an element of `Lᵖ`
  (`MeasureTheory.memLp_toReal`). Conversely, the positive part of a real function has `Lᵖ` seminorm
  at most that of the function (`MeasureTheory.eLpNorm_ofReal_le`).
* For `a > 0` one has `‖f ^ a‖_p = ‖f‖_{p a} ^ a` (`MeasureTheory.eLpNorm_ennreal_rpow`). Unlike the
  version `MeasureTheory.eLpNorm_eNorm_rpow` for functions with values in a space with an extended
  norm, this does not require `f` to be measurable.
* For `p ≠ 0`, finite linear combinations with finite nonnegative coefficients of functions with
  finite `Lᵖ` seminorm have finite `Lᵖ` seminorm
  (`MeasureTheory.eLpNorm_finsetSum_const_mul_ne_top`).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {p : ℝ≥0∞}

/-- A `[0, ∞]`-valued function that is finite almost everywhere has the same `Lᵖ` seminorm as the
function of its real values. -/
theorem eLpNorm_toReal (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x < ∞) :
    eLpNorm (fun x ↦ (f x).toReal) p μ = eLpNorm f p μ :=
  eLpNorm_congr_eNorm_ae hf.ennreal_toReal.aestronglyMeasurable hf.aestronglyMeasurable <|
    hfin.mono fun x hx ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne, eNorm_eq_self]

/-- For `p ≠ 0`, the real values of a `[0, ∞]`-valued function with finite `Lᵖ` seminorm are a
function in `Lᵖ`. -/
theorem memLp_toReal (hp : p ≠ 0) (hf : eLpNorm f p μ ≠ ∞) :
    MemLp (fun x ↦ (f x).toReal) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp,
    eLpNorm_toReal (aestronglyMeasurable_of_eLpNorm_ne_top hf).aemeasurable
      (TauCeti.ae_lt_top_of_eLpNorm_ne_top hp hf)]
  exact hf.lt_top

/-- The positive part of a real function, as a function with values in `[0, ∞]`, has `Lᵖ` seminorm
at most that of the function. -/
theorem eLpNorm_ofReal_le {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x ↦ ENNReal.ofReal (u x)) p μ ≤ eLpNorm u p μ :=
  eLpNorm_mono_eNorm_ae hu.aemeasurable.ennreal_ofReal.aestronglyMeasurable
    (.of_forall fun _ ↦ (eNorm_eq_self _).trans_le (Real.ofReal_le_eNorm _))

/-- The `Lᵖ` seminorm of a positive power of a `[0, ∞]`-valued function. No measurability is
needed. -/
theorem eLpNorm_ennreal_rpow (f : α → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x ↦ f x ^ a) p μ = eLpNorm f (p * .ofReal a) μ ^ a := by
  by_cases hf : AEMeasurable f μ
  · simpa only [eNorm_eq_self] using eLpNorm_eNorm_rpow (p := p) f hf.aestronglyMeasurable ha
  · have hf' : ¬ AEMeasurable (fun x ↦ f x ^ a) μ := fun h ↦ hf <| by
      simpa only [ENNReal.rpow_rpow_inv ha.ne'] using h.pow_const a⁻¹
    rw [eLpNorm_of_not_aestronglyMeasurable fun h ↦ hf h.aemeasurable,
      eLpNorm_of_not_aestronglyMeasurable fun h ↦ hf' h.aemeasurable, ENNReal.top_rpow_of_pos ha]

/-- For `p ≠ 0`, a finite linear combination with finite nonnegative coefficients of functions with
finite `Lᵖ` seminorm has finite `Lᵖ` seminorm. -/
theorem eLpNorm_finsetSum_const_mul_ne_top {ι : Type*} {k : ι → α → ℝ≥0∞} (hp : p ≠ 0)
    (t : Finset ι) (c : ι → ℝ≥0) (hk : ∀ i ∈ t, eLpNorm (k i) p μ ≠ ∞) :
    eLpNorm (fun x ↦ ∑ i ∈ t, c i * k i x) p μ ≠ ∞ := by
  refine ((memLp_iff_eLpNorm_of_ne_zero hp).1 (memLp_finsetSum t fun i hi ↦ ?_)).ne
  rw [memLp_iff_eLpNorm_of_ne_zero hp, eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hk i hi).lt_top

end MeasureTheory
