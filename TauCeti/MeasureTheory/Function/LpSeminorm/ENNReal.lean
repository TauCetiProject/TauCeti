/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# `Lᵖ` seminorms of `[0, ∞]`-valued functions

Weights naturally take values in `[0, ∞]`. This file relates their `Lᵖ` seminorms to those of real
functions, computes the seminorms of powers, and proves that finite linear combinations with
nonnegative coefficients of functions with finite seminorm have finite seminorm.

* A function `f : α → ℝ≥0∞` that is finite almost everywhere has the same `Lᵖ` seminorms as the real
  function `x ↦ (f x).toReal` (`MeasureTheory.eLpNorm_toReal`). For `p ≠ 0` this applies to every
  `f` with finite `Lᵖ` seminorm, so its real values define an element of `Lᵖ`
  (`MeasureTheory.memLp_toReal`). Conversely, the positive part of a real function has `Lᵖ` seminorm
  at most that of the function (`MeasureTheory.eLpNorm_ofReal_le`). The two comparisons of seminorms
  do not require measurability.
* The extended norm of a function has `Lᵖ` seminorm at most that of the function
  (`MeasureTheory.eLpNorm_eNorm_le`). Equality holds if the function is almost everywhere strongly
  measurable, by Mathlib's `MeasureTheory.eLpNorm_eNorm`.
* For `a > 0` one has `‖f ^ a‖_p = ‖f‖_{p a} ^ a` (`MeasureTheory.eLpNorm_ennreal_rpow`). Unlike the
  version `MeasureTheory.eLpNorm_eNorm_rpow` for functions with values in a space with an extended
  norm, this does not require `f` to be measurable. So a bound between seminorms of `a`-th roots is
  a bound between seminorms at the exponents divided by `a`
  (`MeasureTheory.eLpNorm_rpow_inv_le_mul_iff`).
* For a function `f` in `Lᵖ`, the power `‖f‖ₑ ^ a` has finite `L^{p/a}` seminorm
  (`MeasureTheory.MemLp.eLpNorm_rpow_enorm_ne_top`), and the normalized power `(‖f‖ₑ / ‖f‖_p) ^ a`
  has `L^{p/a}` seminorm one if `‖f‖_p ≠ 0` (`MeasureTheory.eLpNorm_rpow_enorm_div_eLpNorm`).
* Finite linear combinations with finite nonnegative coefficients of functions with finite `Lᵖ`
  seminorm have finite `Lᵖ` seminorm (`MeasureTheory.eLpNorm_finsetSum_const_mul_ne_top`).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]
  {f : α → ℝ≥0∞} {p : ℝ≥0∞}

/-- A `[0, ∞]`-valued function that is finite almost everywhere has the same `Lᵖ` seminorm as the
function of its real values. No measurability is needed. -/
theorem eLpNorm_toReal (hfin : ∀ᵐ x ∂μ, f x < ∞) :
    eLpNorm (fun x ↦ (f x).toReal) p μ = eLpNorm f p μ := by
  rw [← eLpNorm_ofReal _ (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact eLpNorm_congr_ae (hfin.mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne)

/-- For `p ≠ 0`, the real values of a `[0, ∞]`-valued function with finite `Lᵖ` seminorm are a
function in `Lᵖ`. -/
theorem memLp_toReal (hp : p ≠ 0) (hf : eLpNorm f p μ ≠ ∞) :
    MemLp (fun x ↦ (f x).toReal) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp, eLpNorm_toReal (TauCeti.ae_lt_top_of_eLpNorm_ne_top hp hf)]
  exact hf.lt_top

/-- The positive part of a real function, as a function with values in `[0, ∞]`, has `Lᵖ` seminorm
at most that of the function. No measurability is needed. -/
theorem eLpNorm_ofReal_le (u : α → ℝ) :
    eLpNorm (fun x ↦ ENNReal.ofReal (u x)) p μ ≤ eLpNorm u p μ := by
  by_cases hu : AEStronglyMeasurable u μ
  · exact eLpNorm_mono_eNorm_ae hu.aemeasurable.ennreal_ofReal.aestronglyMeasurable
      (.of_forall fun _ ↦ (eNorm_eq_self _).trans_le (Real.ofReal_le_eNorm _))
  · exact le_top.trans_eq (eLpNorm_of_not_aestronglyMeasurable hu).symm

/-- The extended norm of a function has `Lᵖ` seminorm at most that of the function. For almost
everywhere strongly measurable functions there is equality, see `MeasureTheory.eLpNorm_eNorm`. -/
theorem eLpNorm_eNorm_le (g : α → ε) : eLpNorm (fun x ↦ ‖g x‖ₑ) p μ ≤ eLpNorm g p μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · exact (eLpNorm_eNorm g hg).le
  · exact le_top.trans_eq (eLpNorm_of_not_aestronglyMeasurable hg).symm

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

/-- For `a > 0`, a bound with constant `C` between the `L^q` and `Lᵖ` seminorms of `a`-th roots is a
bound with constant `C ^ a` between the `L^{q/a}` and `L^{p/a}` seminorms. -/
theorem eLpNorm_rpow_inv_le_mul_iff {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {g : β → ℝ≥0∞} {q C : ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun y ↦ g y ^ a⁻¹) q ν ≤ C * eLpNorm (fun x ↦ f x ^ a⁻¹) p μ ↔
      eLpNorm g (q / .ofReal a) ν ≤ C ^ a * eLpNorm f (p / .ofReal a) μ := by
  simp only [eLpNorm_ennreal_rpow _ (inv_pos.2 ha), ENNReal.ofReal_inv_of_pos ha, ← div_eq_mul_inv]
  rw [ENNReal.rpow_inv_le_iff ha, ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    ENNReal.rpow_inv_rpow ha.ne']

/-- For a function `g` in `Lᵖ` and `a > 0`, the power `‖g‖ₑ ^ a` has finite `L^{p/a}` seminorm. -/
theorem MemLp.eLpNorm_rpow_enorm_ne_top {g : α → ε} (hg : MemLp g p μ) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x ↦ ‖g x‖ₑ ^ a) (p / .ofReal a) μ ≠ ∞ := by
  simpa only [ENNReal.toReal_ofReal ha.le] using
    (hg.eNorm_rpow_div (.inr (ENNReal.ofReal_pos.2 ha).ne') ENNReal.ofReal_ne_top).eLpNorm_ne_top

/-- If `‖g‖_p` is finite and nonzero, the normalized power `(‖g‖ₑ / ‖g‖_p) ^ a`, `a > 0`, has `L^q`
seminorm one for the exponent `q` with `q a = p`. -/
theorem eLpNorm_rpow_enorm_div_eLpNorm {g : α → ε} {q : ℝ≥0∞} {a : ℝ} (hg0 : eLpNorm g p μ ≠ 0)
    (hg : eLpNorm g p μ ≠ ∞) (ha : 0 < a) (hq : q * .ofReal a = p) :
    eLpNorm (fun x ↦ (‖g x‖ₑ / eLpNorm g p μ) ^ a) q μ = 1 := by
  have hgm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_eLpNorm_ne_top hg
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hg0 (eLpNorm_exponent_zero hgm)
  rw [eLpNorm_ennreal_rpow _ ha, hq, eLpNorm_enorm_div_const hp0 hgm, ENNReal.div_self hg0 hg,
    ENNReal.one_rpow]

/-- A finite linear combination with finite nonnegative coefficients of functions with finite `Lᵖ`
seminorm has finite `Lᵖ` seminorm. -/
theorem eLpNorm_finsetSum_const_mul_ne_top {ι : Type*} {k : ι → α → ℝ≥0∞} (t : Finset ι)
    (c : ι → ℝ≥0) (hk : ∀ i ∈ t, eLpNorm (k i) p μ ≠ ∞) :
    eLpNorm (fun x ↦ ∑ i ∈ t, c i * k i x) p μ ≠ ∞ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hm : AEMeasurable (fun x ↦ ∑ i ∈ t, c i * k i x) μ := Finset.aemeasurable_fun_sum t
      fun i hi ↦ (aestronglyMeasurable_of_eLpNorm_ne_top (hk i hi)).aemeasurable.const_mul _
    simp [eLpNorm_exponent_zero hm.aestronglyMeasurable]
  · refine ((memLp_iff_eLpNorm_of_ne_zero hp).1 (memLp_finsetSum t fun i hi ↦ ?_)).ne
    exact (memLp_iff_eLpNorm_of_ne_zero hp).2
      (eLpNorm_const_mul_lt_top (hk i hi).lt_top ENNReal.coe_ne_top)

end MeasureTheory
