/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# Integrability under an equivalent probability measure

A strongly measurable function with values in a seminormed group need not have any moments under a
given measure `P ≠ 0`. If `P` is σ-finite, the function has any prescribed finite moment under a
suitable probability measure which is equivalent to `P`. The density can be chosen measurable for
every σ-algebra for which the function is strongly measurable and on which `P` is σ-finite.
Statements which only depend on the null sets of `P` can therefore be proved under the additional
assumption that a given function has moments.

## Main results

* `MeasureTheory.StronglyMeasurable.exists_withDensity_memLp`: existence of the density.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Let `P ≠ 0` be a measure which is σ-finite on a sub-σ-algebra `m`, let `f` be a function
which is strongly measurable for `m`, and let `p` be a finite exponent. Then there is an
`m`-measurable probability density `g` such that `P` is absolutely continuous with respect to the
measure with density `g` and `f` is in `Lᵖ` of that measure. The converse absolute continuity is
`MeasureTheory.withDensity_absolutelyContinuous`. -/
theorem StronglyMeasurable.exists_withDensity_memLp {Ω E : Type*}
    [SeminormedAddCommGroup E] {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [NeZero P]
    {f : Ω → E} (hf : StronglyMeasurable[m] f) (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧ IsProbabilityMeasure (P.withDensity g) ∧
      P ≪ P.withDensity g ∧ MemLp f p (P.withDensity g) := by
  -- A positive integrable weight `w`, damped where `f` is large.
  obtain ⟨w, hw0, hwm, hw1⟩ := exists_pos_lintegral_lt_of_sigmaFinite_trim hm P one_ne_zero
  let g (ω : Ω) : ℝ≥0∞ := w ω * (1 + ‖f ω‖ₑ ^ p.toReal)⁻¹
  have hφ : Measurable fun x : ℝ≥0∞ ↦ (1 + x ^ p.toReal)⁻¹ := by fun_prop
  have hg : Measurable[m] g := hwm.coe_nnreal_ennreal.mul (hφ.comp hf.eNorm)
  have hg' : Measurable g := hg.mono hm le_rfl
  have hg0 (ω : Ω) : g ω ≠ 0 := by simp [g, ENNReal.rpow_eq_top_iff, (hw0 ω).ne']
  have hgw (ω : Ω) : g ω ≤ w ω := mul_le_of_le_one_right' (by simp)
  have hgf (ω : Ω) : g ω * ‖f ω‖ₑ ^ p.toReal ≤ w ω := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right'
      ((mul_le_mul_right le_add_self _).trans (ENNReal.inv_mul_le_one _))
  set Z := ∫⁻ ω, g ω ∂P with hZ
  have hZ0 : Z ≠ 0 := by
    rw [hZ, Ne, lintegral_eq_zero_iff hg']
    intro h
    obtain ⟨ω, hω⟩ := h.exists
    exact hg0 ω hω
  have hZt : Z ≠ ∞ := ((lintegral_mono hgw).trans_lt (hw1.trans ENNReal.one_lt_top)).ne
  have hQ : IsProbabilityMeasure (P.withDensity fun ω ↦ Z⁻¹ * g ω) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_const_mul _ hg',
      ENNReal.inv_mul_cancel hZ0 hZt]
  refine ⟨fun ω ↦ Z⁻¹ * g ω, (measurable_const_mul Z⁻¹).comp hg, hQ,
    withDensity_absolutelyContinuous' (hg'.const_mul _).aemeasurable
      (.of_forall fun ω ↦ mul_ne_zero (ENNReal.inv_ne_zero.2 hZt) (hg0 ω)), ?_⟩
  have hf' : StronglyMeasurable f := hf.mono hm
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.2 ⟨hf'.aestronglyMeasurable, measure_lt_top _ _⟩
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp hf'.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (hg'.const_mul _) (hf'.eNorm.pow_const _)]
  refine (lintegral_mono (g := fun ω ↦ Z⁻¹ * w ω) fun ω ↦ ?_).trans_lt ?_
  · simp only [Pi.mul_apply, mul_assoc]
    exact mul_le_mul_right (hgf ω) _
  · rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hZ0))
      (hw1.trans ENNReal.one_lt_top)

end MeasureTheory
