/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# From interpolation in space to parabolic interpolation

Let `u(t)` be a family in `W^{1,2}_0(Ω)`, indexed by a measure space, with `u ∈ L^∞(L²)` and
`∇u ∈ L²(L²)`. For the time interval `(0, T)` this is the energy class of a parabolic equation. An
interpolation inequality in space bounds some quantity `g(t)`, such as `‖u(t)‖_q`, by
`C ‖u(t)‖₂ ^ (1 - θ) ‖∇u(t)‖₂ ^ θ` at each time. By Hölder's inequality in time, `g` is then in
`L^r` for `1 / r = θ / 2`, with

`‖g‖_{L^r} ≤ C ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`.

The dimension of the space plays no role in this step. It enters through the inequality in space,
which is the Gagliardo–Nirenberg inequality of
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/L2.lean` in dimension at least three, and of
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Planar.lean` in dimension two.

## Main results

* `TauCeti.W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le`: the bound.
* `TauCeti.W1p0.memLp_of_ae_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow`: `g ∈ L^r`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Hölder's inequality in time for the energy class.** Let `0 ≤ θ ≤ 1` and `1 / r = θ / 2`. Let
`u` be an almost everywhere strongly measurable family in `W^{1,2}_0(Ω)`, indexed by a measure
space. If `‖g t‖ ≤ C ‖u t‖₂ ^ (1 - θ) ‖∇(u t)‖₂ ^ θ` for almost every `t`, then

`‖g‖_{L^r} ≤ C ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`.

This turns an interpolation inequality in space into a parabolic interpolation inequality. -/
theorem W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le
    {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε] {ν : Measure α}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {r : ℝ≥0∞} (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {C : ℝ≥0}
    {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2} (hu : AEStronglyMeasurable u ν)
    {g : α → ε} (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ t ∂ν, ‖g t‖ₑ ≤ C * ‖W1p.value (u t : W1p volume Ω 2)‖ₑ ^ (1 - θ) *
      ‖W1p.gradient (u t : W1p volume Ω 2)‖ₑ ^ θ) :
    eLpNorm g r ν ≤ C * eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (1 - θ) *
      eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ θ := by
  have hC : ‖(C : ℝ)‖ₑ = C := by rw [Real.eNorm_eq_ofReal C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hmul (a b : ℝ≥0∞) : (C * a) ^ (1 - θ) * (C * b) ^ θ = C * a ^ (1 - θ) * b ^ θ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hθ.2), ENNReal.mul_rpow_of_nonneg _ _ hθ.1,
      mul_mul_mul_comm, mul_comm ((C : ℝ≥0∞) ^ _), ENNReal.rpow_mul_rpow_one_sub _ hθ.1 hθ.2,
      mul_assoc]
  have hval : AEStronglyMeasurable (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ν := by
    simpa only [W1p0.valueL_apply] using W1p0.valueL.continuous.comp_aestronglyMeasurable hu
  have hgrad : AEStronglyMeasurable (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) ν := by
    simpa only [Function.comp_apply, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.comp continuous_subtypeVal).comp_aestronglyMeasurable hu
  have key := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (p₀ := ∞) (p₁ := 2) (p := r) hθ
    (by simpa [hr, div_eq_mul_inv] using ENNReal.ofReal_div_of_pos (x := θ) two_pos)
    hg (hval.const_smul (C : ℝ)) (hgrad.const_smul (C : ℝ)) (h.mono fun t ht ↦ ?_)
  · rwa [eLpNorm_const_smul, eLpNorm_const_smul, hC, hmul] at key
  · rwa [Pi.smul_apply, Pi.smul_apply, eNorm_smul, eNorm_smul, hC, hmul]

/-- A function `g` of time with `‖g t‖ ≤ C ‖u t‖₂ ^ (1 - θ) ‖∇(u t)‖₂ ^ θ`, where `u` is a family
in `W^{1,2}_0(Ω)`, lies in `L^r`, `1 / r = θ / 2`, provided `u ∈ L^∞(L²)` when `θ < 1` and
`∇u ∈ L²(L²)` when `0 < θ`. -/
theorem W1p0.memLp_of_ae_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow
    {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε] {ν : Measure α}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {r : ℝ≥0∞} (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {C : ℝ≥0}
    {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2} (hu : AEStronglyMeasurable u ν)
    {g : α → ε} (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ t ∂ν, ‖g t‖ₑ ≤ C * ‖W1p.value (u t : W1p volume Ω 2)‖ₑ ^ (1 - θ) *
      ‖W1p.gradient (u t : W1p volume Ω 2)‖ₑ ^ θ)
    (hvalue : θ < 1 → eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : 0 < θ → eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    MemLp g r ν := by
  have hfin {x : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) (hx : 0 < e → x ≠ ∞) : x ^ e ≠ ∞ := by
    rcases he.eq_or_lt with rfl | he'
    · simp
    · exact ENNReal.rpow_ne_top_of_nonneg he (hx he')
  refine memLp_iff.mpr ((W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le
    hθ hr hu hg h).trans_lt ?_)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (hfin (sub_nonneg.2 hθ.2) fun h ↦ hvalue (by linarith)).lt_top) (hfin hθ.1 hgradient).lt_top

end TauCeti
