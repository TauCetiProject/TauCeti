/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LConvolution
public import TauCeti.MeasureTheory.Group.Convolution.Basic

/-!
# Ruzsa's triangle inequality for measures

On a measurable group `G` with an s-finite left-invariant measure `μ`, the multiplicative Ruzsa
triangle inequality reads

`μ (X * Z) * μ Y ≤ μ (X * Y) * μ (Y⁻¹ * Z)`.

If `μ` is also invariant under inversion, replacing `Y` and `Z` by their inverses gives the usual
form `μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹)`.

Product sets are measured by the outer measure; no measurability of `X`, `Y` or `Z` is needed.
Let `A ⊇ X * Y` and `B ⊇ Y⁻¹ * Z` be measurable hulls. On `X * Z` the multiplicative convolution
`1_A ⋆ₘₗ[μ] 1_B` of their indicators is at least `μ Y`, so by Markov's inequality `μ (X * Z) * μ Y`
is at most its integral, which is `μ A * μ B` by Tonelli's theorem.

## Main declarations

* `MeasureTheory.ruzsa_triangle_mul_mul_invMul`: Ruzsa's triangle inequality for a left-invariant
  measure, with additive form `MeasureTheory.ruzsa_triangle_add_add_negAdd`.
* `MeasureTheory.ruzsa_triangle`: Ruzsa's triangle inequality for measures, with additive form
  `MeasureTheory.add_ruzsa_triangle`.
* `MeasureTheory.ruzsa_triangle_div`: the same inequality for the quotient sets `X / Z`, `X / Y`
  and `Y / Z`, with additive form `MeasureTheory.ruzsa_triangle_sub`.

## References

* T. Tao, Product set estimates for non-commutative groups, Combinatorica 28 (2008),
  Lemma 3.2.
-/

public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]

omit [SFinite μ] in
/-- If measurable sets `A` and `B` contain `X * Y` and `Y⁻¹ * Z` respectively, then the
multiplicative convolution of their indicators at `x * z` is at least the outer measure of `Y`, for
`x ∈ X` and `z ∈ Z`. -/
@[to_additive /-- If measurable sets `A` and `B` contain `X + Y` and `-Y + Z` respectively, then
the additive convolution of their indicators at `x + z` is at least the outer measure of `Y`,
for `x ∈ X` and `z ∈ Z`. -/]
private theorem measure_le_mlconvolution_indicator {A B X Y Z : Set G}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hXY : X * Y ⊆ A) (hYZ : Y⁻¹ * Z ⊆ B)
    {x z : G} (hx : x ∈ X) (hz : z ∈ Z) :
    μ Y ≤ (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) (x * z) := by
  -- Substitute `u = x * y` in the convolution integral.
  rw [mlconvolution_def, ← lintegral_mul_left_eq_self (fun u ↦
    A.indicator (1 : G → ℝ≥0∞) u * B.indicator (1 : G → ℝ≥0∞) (u⁻¹ * (x * z))) x]
  refine meas_le_lintegral₀ (by fun_prop) fun y hy => ?_
  have h1 : x * y ∈ A := hXY (Set.mul_mem_mul hx hy)
  have h2 : y⁻¹ * z ∈ B := hYZ (Set.mul_mem_mul (Set.inv_mem_inv.mpr hy) hz)
  simp [mul_assoc, h1, h2]

/-- **Ruzsa's triangle inequality for left-invariant measures.** For sets `X`, `Y` and `Z` in a
measurable group with an s-finite left-invariant measure,
`μ (X * Z) * μ Y ≤ μ (X * Y) * μ (Y⁻¹ * Z)`, where product sets are measured by the outer
measure. -/
@[to_additive /-- **Ruzsa's triangle inequality for left-invariant measures in additive
form.** For sets `X`, `Y` and `Z` in a measurable additive group with an
s-finite left-invariant measure, `μ (X + Z) * μ Y ≤ μ (X + Y) * μ (-Y + Z)`, where sum sets are
measured by the outer measure. -/]
theorem ruzsa_triangle_mul_mul_invMul (X Y Z : Set G) :
    μ (X * Z) * μ Y ≤ μ (X * Y) * μ (Y⁻¹ * Z) := by
  let A := toMeasurable μ (X * Y)
  let B := toMeasurable μ (Y⁻¹ * Z)
  have hA : MeasurableSet A := measurableSet_toMeasurable μ _
  have hB : MeasurableSet B := measurableSet_toMeasurable μ _
  have hAind : Measurable (A.indicator (1 : G → ℝ≥0∞)) := measurable_const.indicator hA
  have hBind : Measurable (B.indicator (1 : G → ℝ≥0∞)) := measurable_const.indicator hB
  have hpoint : X * Z ⊆ {w | μ Y ≤ (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w} := by
    rintro _ ⟨x, hx, z, hz, rfl⟩
    exact measure_le_mlconvolution_indicator hA hB (subset_toMeasurable μ _)
      (subset_toMeasurable μ _) hx hz
  -- Markov's inequality for the convolution at the level `μ Y`, whose superlevel set contains
  -- `X * Z`.
  calc μ (X * Z) * μ Y = μ Y * μ (X * Z) := mul_comm _ _
    _ ≤ μ Y * μ {w | μ Y ≤ (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w} := by
      gcongr
    _ ≤ ∫⁻ w, (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ :=
      mul_meas_ge_le_lintegral (measurable_mlconvolution μ hAind hBind) _
    _ = (∫⁻ w, (A.indicator (1 : G → ℝ≥0∞)) w ∂μ) * ∫⁻ w, (B.indicator (1 : G → ℝ≥0∞)) w ∂μ :=
      lintegral_mlconvolution hAind.aemeasurable hBind.aemeasurable
    _ = μ (X * Y) * μ (Y⁻¹ * Z) := by
      rw [lintegral_indicator_one hA, lintegral_indicator_one hB, measure_toMeasurable,
        measure_toMeasurable]

variable [μ.IsInvInvariant]

/-- **Ruzsa's triangle inequality for measures.** For sets `X`, `Y` and `Z` in a measurable
group with an s-finite measure invariant under left translation and inversion,
`μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹)`, where product sets are measured by the
outer measure. -/
@[to_additive add_ruzsa_triangle /-- **Ruzsa's triangle inequality for measures in additive
form.** For sets `X`, `Y` and `Z` in a measurable additive group with an s-finite measure
invariant under left translation and negation, `μ (X + -Z) * μ Y ≤ μ (X + -Y) * μ (Y + -Z)`,
where sum sets are measured by the outer measure. -/]
theorem ruzsa_triangle (X Y Z : Set G) :
    μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹) := by
  simpa only [inv_inv, Measure.measure_inv] using
    ruzsa_triangle_mul_mul_invMul (μ := μ) X Y⁻¹ Z⁻¹

/-- **Ruzsa's triangle inequality for measures in division form.** For sets `X`, `Y` and `Z` in a
measurable group with an s-finite measure invariant under left translation and inversion,
`μ (X / Z) * μ Y ≤ μ (X / Y) * μ (Y / Z)`, where quotient sets are measured by the outer
measure. -/
@[to_additive /-- **Ruzsa's triangle inequality for measures in subtraction form.** For sets `X`,
`Y` and `Z` in a measurable additive group with an s-finite measure invariant under left
translation and negation, `μ (X - Z) * μ Y ≤ μ (X - Y) * μ (Y - Z)`, where difference sets are
measured by the outer measure. -/]
theorem ruzsa_triangle_div (X Y Z : Set G) :
    μ (X / Z) * μ Y ≤ μ (X / Y) * μ (Y / Z) := by
  simpa only [div_eq_mul_inv] using ruzsa_triangle (μ := μ) X Y Z

end MeasureTheory
