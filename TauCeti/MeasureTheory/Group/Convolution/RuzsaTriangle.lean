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

On a measurable group `G` with an s-finite measure `μ` invariant under left translation and
inversion, the multiplicative Ruzsa triangle inequality reads

`μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹)`.

Product sets are measured by the outer measure; no measurability of `X`, `Y` or `Z` is needed.
Let `A ⊇ X * Y⁻¹` and `B ⊇ Y * Z⁻¹` be measurable hulls. On `X * Z⁻¹` the multiplicative
convolution `1_A ⋆ₘₗ[μ] 1_B` of their indicators is at least `μ Y`, so by Markov's inequality
`μ (X * Z⁻¹) * μ Y` is at most its integral, which is `μ A * μ B` by Tonelli's theorem.

## Main declarations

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
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

omit [SFinite μ] in
/-- If measurable sets `A` and `B` contain `X * Y⁻¹` and `Y * Z⁻¹` respectively, then the
multiplicative convolution of their indicators at `x * z⁻¹` is at least the outer measure of
`Y`, for `x ∈ X` and `z ∈ Z`. -/
@[to_additive /-- If measurable sets `A` and `B` contain `X - Y` and `Y - Z` respectively, then
the additive convolution of their indicators at `x - z` is at least the outer measure of `Y`,
for `x ∈ X` and `z ∈ Z`. -/]
private theorem measure_le_mlconvolution_indicator {A B X Y Z : Set G}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hXY : X * Y⁻¹ ⊆ A) (hYZ : Y * Z⁻¹ ⊆ B)
    {x z : G} (hx : x ∈ X) (hz : z ∈ Z) :
    (μ Y : ℝ≥0∞) ≤
      (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) (x * z⁻¹) := by
  have hmeas_y : Measurable (fun y : G =>
      (A.indicator (1 : G → ℝ≥0∞)) (x * y⁻¹) *
        (B.indicator (1 : G → ℝ≥0∞)) ((x * y⁻¹)⁻¹ * (x * z⁻¹))) := by
    fun_prop
  have hle : (μ Y : ℝ≥0∞) ≤
      ∫⁻ y, (A.indicator (1 : G → ℝ≥0∞)) (x * y⁻¹) *
        (B.indicator (1 : G → ℝ≥0∞)) ((x * y⁻¹)⁻¹ * (x * z⁻¹)) ∂μ := by
    refine meas_le_lintegral₀ hmeas_y.aemeasurable fun y hy => ?_
    have h1 : x * y⁻¹ ∈ A :=
      hXY (Set.mul_mem_mul hx (Set.inv_mem_inv.mpr hy))
    have h2 : y * z⁻¹ ∈ B :=
      hYZ (Set.mul_mem_mul hy (Set.inv_mem_inv.mpr hz))
    simp [Set.indicator_of_mem, h1, h2]
  rw [mlconvolution_def]
  exact hle.trans_eq (by
    simpa only [div_eq_mul_inv] using
      (lintegral_div_left_eq_self (fun u ↦
        (A.indicator (1 : G → ℝ≥0∞)) u *
          (B.indicator (1 : G → ℝ≥0∞)) (u⁻¹ * (x * z⁻¹))) x))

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
  let A := toMeasurable μ (X * Y⁻¹)
  let B := toMeasurable μ (Y * Z⁻¹)
  let S := X * Z⁻¹
  have hA : MeasurableSet A := measurableSet_toMeasurable μ _
  have hB : MeasurableSet B := measurableSet_toMeasurable μ _
  have hXY : X * Y⁻¹ ⊆ A := subset_toMeasurable μ _
  have hYZ : Y * Z⁻¹ ⊆ B := subset_toMeasurable μ _
  have hAind : Measurable (A.indicator (1 : G → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have hBind : Measurable (B.indicator (1 : G → ℝ≥0∞)) :=
    measurable_const.indicator hB
  have hconv_meas : Measurable (fun w : G =>
      (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w) :=
    measurable_mlconvolution μ hAind hBind
  have hpoint : ∀ w ∈ S,
      (μ Y : ℝ≥0∞) ≤ (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w := by
    intro w hw
    rcases Set.mem_mul.mp hw with ⟨x, hx, zinv, hzinv, rfl⟩
    have hz : zinv⁻¹ ∈ Z := Set.mem_inv.mp hzinv
    rw [show x * zinv = x * (zinv⁻¹)⁻¹ by simp]
    exact measure_le_mlconvolution_indicator hA hB hXY hYZ hx hz
  -- Markov's inequality for the convolution at the level `μ Y`, whose superlevel set contains `S`.
  have h : μ S * μ Y ≤ μ A * μ B := calc
    μ S * μ Y = μ Y * μ S := mul_comm _ _
    _ ≤ μ Y * μ {w | μ Y ≤ (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w} := by
      gcongr
      exact hpoint
    _ ≤ ∫⁻ w, (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ :=
      mul_meas_ge_le_lintegral hconv_meas _
    _ = (∫⁻ w, (A.indicator (1 : G → ℝ≥0∞)) w ∂μ) * ∫⁻ w, (B.indicator (1 : G → ℝ≥0∞)) w ∂μ :=
      lintegral_mlconvolution hAind.aemeasurable hBind.aemeasurable
    _ = μ A * μ B := by rw [lintegral_indicator_one hA, lintegral_indicator_one hB]
  simpa [A, B, S] using h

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
