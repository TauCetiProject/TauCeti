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
The proof bounds `μ (X * Z⁻¹) * μ Y` above by the integral over `X * Z⁻¹` of the
multiplicative convolution `1_A ⋆ₘₗ[μ] 1_B` of the indicators of measurable hulls
`A ⊇ X * Y⁻¹` and `B ⊇ Y * Z⁻¹`, then bounds that integral by `μ A * μ B` using Tonelli's
theorem.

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
    calc
      (μ Y : ℝ≥0∞) = ∫⁻ _ in Y, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one Y).symm
      _ ≤ ∫⁻ y in Y, (A.indicator (1 : G → ℝ≥0∞)) (x * y⁻¹) *
            (B.indicator (1 : G → ℝ≥0∞)) ((x * y⁻¹)⁻¹ * (x * z⁻¹)) ∂μ := by
        refine setLIntegral_mono hmeas_y fun y hy => ?_
        have h1 : x * y⁻¹ ∈ A :=
          hXY (Set.mul_mem_mul hx (Set.inv_mem_inv.mpr hy))
        have h2 : y * z⁻¹ ∈ B :=
          hYZ (Set.mul_mem_mul hy (Set.inv_mem_inv.mpr hz))
        simp [Set.indicator_of_mem, h1, h2]
      _ ≤ ∫⁻ y, (A.indicator (1 : G → ℝ≥0∞)) (x * y⁻¹) *
            (B.indicator (1 : G → ℝ≥0∞)) ((x * y⁻¹)⁻¹ * (x * z⁻¹)) ∂μ :=
        setLIntegral_le_lintegral Y _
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
theorem ruzsa_triangle {X Y Z : Set G} :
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
  have hlower : μ S * μ Y ≤
      ∫⁻ w in S, (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ := by
    calc
      μ S * μ Y = (μ Y : ℝ≥0∞) * μ S := by rw [mul_comm]
      _ = ∫⁻ _ in S, (μ Y : ℝ≥0∞) ∂μ := (setLIntegral_const S (μ Y)).symm
      _ ≤ ∫⁻ w in S, (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ :=
        setLIntegral_mono hconv_meas fun w hw => hpoint w hw
  have hupper : ∫⁻ w in S,
      (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ ≤ μ A * μ B := by
    calc
      ∫⁻ w in S, (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ
          ≤ ∫⁻ w, (A.indicator (1 : G → ℝ≥0∞) ⋆ₘₗ[μ] B.indicator 1) w ∂μ :=
            setLIntegral_le_lintegral S _
      _ = (∫⁻ w, (A.indicator (1 : G → ℝ≥0∞)) w ∂μ) *
            ∫⁻ w, (B.indicator (1 : G → ℝ≥0∞)) w ∂μ :=
            lintegral_mlconvolution hAind.aemeasurable hBind.aemeasurable
      _ = μ A * μ B := by rw [lintegral_indicator_one hA, lintegral_indicator_one hB]
  simpa [A, B, S] using hlower.trans hupper

/-- **Ruzsa's triangle inequality for measures in division form.** For sets `X`, `Y` and `Z` in a
measurable group with an s-finite measure invariant under left translation and inversion,
`μ (X / Z) * μ Y ≤ μ (X / Y) * μ (Y / Z)`, where quotient sets are measured by the outer
measure. -/
@[to_additive /-- **Ruzsa's triangle inequality for measures in subtraction form.** For sets `X`,
`Y` and `Z` in a measurable additive group with an s-finite measure invariant under left
translation and negation, `μ (X - Z) * μ Y ≤ μ (X - Y) * μ (Y - Z)`, where difference sets are
measured by the outer measure. -/]
theorem ruzsa_triangle_div {X Y Z : Set G} :
    μ (X / Z) * μ Y ≤ μ (X / Y) * μ (Y / Z) := by
  simpa only [div_eq_mul_inv] using ruzsa_triangle (μ := μ) (X := X) (Y := Y) (Z := Z)

end MeasureTheory
