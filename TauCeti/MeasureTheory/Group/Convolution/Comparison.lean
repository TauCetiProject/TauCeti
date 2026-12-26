/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.Combinatorics.Additive.Convolution
public import TauCeti.MeasureTheory.Group.Convolution.Basic

/-!
# Comparison of `MeasureTheory.mconvolution` with Mathlib's convolutions

The convolution `(f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ` of scalar functions on a group
(`MeasureTheory.mconvolution`) agrees with three convolutions of Mathlib:

* `MeasureTheory.ofReal_mconvolution_apply`: for real functions that are almost everywhere
  nonnegative on the integration variable, with the lower-integral convolution
  `MeasureTheory.mlconvolution` of the functions read in `ℝ≥0∞`, at every point where the Bochner
  integrand is integrable. Without that integrability the Bochner integral is `0` by convention:
  on `ℤ` with the counting measure, `1 ⋆ₘ[count] 1` vanishes, whereas the lower-integral
  convolution of the constant `1` with itself is `∞`.
* `MeasureTheory.mconvolution_map_ofAdd_apply`: on a commutative group, written additively and
  read on `Multiplicative`, with Mathlib's convolution `MeasureTheory.convolution` along
  multiplication.
* `MeasureTheory.mconvolution_indicator_count`: for the counting measure, the convolution of
  indicators of finite sets counts the representations `a * b = x`, as `Finset.convolution`
  does.

The first comparison concerns nonnegative real functions, whose convolution is nonnegative
(`MeasureTheory.mconvolution_nonneg`). The last one specialises the convolution of indicators of
arbitrary sets `A` and `B`, `(1_A ⋆ₘ[μ] 1_B) x = μ.real (A ∩ x • B⁻¹)` whenever `A ∩ x • B⁻¹` is
measurable (`MeasureTheory.mconvolution_indicator_apply`), to the counting measure.
-/

public section

open scoped ENNReal Pointwise

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

/-- For real functions whose convolution integrand at `x` is integrable and which are almost
everywhere nonnegative where the integrand evaluates them, the convolution agrees with Mathlib's
lower-integral convolution `MeasureTheory.mlconvolution` of the functions read in `ℝ≥0∞`. -/
theorem ofReal_mconvolution_apply [Mul G] [Inv G] {f g : G → ℝ} {μ : Measure G} {x : G}
    (hf : ∀ᵐ y ∂μ, 0 ≤ f y) (hg : ∀ᵐ y ∂μ, 0 ≤ g (y⁻¹ * x))
    (hfgx : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ) :
    ENNReal.ofReal ((f ⋆ₘ[μ] g) x) =
      ((fun y ↦ ENNReal.ofReal (f y)) ⋆ₘₗ[μ] fun y ↦ ENNReal.ofReal (g y)) x := by
  have hfg : 0 ≤ᵐ[μ] fun y ↦ f y * g (y⁻¹ * x) := by
    filter_upwards [hf, hg] with y hfy hgy
    exact mul_nonneg hfy hgy
  have hmul : (fun y ↦ ENNReal.ofReal (f y * g (y⁻¹ * x))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (f y) * ENNReal.ofReal (g (y⁻¹ * x)) := by
    filter_upwards [hf] with y hfy
    exact ENNReal.ofReal_mul hfy
  rw [mconvolution_def, mlconvolution_def, ofReal_integral_eq_lintegral_ofReal hfgx hfg]
  exact lintegral_congr_ae hmul

/-- The convolution of nonnegative real functions is nonnegative. -/
theorem mconvolution_nonneg [Mul G] [Inv G] {f g : G → ℝ} {μ : Measure G} (hf : 0 ≤ f)
    (hg : 0 ≤ g) : 0 ≤ f ⋆ₘ[μ] g := fun x ↦ by
  rw [Pi.zero_apply, mconvolution_def]
  exact integral_nonneg fun y ↦ mul_nonneg (hf y) (hg _)

/-- On a commutative group, written additively and read on `Multiplicative`, the convolution is
Mathlib's convolution `MeasureTheory.convolution` along multiplication. -/
theorem mconvolution_map_ofAdd_apply {A : Type*} [AddCommGroup A] [MeasurableSpace A]
    (f g : A → 𝕜) (μ : Measure A) (x : A) :
    ((f ∘ Multiplicative.toAdd) ⋆ₘ[μ.map Multiplicative.ofAdd] (g ∘ Multiplicative.toAdd))
        (Multiplicative.ofAdd x) =
      convolution f g (ContinuousLinearMap.mul 𝕜 𝕜) μ x := by
  have he : MeasurableEmbedding (Multiplicative.ofAdd : A → Multiplicative A) :=
    .of_measurable_inverse measurable_ofAdd (by simp) measurable_toAdd toAdd_ofAdd
  rw [mconvolution_def, convolution_def, he.integral_map]
  simp [neg_add_eq_sub]

/-- The convolution of the indicators of `A` and `B` at `x` is the measure of the set
`A ∩ x • B⁻¹` of `y ∈ A` with `y⁻¹ * x ∈ B`, read in `ℝ` by `MeasureTheory.measureReal`, so that it
is `0` when that set has infinite measure. Only the measurability of `A ∩ x • B⁻¹` is needed.
The computation is adapted from Tau Ceti's earlier proof of the counting-measure case
`MeasureTheory.mconvolution_indicator_count`, which is now derived from this lemma. -/
theorem mconvolution_indicator_apply [Group G] {A B : Set G} {μ : Measure G} {x : G}
    (h : MeasurableSet (A ∩ x • B⁻¹)) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = μ.real (A ∩ x • B⁻¹) := by
  have hind : (fun y ↦ A.indicator (1 : G → 𝕜) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
    ext y
    rw [Set.inter_indicator_one, Pi.mul_apply]
    congr 1
    exact Set.indicator_const_eq_indicator_const (by simp [Set.mem_smul_set_iff_inv_smul_mem])
  rw [mconvolution_def, hind, Pi.one_def, integral_indicator_const _ h]
  simp [Algebra.smul_def]

/-- The convolution of indicators of finite sets with respect to the counting measure counts the
representations `a * b = x` with `a ∈ A` and `b ∈ B`, as `Finset.convolution` does. -/
theorem mconvolution_indicator_count [Group G] [MeasurableSingletonClass G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    ((A : Set G).indicator (1 : G → 𝕜) ⋆ₘ[count] (B : Set G).indicator 1) x =
      (A.convolution B x : 𝕜) := by
  have hcoe : (A : Set G) ∩ x • (B : Set G)⁻¹ = ((A ∩ x • B⁻¹ : Finset G) : Set G) := by
    rw [Finset.coe_inter, Finset.coe_smul_finset, Finset.coe_inv]
  rw [mconvolution_indicator_apply (hcoe ▸ Finset.measurableSet _), hcoe, measureReal_def,
    count_apply_finset, Finset.card_inter_smul_inv]
  simp

end MeasureTheory
