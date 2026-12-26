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
  does. Its integrand is computed by `Set.indicator_one_mul_indicator_one_inv_mul`, which holds
  for any sets.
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

/-- The integrand `y ↦ 1_A y * 1_B (y⁻¹ * x)` of the convolution of the indicators of `A` and `B`
at `x` is the indicator of `A ∩ x • B⁻¹`, the set of `a ∈ A` with `a⁻¹ * x ∈ B`. -/
theorem _root_.Set.indicator_one_mul_indicator_one_inv_mul [Group G] (A B : Set G) (x : G) :
    (fun y ↦ A.indicator (1 : G → 𝕜) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
  ext y
  rw [Set.inter_indicator_one, Pi.mul_apply]
  congr 1
  exact Set.indicator_const_eq_indicator_const (by simp [Set.mem_smul_set_iff_inv_smul_mem])

/-- The convolution of indicators of finite sets with respect to the counting measure counts the
representations `a * b = x` with `a ∈ A` and `b ∈ B`, as `Finset.convolution` does. -/
theorem mconvolution_indicator_count [Group G] [MeasurableSingletonClass G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    ((A : Set G).indicator (1 : G → 𝕜) ⋆ₘ[count] (B : Set G).indicator 1) x =
      (A.convolution B x : 𝕜) := by
  have h : (fun y ↦ (A : Set G).indicator (1 : G → 𝕜) y * (B : Set G).indicator 1 (y⁻¹ * x)) =
      ((A ∩ x • B⁻¹ : Finset G) : Set G).indicator 1 := by
    rw [Set.indicator_one_mul_indicator_one_inv_mul, Finset.coe_inter, Finset.coe_smul_finset,
      Finset.coe_inv]
  calc ((A : Set G).indicator (1 : G → 𝕜) ⋆ₘ[count] (B : Set G).indicator 1) x
      = ((A ∩ x • B⁻¹).card : 𝕜) := by
        rw [mconvolution_def, h, Pi.one_def, integral_indicator_const _ (Finset.measurableSet _),
          measureReal_def, count_apply_finset]
        simp [Algebra.smul_def]
    _ = (A.convolution B x : 𝕜) := by rw [Finset.card_inter_smul_inv]

end MeasureTheory
