/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.Energy
public import TauCeti.MeasureTheory.Group.Convolution.Energy
public import Mathlib.Algebra.BigOperators.Expect
import TauCeti.MeasureTheory.Group.Convolution.AlmostPeriods
import TauCeti.Probability.ConditionalProbability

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

For the counting measure, convolution with the normalised indicator of a finite set `A` is an
average of translates over `A`, on the left in
`MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_count_apply` and on the right in
`MeasureTheory.mconvolution_measureReal_inv_smul_indicator_one_count_apply`.

Consequently, for the counting measure the multiplicative energy
`MeasureTheory.Measure.mulEnergy` of finite sets is Mathlib's `Finset.mulEnergy`
(`MeasureTheory.Measure.mulEnergy_count`).
-/

public section

open scoped ENNReal Pointwise Combinatorics.Additive BigOperators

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

/-- For the counting measure, convolving the normalised indicator of a finite set `A` with `f`
averages the left translates of `f` over `A`:
`(μ_A ⋆ₘ[count] f) x = 𝔼 a ∈ A, f (a⁻¹ * x)`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_count_apply [Mul G] [Inv G]
    [MeasurableSingletonClass G] (A : Finset G) (f : G → 𝕜) (x : G) :
    (((count : Measure G).real A)⁻¹ • (A : Set G).indicator (1 : G → 𝕜) ⋆ₘ[count] f) x =
      𝔼 a ∈ A, f (a⁻¹ * x) := by
  have hint : IntegrableOn (fun y ↦ f (y⁻¹ * x)) (A : Set G) count := by
    rw [← Set.biUnion_of_singleton (A : Set G)]
    exact (integrableOn_finite_biUnion A.finite_toSet).2 fun y _ ↦
      integrableOn_singleton (hx := by simp)
  rw [measureReal_inv_smul_indicator_one_mconvolution_apply A.measurableSet.nullMeasurableSet,
    ProbabilityTheory.integral_cond_eq_setAverage, setAverage_eq, setIntegral_finset _ hint,
    Finset.expect_eq_sum_div_card, measureReal_def, count_apply_finset]
  simp [Algebra.smul_def, div_eq_inv_mul]

/-- For the counting measure, convolving `f` with the normalised indicator of a finite set `A`
averages the right translates of `f` over `A`:
`(f ⋆ₘ[count] μ_A) x = 𝔼 a ∈ A, f (x * a⁻¹)`. -/
theorem mconvolution_measureReal_inv_smul_indicator_one_count_apply [Group G]
    [MeasurableSingletonClass G] [MeasurableMul G] (A : Finset G) (f : G → 𝕜) (x : G) :
    (f ⋆ₘ[count] ((count : Measure G).real A)⁻¹ • (A : Set G).indicator (1 : G → 𝕜)) x =
      𝔼 a ∈ A, f (x * a⁻¹) := by
  classical
  have hcard (B : Finset G) : (count : Measure G).real B = B.card := by
    simp [measureReal_def, count_apply_finset]
  have h : (fun y ↦ (((count : Measure G).real A)⁻¹ • (A : Set G).indicator (1 : G → 𝕜)) y⁻¹) =
      ((count : Measure G).real (A⁻¹ : Finset G))⁻¹ •
        ((A⁻¹ : Finset G) : Set G).indicator (1 : G → 𝕜) := by
    rw [hcard, hcard, Finset.card_inv]
    ext y
    by_cases hy : y⁻¹ ∈ A <;> simp [hy]
  rw [← inv_inv x, mconvolution_apply_inv, h,
    measureReal_inv_smul_indicator_one_mconvolution_count_apply, Finset.expect_inv_index]
  simp

/-- For the counting measure, the multiplicative energy of finite sets is `Finset.mulEnergy`. -/
@[simp]
theorem Measure.mulEnergy_count [Group G] [MeasurableSingletonClass G] [DecidableEq G]
    (A B : Finset G) :
    (count : Measure G).mulEnergy A B = Eₘ[A, B] := by
  have h0 : ∀ x ∉ ((A * B : Finset G) : Set G), (A.convolution B x : ℝ) ^ 2 = 0 := by
    intro x hx
    rw [Finset.mem_coe, ← Finset.convolution_eq_zero] at hx
    simp [hx]
  have hint : IntegrableOn (fun x ↦ (A.convolution B x : ℝ) ^ 2) ((A * B : Finset G) : Set G)
      count := by
    rw [← Set.biUnion_of_singleton ((A * B : Finset G) : Set G)]
    exact (integrableOn_finite_biUnion (Finset.finite_toSet _)).2 fun x _ ↦
      integrableOn_singleton (hx := by simp)
  simp only [mulEnergy_def, mconvolution_indicator_count (𝕜 := ℝ)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, setIntegral_finset _ hint,
    Finset.mulEnergy_eq_sum_sq']
  simp [Finset.convolution]


end MeasureTheory
