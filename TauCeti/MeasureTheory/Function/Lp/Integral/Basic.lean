/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of pointwise expressions in `Lᵖ` classes

The representative of `-g` for an `Lᵖ` class `g` agrees with `-g x` only almost everywhere
(`MeasureTheory.Lp.coeFn_neg`), so integrals of expressions in `(-g) x` do not simplify
pointwise. This file records the resulting integral identity
`∫ (-g) x * h x ∂μ = -∫ g x * h x ∂μ` (`MeasureTheory.Lp.integral_neg_mul`), which applies to set
integrals by taking `μ` to be a restricted measure. Likewise the representative of the zero class
vanishes only almost everywhere, so its integral (`MeasureTheory.Lp.integral_coeFn_zero`) and its
integral against any function (`MeasureTheory.Lp.integral_zero_mul`) are recorded as well.

For a scalar class `f` and a vector `x` of a Banach space, the integral of the tensor `f ⊗ x`
against a scalar function `g` is `(∫ f g) x`
(`MeasureTheory.Lp.integral_smul_toSpanSingleton_compLp`).

For an essentially bounded function `F : α → E` (`MemLp F ∞ μ`), pairing with `F` via
`k ↦ ∫ u, k u • F u ∂μ` is Lipschitz on `Lp 𝕜 1 μ` with constant `lpNorm F ∞ μ`
(`MeasureTheory.MemLp.lipschitzWith_integral_L1_smul`), hence with constant `C` whenever
`‖F u‖ ≤ C` almost everywhere (`MeasureTheory.lipschitzWith_integral_L1_smul_of_norm_le`).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NonUnitalNormedRing E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- Negating an `Lᵖ` class negates its integral against any function `h`. -/
theorem integral_neg_mul (g : Lp E p μ) (h : α → E) :
    ∫ x, (-g) x * h x ∂μ = -∫ x, g x * h x ∂μ := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg g] with x hx
  rw [hx, Pi.neg_apply, neg_mul]

/-- The zero `Lᵖ` class has integral zero against any function `h`. -/
theorem integral_zero_mul (h : α → E) : ∫ x, (0 : Lp E p μ) x * h x ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E p μ] with x hx
  rw [hx, Pi.zero_apply, zero_mul]

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- The zero `Lᵖ` class has integral zero. -/
theorem integral_coeFn_zero : ∫ x, (0 : Lp E p μ) x ∂μ = 0 :=
  integral_eq_zero_of_ae (Lp.coeFn_zero E p μ)

/-- The integral of `g • (f ⊗ x)` is the scalar integral of `f * g` times the vector `x`. -/
theorem integral_smul_toSpanSingleton_compLp {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] (g : α → 𝕜) (f : Lp 𝕜 p μ) (x : E) :
    ∫ a, g a • ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp f) a ∂μ =
      (∫ a, f a * g a ∂μ) • x := by
  rw [← integral_smul_const]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton 𝕜 x).coeFn_compLp f] with a ha
  rw [ha, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm]

end MeasureTheory.Lp

namespace MeasureTheory

/-- Replacing `f` by the representative of its `Lᵖ` class preserves its integral against `φ`. -/
theorem MemLp.integral_toLp_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Mul E] {p : ℝ≥0∞} {f : α → E}
    (hf : MemLp f p μ) (φ : α → E) :
    ∫ x, hf.toLp f x * φ x ∂μ = ∫ x, f x * φ x ∂μ :=
  integral_congr_ae (hf.coeFn_toLp.mul Filter.EventuallyEq.rfl)

/-- Pairing `L¹(μ; 𝕜)` with an essentially bounded function `F : α → E` (`MemLp F ∞ μ`) via
`k ↦ ∫ u, k u • F u ∂μ` is Lipschitz with constant `lpNorm F ∞ μ`. -/
theorem MemLp.lipschitzWith_integral_L1_smul {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {F : α → E} (hF : MemLp F ∞ μ) :
    LipschitzWith (Real.toNNReal (lpNorm F ∞ μ)) (fun k : Lp 𝕜 1 μ => ∫ u, k u • F u ∂μ) := by
  have hk_int (k : Lp 𝕜 1 μ) : Integrable (fun u => k u • F u) μ :=
    (L1.integrable_coeFn k).smul_of_top_left hF
  refine LipschitzWith.of_dist_le' fun k₁ k₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hk_int k₁) (hk_int k₂)]
  have hsub : ∀ᵐ u ∂μ, k₁ u • F u - k₂ u • F u = (k₁ - k₂) u • F u :=
    (Lp.coeFn_sub k₁ k₂).mono fun u hu => by rw [hu, Pi.sub_apply, sub_smul]
  rw [integral_congr_ae hsub]
  exact (norm_integral_smul_le (L1.integrable_coeFn (k₁ - k₂))
    (ae_le_lpNorm_exponent_top hF)).trans_eq (by rw [← L1.norm_eq_integral_norm, mul_comm])

/-- Pairing `L¹(μ; 𝕜)` with a function `F : α → E` bounded by `C` almost everywhere, via
`k ↦ ∫ u, k u • F u ∂μ`, is `C`-Lipschitz. -/
theorem lipschitzWith_integral_L1_smul_of_norm_le {α 𝕜 E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {F : α → E} (hF : AEStronglyMeasurable F μ) {C : ℝ≥0}
    (hC : ∀ᵐ u ∂μ, ‖F u‖ ≤ C) :
    LipschitzWith C (fun k : Lp 𝕜 1 μ => ∫ u, k u • F u ∂μ) := by
  have hle : eLpNorm F ∞ μ ≤ C := by
    rw [eLpNorm_exponent_top hF]
    simpa using eLpNormEssSup_le_of_ae_bound hC
  obtain ⟨hmem, hnorm⟩ := memLp_and_lpNorm_le_of_eLpNorm_le ENNReal.top_ne_zero
    ENNReal.coe_ne_top hle
  exact hmem.lipschitzWith_integral_L1_smul.weaken (Real.toNNReal_le_iff_le_coe.2 hnorm)

end MeasureTheory
