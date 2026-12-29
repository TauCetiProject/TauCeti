/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Prod.AESection

/-!
# Integrability and Fubini for a weighted marginal

For an a.e. strongly measurable real or complex kernel without cancellation in relevant sections,
integrability of the marginal acting on a vector-valued test gives integrability on the product.
The phase can vary between sections. The test need not be measurable where the marginal vanishes.

For s-finite measures, one may then exchange the two integrals. This extends the half-line
average theorem
`TauCeti.integral_smul_eq_setIntegral_Ioi_integral_smul` in `RpowLaplace`. It also applies
to the compensated Gaussian representation of the logarithmic and power kernels.
-/

public section

open MeasureTheory in
/-- For product-almost every `(x, y)`, if `K (x, ·)` vanishes `ν`-almost everywhere,
then `K (x, y) = 0`. -/
theorem AEMeasurable.ae_eq_zero_of_ae_eq_zero_section
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Zero Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} {ν : Measure Y} {K : X × Y → Z} (hK : AEMeasurable K (μ.prod ν)) :
    ∀ᵐ p ∂μ.prod ν, Function.curry K p.1 =ᵐ[ν] 0 → K p = 0 := by
  by_cases hν : SFinite ν
  case neg => simp [Measure.prod_eq_zero_of_not_sfinite hν]
  let g := hK.mk K
  have h : ∀ᵐ p ∂μ.prod ν, Function.curry g p.1 =ᵐ[ν] 0 → g p = 0 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (.of_forall fun x ↦ ?_)
    · have he : MeasurableSet {p | g p = 0} := hK.measurable_mk (measurableSet_singleton 0)
      have hm := TauCeti.measurableSet_setOfPred_ae (ν := ν) (P := fun x y ↦ g (x, y) = 0) he
      exact (hm.preimage measurable_fst).imp he
    · dsimp only
      exact Filter.eventually_imp_distrib_left.mpr fun hx ↦ hx
  have he := Measure.ae_ae_eq_curry_of_prod hK.ae_eq_mk
  filter_upwards [hK.ae_eq_mk, h, Measure.quasiMeasurePreserving_fst.ae he] with p hp h₀ hx hK₀
  exact hp.trans (h₀ (hx.symm.trans hK₀))

namespace MeasureTheory

namespace AEStronglyMeasurable

/-- Let `K` be a real or complex kernel, a.e. strongly measurable for the product measure.
For almost every `x` with `f x ≠ 0`, suppose that `K x` is integrable and the norm of its
integral equals the integral of its norm.
Then integrability of the marginal acting on `f` implies integrability of `K x y • f x`
on the product. If `ν` is not s-finite, Mathlib defines `μ.prod ν` to be zero. -/
theorem integrable_uncurry_smul_of_integrable_integral_smul
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {K : X → Y → 𝕜} {f : X → E}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    (hi : ∀ᵐ x ∂μ, f x ≠ 0 → Integrable (K x) ν)
    (ha : ∀ᵐ x ∂μ, f x ≠ 0 → ‖∫ y, K x y ∂ν‖ = ∫ y, ‖K x y‖ ∂ν)
    (hf : Integrable (fun x ↦ (∫ y, K x y ∂ν) • f x) μ) :
    Integrable (Function.uncurry fun x y ↦ K x y • f x) (μ.prod ν) := by
  by_cases hν : SFinite ν
  case neg => simp [Measure.prod_eq_zero_of_not_sfinite hν]
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ K x y • f x) (μ.prod ν) := by
    have h := hK.integral_prod_right'.inv₀.smul hf.aestronglyMeasurable
    refine (hK.smul h.comp_fst).congr ?_
    filter_upwards [hK.aemeasurable.ae_eq_zero_of_ae_eq_zero_section,
      Measure.quasiMeasurePreserving_fst.ae (hi.and ha)] with ⟨x, y⟩ hxy hx
    simp only [Pi.smul_apply', Pi.inv_apply, Function.uncurry_apply_pair]
    by_cases hfx : f x = 0
    · simp [hfx]
    by_cases hx0 : (∫ y, K x y ∂ν) = 0
    · have hzero : (∫ y, ‖K x y‖ ∂ν) = 0 := by
        rw [← hx.2 hfx, hx0, norm_zero]
      have he := (integral_eq_zero_iff_of_nonneg (fun t ↦ norm_nonneg (K x t))
        (hx.1 hfx).norm).mp hzero
      have hKy : K x y = 0 := hxy (he.mono fun _ ht ↦ norm_eq_zero.mp ht)
      rw [hKy, zero_smul, zero_smul]
    · rw [inv_smul_smul₀ hx0]
  refine (integrable_prod_iff hmeas).mpr ⟨?_, hf.norm.congr ?_⟩
  · filter_upwards [hi] with x hx
    by_cases h : f x = 0
    · simp [h]
    exact (hx h).smul_const (f x)
  · filter_upwards [ha] with x hx
    by_cases h : f x = 0
    · simp [h]
    simp only [Function.uncurry_apply_pair, norm_smul, hx h, integral_mul_const]

end AEStronglyMeasurable

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] {f : X → E}

/-- Exchange the integral of a scalar marginal acting on a test with the integral of the
pairings, assuming integrability of the joint action. No sign condition is needed. -/
theorem Integrable.integral_smul_eq_integral_integral_smul
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {K : X → Y → 𝕜}
    (h : Integrable (Function.uncurry fun x y ↦ K x y • f x) (μ.prod ν)) :
    ∫ x, (∫ y, K x y ∂ν) • f x ∂μ = ∫ y, ∫ x, K x y • f x ∂μ ∂ν := by
  by_cases hE : CompleteSpace E
  · rw [← integral_integral_swap h]
    simp_rw [integral_smul_const]
  · simp [integral_of_not_completeSpace hE]

/-- Fubini for a real or complex kernel without cancellation in almost every section where
the test is nonzero. It suffices to check integrability of the marginal acting on the test. -/
theorem AEStronglyMeasurable.integral_smul_eq_integral_integral_smul
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {K : X → Y → 𝕜}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    (hi : ∀ᵐ x ∂μ, f x ≠ 0 → Integrable (K x) ν)
    (ha : ∀ᵐ x ∂μ, f x ≠ 0 → ‖∫ y, K x y ∂ν‖ = ∫ y, ‖K x y‖ ∂ν)
    (hf : Integrable (fun x ↦ (∫ y, K x y ∂ν) • f x) μ) :
    ∫ x, (∫ y, K x y ∂ν) • f x ∂μ = ∫ y, ∫ x, K x y • f x ∂μ ∂ν :=
  Integrable.integral_smul_eq_integral_integral_smul
    (hK.integrable_uncurry_smul_of_integrable_integral_smul hi ha hf)

end MeasureTheory
