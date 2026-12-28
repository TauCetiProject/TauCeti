/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability from a weighted marginal

For a measurable real kernel with no cancellation in each relevant section, integrability of the
marginal acting on a vector-valued test gives integrability on the product. The sign
can vary between sections. The test need not be measurable where the marginal vanishes.

The argument extends the product step of Tau Ceti’s half-line average theorem
`TauCeti.integral_smul_eq_setIntegral_Ioi_integral_smul` in `RpowLaplace`. It also applies
to the compensated Gaussian representation of the logarithmic and power kernels.
-/

public section

open MeasureTheory

namespace TauCeti

/-- Let `K` be a jointly measurable real kernel. For almost every `x` with `f x ≠ 0`, suppose
that `K x` is integrable and the absolute value of its integral equals the integral of its
absolute value.
Then integrability of the marginal acting on `f` implies integrability of `K x y • f x`
on the product. Only the measure in the integrated variable needs to be s-finite. -/
theorem integrable_uncurry_smul_of_integrable_integral_smul
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {K : X → Y → ℝ} {f : X → E} (hK : Measurable (Function.uncurry K))
    (hi : ∀ᵐ x ∂μ, f x ≠ 0 → Integrable (K x) ν)
    (ha : ∀ᵐ x ∂μ, f x ≠ 0 → |∫ y, K x y ∂ν| = ∫ y, |K x y| ∂ν)
    (hf : Integrable (fun x ↦ (∫ y, K x y ∂ν) • f x) μ) :
    Integrable (Function.uncurry fun x y ↦ K x y • f x) (μ.prod ν) := by
  -- Detect null sections using only the kernel, since the test need not be measurable.
  have hz : ∀ᵐ p ∂μ.prod ν, K p.1 =ᵐ[ν] 0 → K p.1 p.2 = 0 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (.of_forall fun x ↦ ?_)
    · have h := measurableSet_eq_fun hK (measurable_const (a := 0))
      have hm := measurable_measure_prodMk_left (ν := ν) h.compl
      exact ((measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).mem.imp h.mem).setOf
    · dsimp only
      apply Filter.eventually_imp_distrib_left.mpr
      exact fun h ↦ h
  have hk : Measurable (fun x ↦ ∫ y, K x y ∂ν) :=
    hK.stronglyMeasurable.integral_prod_right.measurable
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ K x y • f x) (μ.prod ν) := by
    have h := hk.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable
    refine (hK.aestronglyMeasurable.smul h.comp_fst).congr ?_
    filter_upwards [hz, Measure.quasiMeasurePreserving_fst.ae (hi.and ha)] with ⟨x, y⟩ hxy hx
    simp only [Pi.smul_apply', Pi.inv_apply, Function.uncurry_apply_pair]
    by_cases hfx : f x = 0
    · simp [hfx]
    by_cases hx0 : (∫ y, K x y ∂ν) = 0
    · have hzero : (∫ y, |K x y| ∂ν) = 0 := by
        rw [← hx.2 hfx, hx0, abs_zero]
      have he := (integral_eq_zero_iff_of_nonneg (fun t ↦ abs_nonneg (K x t))
        (hx.1 hfx).abs).mp hzero
      rw [hxy (he.mono fun _ ht ↦ abs_eq_zero.mp ht), zero_smul, zero_smul]
    · rw [inv_smul_smul₀ hx0]
  refine (integrable_prod_iff hmeas).mpr ⟨?_, hf.norm.congr ?_⟩
  · filter_upwards [hi] with x hx
    by_cases h : f x = 0
    · simp [h]
    exact (hx h).smul_const (f x)
  · filter_upwards [ha] with x hx
    by_cases h : f x = 0
    · simp [h]
    simp only [Function.uncurry_apply_pair, norm_smul, Real.norm_eq_abs, hx h, integral_mul_const]

end TauCeti
