/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging on a probability product

Integrating along the probability factor maps the `L¹` and `L∞` spaces of a product
to the corresponding spaces of its first factor. This is the endpoint operator for
averaging on real interpolation spaces.

## Main declarations

* `MeasureTheory.Lp.averageProduct`: the bounded linear endpoint averaging map.
* `MeasureTheory.Lp.coeFn_averageProduct`: its slice integral formula.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 6.6.
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [IsProbabilityMeasure ν] {f : α × β → E}

omit [NormedSpace ℝ E] [SFinite μ] in
/-- A function in `L∞` on a product with a probability measure has integrable slices a.e. -/
theorem MemLp.ae_integrable_prodMk_left_of_top (hf : MemLp f ∞ (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  have hfin : eLpNormEssSup f (μ.prod ν) ≠ ∞ :=
    (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top).ne
  have hb : ∀ᵐ z ∂(μ.prod ν), ‖f z‖ₑ ≤ eLpNormEssSup f (μ.prod ν) :=
    ae_le_eLpNormEssSup
  have hb' : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖f (x, y)‖ₑ ≤ eLpNormEssSup f (μ.prod ν) :=
    Measure.ae_ae_of_ae_prod hb
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hb'] with x hx hbd
  refine ⟨hx, HasFiniteIntegral.of_bounded (C := (eLpNormEssSup f (μ.prod ν)).toReal) ?_⟩
  filter_upwards [hbd] with y hy
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (by simpa only [ofReal_norm] using hy)

omit [SFinite μ] in
/-- Averaging in the second coordinate of a probability product contracts the `L∞` seminorm. -/
theorem eLpNorm_integral_prod_right_top_le (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) ∞ μ ≤ eLpNorm f ∞ (μ.prod ν) := by
  rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hf.integral_prod_right']
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hb : ∀ᵐ z ∂(μ.prod ν), ‖f z‖ₑ ≤ eLpNormEssSup f (μ.prod ν) :=
    ae_le_eLpNormEssSup
  have hb' : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖f (x, y)‖ₑ ≤ eLpNormEssSup f (μ.prod ν) :=
    Measure.ae_ae_of_ae_prod hb
  filter_upwards [hb'] with x hx
  calc
    ‖∫ y, f (x, y) ∂ν‖ₑ ≤ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ _ : β, eLpNormEssSup f (μ.prod ν) ∂ν := lintegral_mono_ae hx
    _ = _ := by simp

omit [SFinite μ] in
/-- Integrating in the second coordinate contracts the `L¹` seminorm. -/
theorem eLpNorm_integral_prod_right_one_le (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) 1 μ ≤ eLpNorm f 1 (μ.prod ν) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.integral_prod_right',
    eLpNorm_one_eq_lintegral_eNorm hf, lintegral_prod _ hf.eNorm]
  exact lintegral_mono fun x ↦ eNorm_integral_le_lintegral_eNorm _

variable {q : ℝ≥0∞}

omit [SFinite μ] in
/-- Slice integrals along the probability factor have the endpoint `Lᵖ` bound. -/
private theorem memLp_average (hq : q = 1 ∨ q = ∞) {f : α × β → E}
    (hf : MemLp f q (μ.prod ν)) : MemLp (fun x ↦ ∫ y, f (x, y) ∂ν) q μ := by
  apply memLp_iff.2
  rcases hq with rfl | rfl
  · exact (eLpNorm_integral_prod_right_one_le hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top
  · exact (eLpNorm_integral_prod_right_top_le hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top

omit [NormedSpace ℝ E] in
private theorem MemLp.ae_integrable_prodMk_left_of_endpoint (hq : q = 1 ∨ q = ∞)
    {f : α × β → E} (hf : MemLp f q (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  rcases hq with rfl | rfl
  · exact (memLp_one_iff_integrable.1 hf).prod_right_ae
  · exact hf.ae_integrable_prodMk_left_of_top

omit [SFinite μ] in
private theorem average_congr_ae {f g : α × β → E} (h : f =ᵐ[μ.prod ν] g) :
    (fun x ↦ ∫ y, f (x, y) ∂ν) =ᵐ[μ] fun x ↦ ∫ y, g (x, y) ∂ν :=
  (Measure.ae_ae_eq_curry_of_prod h).mono fun _ h' ↦ integral_congr_ae h'

/-- Integrating the probability factor defines a contractive averaging map at both Lebesgue
endpoints, `L¹` and `L∞`. -/
def Lp.averageProduct [Fact (1 ≤ q)] (hq : q = 1 ∨ q = ∞) :
    Lp E q (μ.prod ν) →L[ℝ] Lp E q μ := by
  let A (f : Lp E q (μ.prod ν)) : Lp E q μ :=
    (memLp_average hq (Lp.memLp f)).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)
  have hA (f : Lp E q (μ.prod ν)) : (⇑(A f)) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν :=
    (memLp_average hq (Lp.memLp f)).coeFn_toLp
  let L : Lp E q (μ.prod ν) →ₗ[ℝ] Lp E q μ :=
    { toFun := A
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hA (f + g), hA f, hA g, Lp.coeFn_add (A f) (A g),
          average_congr_ae (Lp.coeFn_add f g),
          (Lp.memLp f).ae_integrable_prodMk_left_of_endpoint hq,
          (Lp.memLp g).ae_integrable_prodMk_left_of_endpoint hq]
          with x hfg hf hg hadd hsum hfi hgi
        rw [hfg, hadd, Pi.add_apply, hf, hg, hsum]
        exact integral_add hfi hgi
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [hA (c • f), hA f, Lp.coeFn_smul c (A f),
          average_congr_ae (Lp.coeFn_smul c f)] with x hcf hf hsmul hsum
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hsum]
        exact integral_smul c (fun y ↦ f (x, y)) }
  apply L.mkContinuous 1
  intro f
  simp only [one_mul, L, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
  rw [eLpNorm_congr_ae (hA f)]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  rcases hq with hq | hq
  · subst q
    exact eLpNorm_integral_prod_right_one_le (Lp.memLp f).aestronglyMeasurable
  · subst q
    exact eLpNorm_integral_prod_right_top_le (Lp.memLp f).aestronglyMeasurable

/-- The averaged function is represented almost everywhere by the Bochner integral of the slice. -/
theorem Lp.coeFn_averageProduct [Fact (1 ≤ q)] (hq : q = 1 ∨ q = ∞)
    (f : Lp E q (μ.prod ν)) :
    ⇑(averageProduct hq f) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν := by
  unfold averageProduct
  exact (memLp_average hq (Lp.memLp f)).coeFn_toLp

theorem Lp.norm_averageProduct_le [Fact (1 ≤ q)] (hq : q = 1 ∨ q = ∞)
    (f : Lp E q (μ.prod ν)) : ‖averageProduct hq f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_averageProduct hq f)]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  rcases hq with hq | hq
  · subst q
    exact eLpNorm_integral_prod_right_one_le (Lp.memLp f).aestronglyMeasurable
  · subst q
    exact eLpNorm_integral_prod_right_top_le (Lp.memLp f).aestronglyMeasurable

end MeasureTheory
