/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Integral
public import Mathlib.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Integrating randomized Fourier estimates

A common randomized estimate for parameterized families of symbols passes to their
integrals. Each summand may have its own symbol. The bound is the integral of the common
family bounds, without a factor depending on the number of summands. Operator-norm strong
measurability and an integrable uniform frequency majorant justify the Fourier interchange.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {ι α V X Y : Type*} [Fintype ι] [MeasurableSpace α]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {μ : Measure α} [SFinite μ] {ν : Measure Circle} [SigmaFinite ν]

/-- Integrating a family of finite randomized Fourier estimates preserves its bound.
The symbols and their integrable frequency majorant may differ between the summands.
The phase measure need not be invariant. The exponent is finite. -/
theorem eLpNorm_sum_fourierInv_integral_symbol_apply_le
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (m : ι → α → V → X →L[ℂ] Y)
    (hm : ∀ i, StronglyMeasurable (Function.uncurry (m i)))
    (B : ι → α → ℝ) (hB : ∀ i, Integrable (B i) μ)
    (hb : ∀ i t ξ, ‖m i t ξ‖ ≤ B i t)
    (g : ι → V → X) (hg : ∀ i, Integrable (g i))
    {K : α → ℝ≥0∞}
    (hbound : ∀ᵐ t ∂μ,
      eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤ K t) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (∫ t, m i t ξ ∂μ) (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤ ∫⁻ t, K t ∂μ := by
  classical
  let F (z : V × (ι → Circle)) (t : α) :=
    ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1
  have hi (i : ι) (x : V) :
      Integrable (fun t ↦ 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) x) μ := by
    have hprod : Integrable (fun z : α × V ↦ m i z.1 z.2 (g i z.2))
        (μ.prod volume) := by
      refine ((hB i).mul_prod (hg i).norm).mono'
        ((hm i).aestronglyMeasurable_prod_clm_apply (hg i).aestronglyMeasurable) ?_
      exact .of_forall fun z ↦ (m i z.1 z.2).le_of_opNorm_le (hb i z.1 z.2) _
    simpa only [Real.fourierInv_eq, Circle.smul_def] using
      (hprod.fourierChar_smul (φ := fun z : α × V ↦ ⟪z.2, x⟫)
        (by fun_prop)).integral_prod_left
  have hF : AEStronglyMeasurable (Function.uncurry F)
      ((volume.prod (Measure.pi fun _ : ι ↦ ν)).prod μ) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hmi : StronglyMeasurable
        (fun z : ((V × (ι → Circle)) × α) × V ↦ m i z.1.2 z.2) :=
      (hm i).comp_measurable (measurable_fst.snd.prodMk measurable_snd)
    have hdata := hmi.aestronglyMeasurable_prod_clm_apply
      (μ := (volume.prod (Measure.pi fun _ : ι ↦ ν)).prod μ)
      (A := fun (z : (V × (ι → Circle)) × α) ξ ↦ m i z.2 ξ) (hg i).aestronglyMeasurable
    have hchar : Continuous
        (fun z : V × V ↦ (𝐞 ⟪z.1, z.2⟫ : ℂ)) := by fun_prop
    have hphase : StronglyMeasurable
        (fun z : (V × (ι → Circle)) × α ↦ (z.1.2 i : ℂ)) := by fun_prop
    have he : StronglyMeasurable
        (fun z : ((V × (ι → Circle)) × α) × V ↦ (𝐞 ⟪z.2, z.1.1.1⟫ : ℂ)) :=
      (hchar.measurable.comp (measurable_snd.prodMk measurable_fst.fst.fst)).stronglyMeasurable
    simpa only [F, Real.fourierInv_eq, Circle.smul_def, Pi.smul_apply', Pi.smul_def',
      Function.comp_apply] using
      hphase.aestronglyMeasurable.smul
        ((he.aestronglyMeasurable.smul hdata).integral_prod_right')
  have heq : (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (∫ t, m i t ξ ∂μ) (g i ξ)) z.1) =
      fun z ↦ ∫ t, F z t ∂μ := by
    ext z
    simp_rw [fourierInv_integral_symbol_apply (hm _) (hB _) (hb _) (hg _), ← integral_smul]
    exact (integral_finsetSum _ fun i _ ↦ (hi i z.1).smul (z.2 i : ℂ)).symm
  rw [heq]
  exact (eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF hp hp_top).trans
    (lintegral_mono_ae hbound)

end TauCeti
