/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Integral
public import Mathlib.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Integrating randomized Fourier estimates

A common randomized estimate for parameterized families of symbols passes to their
integrals. Each summand may have its own symbol. The bound is the integral of the common
family bounds, without a factor depending on the number of summands. Operator-norm strong
measurability and an integrable uniform frequency majorant justify the Fourier interchange.
Joint measurability uses `aestronglyMeasurable_uncurry_fourierInv_symbol_apply` from
`TauCeti.Analysis.Fourier.Multiplier.Integral`, composed with the spatial projection to
include the phase variable.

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
  {μ : Measure α} [SFinite μ] {ρ : Measure (ι → Circle)} [SFinite ρ]

/-- Integrating a family of finite randomized Fourier estimates preserves its bound.
The symbols and their integrable frequency majorant may differ between the summands.
The phase measure may be any s-finite law, including correlated phases. The exponent may be
infinite. Symbol domination is only required almost everywhere jointly in the parameter and
frequency. -/
theorem eLpNorm_sum_fourierInv_integral_symbol_apply_le
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (m : ι → α → V → X →L[ℂ] Y)
    (hm : ∀ i, StronglyMeasurable (Function.uncurry (m i)))
    (B : ι → α → ℝ) (hB : ∀ i, Integrable (B i) μ)
    (hb : ∀ i, ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B i z.1)
    (g : ι → V → X) (hg : ∀ i, Integrable (g i))
    {K : α → ℝ≥0∞}
    (hbound : ∀ᵐ t ∂μ,
      eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1) p
          (volume.prod ρ) ≤ K t) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (∫ t, m i t ξ ∂μ) (g i ξ)) z.1) p
        (volume.prod ρ) ≤ ∫⁻ t, K t ∂μ := by
  classical
  let F (z : V × (ι → Circle)) (t : α) :=
    ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1
  have hi (i : ι) (x : V) :
      Integrable (fun t ↦ 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) x) μ := by
    simpa only [Real.fourierInv_eq, Circle.smul_def] using
      ((hg i).fourierChar_smul_symbol_apply
        (fun y ↦ (continuous_eval_const y).comp_aestronglyMeasurable (hm i).aestronglyMeasurable)
        (hB i) (hb i) x).integral_prod_left
  have hF : AEStronglyMeasurable (Function.uncurry F)
      ((volume.prod ρ).prod μ) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hphase : StronglyMeasurable
        (fun z : (V × (ι → Circle)) × α ↦ (z.1.2 i : ℂ)) := by fun_prop
    have hmi := aestronglyMeasurable_uncurry_fourierInv_symbol_apply
      (μ := μ) (hm i) (hg i).aestronglyMeasurable
    have hq : QuasiMeasurePreserving
        (fun z : (V × (ι → Circle)) × α ↦ (z.1.1, z.2))
        ((volume.prod ρ).prod μ) (volume.prod μ) :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure V)) (ν := ρ)).prodMap
        (QuasiMeasurePreserving.id μ)
    have hcomp := hmi.comp_quasiMeasurePreserving hq
    exact hphase.aestronglyMeasurable.smul hcomp
  have heq : (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (∫ t, m i t ξ ∂μ) (g i ξ)) z.1) =
      fun z ↦ ∫ t, F z t ∂μ := by
    ext z
    simp_rw [(hm _).fourierInv_integral_symbol_apply (hB _) (hb _) (hg _), ← integral_smul]
    exact (integral_finsetSum _ fun i _ ↦ (hi i z.1).smul (z.2 i : ℂ)).symm
  rw [heq]
  calc
    _ ≤ eLpNorm (fun z ↦ eLpNorm (F z) 1 μ) p (volume.prod ρ) := by
      apply eLpNorm_mono_eNorm_ae hF.integral_prod_right'
      filter_upwards [hF.prodMk_left] with z hz
      simpa only [Function.uncurry_apply_pair,
        eLpNorm_one_eq_lintegral_eNorm (f := F z) hz, eNorm_eq_self] using
        eNorm_integral_le_lintegral_eNorm (μ := μ) (F z)
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun z ↦ F z t) p (volume.prod ρ)) 1 μ :=
      eLpNorm_eLpNorm_swap_le hF.prod_swap hp
    _ = ∫⁻ t, eLpNorm (fun z ↦ F z t) p (volume.prod ρ) ∂μ := by
      simpa only [eNorm_eq_self] using
        eLpNorm_one_eq_lintegral_eNorm
          (f := fun t ↦ eLpNorm (fun z ↦ F z t) p (volume.prod ρ))
          hF.prod_swap.eLpNorm_prod_right
    _ ≤ _ := lintegral_mono_ae hbound

end TauCeti
