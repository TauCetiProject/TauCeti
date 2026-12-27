/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Randomized convolutions along parallel lines

A joint spatial and random `Lᵖ` estimate for finitely many convolutions on the line
holds with the same constant along any unit direction in Euclidean space. This lets
one apply one-dimensional Haar estimates in a coordinate separated from zero on a
Whitney cube. The coefficients can be dependent and the random measure need only be
s-finite.

We use `TauCeti.measurePreserving_orthogonalLineEquiv` to apply the estimate on almost
every parallel line.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal Convolution RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {f : E → X}
  {ι Ω 𝕜 : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  [NormedSpace ℝ X] [TopologicalSpace 𝕜] [SMul 𝕜 X] [ContinuousSMul 𝕜 X]

/-- A randomized convolution estimate on the line holds along every unit direction
with the same constant. This includes the infinite exponent. -/
theorem eLpNorm_sum_smul_integral_smul_comp_sub_smul_le_of_convolution
    {K : ι → ℝ → ℝ} (hK : ∀ i, AEStronglyMeasurable (K i) volume)
    {r : ι → Ω → 𝕜} (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    {C : ℝ≥0∞}
    (h : ∀ g : ℝ → X, MemLp g p volume →
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i, r i z.2 • (K i ⋆ g) z.1) p (volume.prod μ) ≤
        C * eLpNorm g p volume)
    {v : E} (hv : ‖v‖ = 1) (hf : MemLp f p volume) :
    eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
      ∫ t : ℝ, K i t • f (z.1 - t • v)) p (volume.prod μ) ≤ C * eLpNorm f p volume := by
  have hg := (hf.aestronglyMeasurable.comp_prod_sub (μ := volume)
    (c := fun t : ℝ ↦ t • v) (by fun_prop)).prod_swap
  have hm (i : ι) : AEStronglyMeasurable
      (fun x ↦ ∫ t : ℝ, K i t • f (x - t • v)) volume :=
    ((hK i).comp_snd.smul hg).integral_prod_right'
  have hs : AEStronglyMeasurable (fun z : E × Ω ↦ ∑ i, r i z.2 •
      ∫ t : ℝ, K i t • f (z.1 - t • v)) (volume.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hr i).comp_snd.smul (hm i).comp_fst
  have hline := measurePreserving_orthogonalLineEquiv v hv
  have hprod : MeasurePreserving
      (fun z : (ℝ ∙ v)ᗮ × ℝ × Ω ↦ (orthogonalLineEquiv v hv (z.1, z.2.1), z.2.2))
      (volume.prod (volume.prod μ)) (volume.prod μ) :=
    (hline.prod (MeasurePreserving.id μ)).comp (measurePreserving_prodAssoc _ _ _).symm
  have hsec := hf.comp_measurePreserving hline
  rw [← eLpNorm_comp_measurePreserving hs hprod,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hline,
    eLpNorm_prod_eq_eLpNorm_eLpNorm (hs.comp_measurePreserving hprod),
    eLpNorm_prod_eq_eLpNorm_eLpNorm hsec.aestronglyMeasurable,
    ← eLpNorm_const_mul_ennreal hsec.aestronglyMeasurable.eLpNorm_prod_right]
  apply eLpNorm_mono_eNorm_ae (hs.comp_measurePreserving hprod).eLpNorm_prod_right
  filter_upwards [hsec.ae_memLp_prod_right] with y hy
  simpa only [eNorm_eq_self, Function.comp_apply,
    orthogonalLineEquiv_apply, convolution_def, ContinuousLinearMap.lsmul_apply,
    sub_smul, ← add_sub_assoc] using h _ hy

end TauCeti
