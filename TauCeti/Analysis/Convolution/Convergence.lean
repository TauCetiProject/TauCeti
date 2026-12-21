/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
-- Proof-only: `convolutionExists_of_ae_norm_le_of_integrable` and `L¹` integral convergence.
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
-- Proof-only: dominated convergence for continuity of parameter-dependent integrals.

/-!
# Pointwise convergence and continuity of convolutions with bounded kernels

For an essentially bounded kernel `k` on an additive group `G` with a left- and negation-invariant
measure `μ`:

* if `f i → g` in `L¹(μ)`, then `(k ⋆ f i) y → (k ⋆ g) y` at every point `y`
  (`TauCeti.tendsto_convolution_of_tendsto_lintegral`,
  `TauCeti.tendsto_eNorm_convolution_of_tendsto_lintegral`);
* if `k` is continuous and bounded and `f` is integrable, then `k ⋆ f` is continuous
  (`TauCeti.continuous_convolution_of_continuous_norm_le_of_integrable`).

## Main declarations

* `TauCeti.tendsto_convolution_of_tendsto_lintegral`: pointwise convergence of `(k ⋆ f i) y`
  under `L¹` convergence of `f i → g`.
* `TauCeti.tendsto_eNorm_convolution_of_tendsto_lintegral`: extended-norm version of pointwise
  convergence under `L¹` convergence.
* `TauCeti.continuous_convolution_of_continuous_norm_le_of_integrable`: continuity of `k ⋆ f`
  for a continuous bounded kernel `k` and integrable `f`.
-/

public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

section Convergence

variable {G 𝕜 F ι : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
  {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

/-- Pointwise convergence of convolutions `(k ⋆ f i) y → (k ⋆ g) y` when `k` is essentially
bounded and `f i → g` in `L¹(μ)`. -/
theorem tendsto_convolution_of_tendsto_lintegral {l : Filter ι} {k : G → 𝕜} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M)
    {f : ι → G → F} {g : G → F} (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0)) (y : G) :
    Tendsto (fun i => (k ⋆[lsmul 𝕜 𝕜, μ] f i) y) l (𝓝 ((k ⋆[lsmul 𝕜 𝕜, μ] g) y)) := by
  simp only [convolution_def, lsmul_apply]
  refine MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub (s := Set.univ) hk
    (ae_of_all _ fun _ h => (h (Set.mem_univ _)).elim)
    (hf.mono fun i hi =>
      convolutionExists_of_ae_norm_le_of_integrable (lsmul 𝕜 𝕜) hk_meas hk hi y)
    (convolutionExists_of_ae_norm_le_of_integrable (lsmul 𝕜 𝕜) hk_meas hk hg y).aestronglyMeasurable
    ?_
  simp only [Measure.restrict_univ]
  exact htend.congr fun i => (lintegral_sub_left_eq_self (fun z => ‖f i z - g z‖ₑ) y).symm

/-- Pointwise convergence of `‖(k ⋆ f i) y‖ₑ → ‖(k ⋆ g) y‖ₑ` when `k` is essentially
bounded and `f i → g` in `L¹(μ)`. -/
theorem tendsto_eNorm_convolution_of_tendsto_lintegral {l : Filter ι} {k : G → 𝕜} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M)
    {f : ι → G → F} {g : G → F} (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0)) (y : G) :
    Tendsto (fun i => ‖(k ⋆[lsmul 𝕜 𝕜, μ] f i) y‖ₑ) l (𝓝 ‖(k ⋆[lsmul 𝕜 𝕜, μ] g) y‖ₑ) :=
  (continuous_eNorm.tendsto _).comp
    (tendsto_convolution_of_tendsto_lintegral hk_meas hk hf hg htend y)

end Convergence

section Continuity

variable {G 𝕜 E E' F : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [FirstCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MeasurableAdd G] [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F]

/-- The convolution `k ⋆[L, μ] f` of a continuous bounded kernel `k` with an integrable
function `f` is continuous. -/
theorem continuous_convolution_of_continuous_norm_le_of_integrable
    [SecondCountableTopologyEither G E] (L : E →L[𝕜] E' →L[𝕜] F)
    {k : G → E} {M : ℝ} (hk_cont : Continuous k) (hk : ∀ z, ‖k z‖ ≤ M)
    {f : G → E'} (hf : Integrable f μ) :
    Continuous (k ⋆[L, μ] f) := by
  rw [← convolution_flip]
  refine continuous_iff_continuousAt.2 fun x₀ => continuousAt_of_dominated
    (Eventually.of_forall fun x =>
      (L.flip.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
        (hk_cont.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable))
    (Eventually.of_forall fun x => Eventually.of_forall fun t => ?_)
    (hf.norm.const_mul (‖L‖ * M))
    (Eventually.of_forall fun t =>
      (((L.flip (f t)).continuous.comp
        (hk_cont.comp (continuous_id.sub continuous_const))).continuousAt))
  calc ‖L.flip (f t) (k (x - t))‖
      = ‖L (k (x - t)) (f t)‖ := rfl
    _ ≤ ‖L‖ * ‖k (x - t)‖ * ‖f t‖ := L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * M * ‖f t‖ := by gcongr; exact hk (x - t)

end Continuity

end TauCeti
