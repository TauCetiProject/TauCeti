/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Synthesis
public import TauCeti.Analysis.Fourier.STFT.SchroedingerSchwartz
public import TauCeti.Analysis.Fourier.STFT.Schwartz

/-!
# Schwartz functions in Feichtinger's algebra

For Schwartz functions `g` and `f` on a finite-dimensional real inner product space `E`, the
short-time Fourier transform `V_g f` is the restriction of a Schwartz function on phase space
(`TauCeti.TimeFrequencyAnalysis.stftSchwartz_apply`), so it is integrable. With the unit Gaussian
window this says that every Schwartz function lies in Feichtinger's algebra `S₀(E)`, and its norm
there is the `L¹` norm of the Schwartz coefficient `V_γ f`.

Since `f ↦ V_γ f` is continuous from `𝓢(E)` into `𝓢(E × E)` and the `L¹` norm is a continuous
seminorm on `𝓢(E × E)`, the inclusion `𝓢(E) → S₀(E)` is a continuous injective linear map. Its range
contains the time-frequency shifts of the unit Gaussian, which are Schwartz functions, so it is
dense by the density of the span of those shifts.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.integrable_stft_toLp`: `V_g f` is integrable for Schwartz `g`
  and `f`.
* `TauCeti.TimeFrequencyAnalysis.toLp_mem_feichtingerSubmodule`: every Schwartz function lies in
  Feichtinger's algebra.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.ofSchwartz`: the inclusion as a continuous
  linear map, with `norm_ofSchwartz`, `ofSchwartz_injective`, `shift_ofSchwartz_mem_range` and
  `denseRange_ofSchwartz`.

## References

* Hans G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981).
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018), §4.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The short-time Fourier transform of a Schwartz signal against a Schwartz window is integrable
on phase space: it is a Schwartz function on the Hilbert product `WithLp 2 (E × E)`, read in the
ordinary product coordinates. -/
theorem integrable_stft_toLp (g f : 𝓢(E, ℂ)) :
    Integrable (stft (g.toLp 2 volume) (f.toLp 2 volume)) := by
  have h := ((WithLp.volume_preserving_toLp E E).integrable_comp_emb
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toHomeomorph.measurableEmbedding).2
    (stftSchwartz g f).integrable
  exact h.congr (.of_forall fun z ↦ stftSchwartz_apply g f z.1 z.2)

/-- The `L¹` norm of the short-time Fourier transform of a Schwartz signal against a Schwartz
window is that of the Schwartz coefficient on the Hilbert product. -/
theorem integral_norm_stft_toLp (g f : 𝓢(E, ℂ)) :
    ∫ z, ‖stft (g.toLp 2 volume) (f.toLp 2 volume) z‖ = ∫ w, ‖stftSchwartz g f w‖ := by
  rw [← (WithLp.volume_preserving_toLp E E).integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun z ↦ congrArg norm (stftSchwartz_apply g f z.1 z.2).symm)

/-- **Schwartz functions lie in Feichtinger's algebra.** The Gaussian coefficient of a Schwartz
function is integrable on phase space. -/
theorem toLp_mem_feichtingerSubmodule (f : 𝓢(E, ℂ)) :
    f.toLp 2 volume ∈ feichtingerSubmodule E :=
  (mem_feichtingerSubmodule_iff _).2 (integrable_stft_toLp (unitGaussian E) f)

namespace FeichtingerAlgebra

/-- The inclusion of Schwartz functions as a linear map; `ofSchwartz` adds its continuity. -/
private def ofSchwartzₗ : 𝓢(E, ℂ) →ₗ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨f.toLp 2 volume, toLp_mem_feichtingerSubmodule f⟩
  map_add' f g := FeichtingerAlgebra.ext ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add f g)
  map_smul' c f := FeichtingerAlgebra.ext ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c f)

private theorem toL2_ofSchwartzₗ (f : 𝓢(E, ℂ)) : (ofSchwartzₗ f).toL2 = f.toLp 2 volume := (rfl)

private theorem norm_ofSchwartzₗ (f : 𝓢(E, ℂ)) :
    ‖ofSchwartzₗ f‖ = ‖(stftSchwartzLeftCLM (TimeFrequencyAnalysis.unitGaussian E) f).toLp 1‖ := by
  rw [norm_eq_integral_norm_stft, toL2_ofSchwartzₗ, integral_norm_stft_toLp,
    SchwartzMap.norm_toLp_one, stftSchwartzLeftCLM_apply]

/-- **The inclusion of Schwartz space into Feichtinger's algebra** `𝓢(E) → S₀(E)`, as a continuous
linear map. Its norm is the `L¹` norm of the Schwartz coefficient against the unit Gaussian
(`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.norm_ofSchwartz`), and it has dense range
(`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.denseRange_ofSchwartz`). -/
def ofSchwartz : 𝓢(E, ℂ) →L[ℂ] FeichtingerAlgebra E where
  toLinearMap := ofSchwartzₗ
  cont := by
    -- The norm of `ofSchwartzₗ f` is that of the image of `f` under a continuous linear map into
    -- `L¹`, so `ofSchwartzₗ` is continuous at every point.
    let T := SchwartzMap.toLpCLM ℂ ℂ 1 volume ∘L
      stftSchwartzLeftCLM (TimeFrequencyAnalysis.unitGaussian E)
    have h : Continuous (ofSchwartzₗ (E := E)) := continuous_iff_continuousAt.2 fun f ↦
      tendsto_iff_norm_sub_tendsto_zero.2 <|
        (tendsto_iff_norm_sub_tendsto_zero.1 (T.continuous.tendsto f)).congr fun e ↦ by
          rw [← map_sub, ← map_sub, norm_ofSchwartzₗ, ContinuousLinearMap.comp_apply,
            SchwartzMap.toLpCLM_apply]
    exact h

/-- The signal underlying the image of a Schwartz function is its `L²` class. -/
@[simp]
theorem toL2_ofSchwartz (f : 𝓢(E, ℂ)) : (ofSchwartz f).toL2 = f.toLp 2 volume :=
  toL2_ofSchwartzₗ f

/-- The norm in Feichtinger's algebra of a Schwartz function is the `L¹` norm of its Schwartz
Gaussian coefficient on phase space. -/
theorem norm_ofSchwartz (f : 𝓢(E, ℂ)) :
    ‖ofSchwartz f‖ = ∫ w, ‖stftSchwartz (TimeFrequencyAnalysis.unitGaussian E) f w‖ := by
  rw [norm_eq_integral_norm_stft, toL2_ofSchwartz, integral_norm_stft_toLp]

/-- The inclusion of Schwartz space into Feichtinger's algebra is injective. -/
theorem ofSchwartz_injective : Function.Injective (ofSchwartz (E := E)) := fun f g h ↦
  SchwartzMap.injective_toLp two_ne_zero volume (by simpa using congrArg toL2 h)

/-- The unit Gaussian of Feichtinger's algebra is the image of the Schwartz unit Gaussian. -/
@[simp]
theorem ofSchwartz_unitGaussian :
    ofSchwartz (TimeFrequencyAnalysis.unitGaussian E) = unitGaussian E :=
  FeichtingerAlgebra.ext (by rw [toL2_ofSchwartz, toL2_unitGaussian])

/-- Every time-frequency shift of a Schwartz function is the image of a Schwartz function. -/
theorem shift_ofSchwartz_mem_range (z : E × E) (f : 𝓢(E, ℂ)) :
    shift z (ofSchwartz f) ∈ Set.range (ofSchwartz (E := E)) :=
  ⟨_, FeichtingerAlgebra.ext (by rw [toL2_ofSchwartz, toL2_shift, toL2_ofSchwartz, shift_toLp])⟩

/-- **Density of Schwartz functions in Feichtinger's algebra.** The inclusion `𝓢(E) → S₀(E)` has
dense range: its range is a subspace containing the time-frequency shifts of the unit Gaussian,
whose linear span is dense. -/
theorem denseRange_ofSchwartz : DenseRange (ofSchwartz (E := E)) := by
  refine (dense_span_range_shift (unitGaussian_ne_zero E)).mono ?_
  have hspan : Submodule.span ℂ (Set.range fun z ↦ shift z (unitGaussian E)) ≤
      LinearMap.range (ofSchwartz (E := E) : 𝓢(E, ℂ) →ₗ[ℂ] FeichtingerAlgebra E) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    rw [← ofSchwartz_unitGaussian]
    exact shift_ofSchwartz_mem_range z _
  exact hspan

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis
