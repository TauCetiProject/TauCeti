/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# `Lʳ` seminorms of tensor products on `L²` products

For finite-dimensional real inner product spaces `U` and `V`, the volume on `WithLp 2 (U × V)` is
the image of the product of the volumes. This file computes the `Lʳ` seminorm of a tensor product
`(x, y) ↦ g x • f y` on `WithLp 2 (U × V)` as `‖g‖_r ‖f‖_r` (`TauCeti.eLpNorm_withLp_prod_smul`),
from the corresponding identity `TauCeti.eLpNorm_prod_smul` for product measures.
-/

public section

open MeasureTheory WithLp
open scoped ENNReal

variable {U V 𝕜 ε : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace 𝕜] [TopologicalSpace ε] [SMul 𝕜 ε] [ContinuousSMul 𝕜 ε]
  {g : U → 𝕜} {f : V → ε}

/-- **The `Lʳ` seminorm of a tensor product on `WithLp 2 (U × V)`.** The `Lʳ` seminorm of
`(x, y) ↦ g x • f y` is `‖g‖_r ‖f‖_r`, for every exponent `r`. -/
theorem TauCeti.eLpNorm_withLp_prod_smul [ContinuousENorm 𝕜] [ContinuousENorm ε]
    [ENormSMulClass 𝕜 ε] (hg : AEStronglyMeasurable g volume)
    (hf : AEStronglyMeasurable f volume) (r : ℝ≥0∞) :
    eLpNorm (fun z : WithLp 2 (U × V) ↦ g z.fst • f z.snd) r volume =
      eLpNorm g r volume * eLpNorm f r volume := by
  rw [← eLpNorm_comp_measurePreserving (hg.withLp_prod_smul hf) (volume_preserving_toLp U V),
    Measure.volume_eq_prod]
  simpa only [Function.comp_def, WithLp.toLp_fst, WithLp.toLp_snd] using eLpNorm_prod_smul hg hf

variable {f : U → ε} {g : V → 𝕜}

/-- The tensor seminorm formula with the scalar factor in the second variable. -/
theorem TauCeti.eLpNorm_withLp_prod_smul_right [ContinuousENorm 𝕜] [ContinuousENorm ε]
    [ENormSMulClass 𝕜 ε] (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (r : ℝ≥0∞) :
    eLpNorm (fun z : WithLp 2 (U × V) ↦ g z.snd • f z.fst) r volume =
      eLpNorm f r volume * eLpNorm g r volume := by
  have hm : AEStronglyMeasurable (fun z : U × V ↦ g z.2 • f z.1)
      (volume.prod volume) := hg.comp_snd.smul hf.comp_fst
  have hm' : AEStronglyMeasurable
      (fun z : WithLp 2 (U × V) ↦ g z.snd • f z.fst) volume := by
    simpa only [Function.comp_def, ofLp_fst, ofLp_snd] using
      hm.comp_measurePreserving (volume_preserving_ofLp U V)
  rw [← eLpNorm_comp_measurePreserving hm' (volume_preserving_toLp U V),
    Measure.volume_eq_prod]
  have hs := eLpNorm_comp_measurePreserving (p := r) hm Measure.measurePreserving_swap
  simpa only [Function.comp_def, toLp_fst, toLp_snd, Prod.fst_swap, Prod.snd_swap,
    eLpNorm_prod_smul hg hf, mul_comm] using hs.symm
