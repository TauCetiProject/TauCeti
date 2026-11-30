/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.Complex.Herglotz
import TauCeti.Analysis.Complex.Pick.Herglotz.Normalization
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak convergence of finite circle measures from their Herglotz transforms

A finite circle measure is determined by its Herglotz transform in the disc.
Pointwise convergence of the transforms to the transform of a finite measure
therefore implies weak convergence. The value at zero controls masses, and
compactness yields convergent cluster measures.
-/

public section

open Complex MeasureTheory Metric Set Filter
open scoped Topology

namespace TauCeti

/-- A finite circle measure is determined by its Herglotz transform on the unit disc. -/
theorem _root_.MeasureTheory.Measure.ext_of_herglotzTransform_eq {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z ∈ ball (0 : ℂ) 1, μ.herglotzTransform z = ν.herglotzTransform z) : μ = ν := by
  have him (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      μ.real {1} * z.im +
          upperHalfPlanePoissonIntegral μ.cayleyPushforward.withPoissonDensityInv z =
        ν.real {1} * z.im +
          upperHalfPlanePoissonIntegral ν.cayleyPushforward.withPoissonDensityInv z := by
    have hz' : (z - I) / (z + I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg (le_of_lt hz))).2 hz
    rw [← im_I_mul_herglotzTransform_cayley_eq μ hz, ← im_I_mul_herglotzTransform_cayley_eq ν hz,
      h _ hz']
  obtain ⟨ha, hρ⟩ := eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq
    (isPoissonFinite_withPoissonDensityInv μ.cayleyPushforward)
    (isPoissonFinite_withPoissonDensityInv ν.cayleyPushforward) him
  have hb : μ {1} = ν {1} :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ha
  have hρ' : μ.cayleyPushforward = ν.cayleyPushforward := by
    rw [← withDensity_withPoissonDensityInv μ.cayleyPushforward, hρ,
      withDensity_withPoissonDensityInv]
  rw [← map_boundaryCayley_cayleyPushforward_add_atom μ, hρ', hb,
    map_boundaryCayley_cayleyPushforward_add_atom]

/-- Pointwise convergence of the Herglotz transforms on the open unit disc implies weak
convergence of the corresponding finite circle measures. -/
theorem tendsto_finiteMeasure_of_herglotzTransform_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure Circle} {μ : FiniteMeasure Circle}
    (h : ∀ z ∈ ball (0 : ℂ) 1, Tendsto
      (fun i ↦ (μs i : Measure Circle).herglotzTransform z) l
        (𝓝 ((μ : Measure Circle).herglotzTransform z))) :
    Tendsto μs l (𝓝 μ) := by
  have hmass (ν : FiniteMeasure Circle) : (ν.mass : ℝ) =
      ((ν : Measure Circle).herglotzTransform 0).re := by
    rw [Measure.herglotzTransform_zero, Complex.ofReal_re, Measure.real_def,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hm : Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass) := by
    refine NNReal.tendsto_coe.mp ?_
    simp only [hmass]
    exact Complex.continuous_re.continuousAt.tendsto.comp (h 0 (by simp))
  let C := μ.mass + 1
  have hC : μ.mass < C := lt_add_of_pos_right _ zero_lt_one
  have hcompact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Circle C
  refine hcompact.tendsto_nhds_of_unique_mapClusterPt ?_ (fun ν _ hν ↦ ?_)
  · exact (hm.eventually_lt_const hC).mono fun _ hi ↦ hi.le
  · refine FiniteMeasure.toMeasure_injective
      (Measure.ext_of_herglotzTransform_eq fun z hz ↦ ?_)
    have hcont := (continuous_herglotzTransform_finiteMeasure hz).continuousAt (x := ν)
    -- The cluster point supplies the `NeBot` instance needed by `tendsto_nhds_unique`.
    have := ClusterPt.neBot hν
    have hl : Tendsto (fun m : FiniteMeasure Circle ↦ (m : Measure Circle).herglotzTransform z)
        (map μs l) (𝓝 ((μ : Measure Circle).herglotzTransform z)) :=
      tendsto_map' (h z hz)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left inf_le_left)
      (hl.mono_left inf_le_right)

end TauCeti
