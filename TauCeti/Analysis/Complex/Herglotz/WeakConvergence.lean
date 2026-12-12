/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak convergence of finite circle measures from their Herglotz transforms

A finite circle measure is determined by the real part of its Herglotz transform in the disc.
Pointwise convergence of these real parts to those of a finite measure therefore implies weak
convergence. The value at zero controls masses, and compactness yields convergent cluster
measures.
-/

public section

open Complex MeasureTheory Metric Set Filter
open scoped Real Topology

namespace TauCeti

/-- A finite circle measure is determined by the real part of its Herglotz transform on the unit
disc. -/
theorem _root_.MeasureTheory.Measure.ext_of_re_herglotzTransform_eq {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z ∈ ball (0 : ℂ) 1, (μ.herglotzTransform z).re = (ν.herglotzTransform z).re) :
    μ = ν := by
  -- Dividing `im_I_mul_herglotzTransform_cayley_eq` by `π` gives a Poisson representation with
  -- linear coefficient `m {1} / π` and measure `w m = (1 + x ^ 2) d(m.cayleyPushforward)`.
  let w (m : Measure Circle) := m.cayleyPushforward.withDensity fun x ↦ ENNReal.ofReal (1 + x ^ 2)
  have hw (m : Measure Circle) [IsFiniteMeasure m] : IsPoissonFinite (w m) := by
    rw [isPoissonFinite_iff_lintegral_lt_top, Measure.lintegral_inv_one_add_sq_withDensity]
    exact measure_lt_top _ _
  have him (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      μ.real {1} / π * z.im + upperHalfPlanePoissonIntegral (w μ) z =
        ν.real {1} / π * z.im + upperHalfPlanePoissonIntegral (w ν) z := by
    have h' := μ.im_I_mul_herglotzTransform_cayley_eq hz
    rw [I_mul_im, h _ (bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz), ← I_mul_im,
      ν.im_I_mul_herglotzTransform_cayley_eq hz] at h'
    simp only [w]
    field_simp
    linarith
  obtain ⟨ha, hρ⟩ := eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq (hw μ) (hw ν) him
  have hb : μ {1} = ν {1} :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((div_left_inj₀ Real.pi_ne_zero).mp ha)
  have hρ' : μ.cayleyPushforward = ν.cayleyPushforward := by
    have hinv (m : Measure ℝ) := withDensity_inv_same (μ := m)
      (f := fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) (by fun_prop)
      (.of_forall fun x ↦ (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
    rw [← hinv μ.cayleyPushforward, ← hinv ν.cayleyPushforward]
    exact congrArg (fun m : Measure ℝ ↦ m.withDensity fun x ↦ (ENNReal.ofReal (1 + x ^ 2))⁻¹) hρ
  rw [← μ.map_boundaryCayley_cayleyPushforward_add_atom, hρ', hb,
    Measure.map_boundaryCayley_cayleyPushforward_add_atom]

/-- Pointwise convergence of the real parts of the Herglotz transforms on the open unit disc
implies weak convergence of the corresponding finite circle measures. -/
theorem tendsto_finiteMeasure_of_re_herglotzTransform_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure Circle} {μ : FiniteMeasure Circle}
    (h : ∀ z ∈ ball (0 : ℂ) 1, Tendsto
      (fun i ↦ ((μs i : Measure Circle).herglotzTransform z).re) l
        (𝓝 (((μ : Measure Circle).herglotzTransform z).re))) :
    Tendsto μs l (𝓝 μ) := by
  have hmass (ν : FiniteMeasure Circle) : (ν.mass : ℝ) =
      ((ν : Measure Circle).herglotzTransform 0).re := by
    rw [Measure.herglotzTransform_zero, Complex.ofReal_re, Measure.real_def,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hm : Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass) := by
    refine NNReal.tendsto_coe.mp ?_
    simp only [hmass]
    exact h 0 (by simp)
  let C := μ.mass + 1
  have hC : μ.mass < C := lt_add_of_pos_right _ zero_lt_one
  have hcompact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Circle C
  refine hcompact.tendsto_nhds_of_unique_mapClusterPt ?_ (fun ν _ hν ↦ ?_)
  · exact (hm.eventually_lt_const hC).mono fun _ hi ↦ hi.le
  · refine FiniteMeasure.toMeasure_injective
      (Measure.ext_of_re_herglotzTransform_eq fun z hz ↦ ?_)
    have hcont := (continuous_re.comp (continuous_herglotzTransform_finiteMeasure
      (Set.disjoint_left.1 sphere_disjoint_ball.symm hz))).continuousAt (x := ν)
    -- The cluster point supplies the `NeBot` instance needed by `tendsto_nhds_unique`.
    have := hν.clusterPt.neBot
    have hl : Tendsto (fun m : FiniteMeasure Circle ↦ ((m : Measure Circle).herglotzTransform z).re)
        (map μs l) (𝓝 (((μ : Measure Circle).herglotzTransform z).re)) :=
      tendsto_map' (h z hz)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left inf_le_left)
      (hl.mono_left inf_le_right)

end TauCeti
