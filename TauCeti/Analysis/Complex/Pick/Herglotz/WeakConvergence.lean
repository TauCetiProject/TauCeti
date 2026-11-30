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
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# Weak convergence of finite circle measures from their Herglotz transforms

A finite circle measure is determined by its Herglotz transform in the disc.
Pointwise convergence of the transforms to the transform of a finite measure
therefore implies weak convergence. The value at zero controls masses, and
compactness yields convergent cluster measures.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- Evaluation of the Herglotz transform inside the disc is continuous for weak convergence. -/
theorem continuous_herglotzTransform_finiteMeasure {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun μ : FiniteMeasure Circle ↦ (μ : Measure Circle).herglotzTransform z) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff] using hz
  let G := BoundedContinuousFunction.mkOfCompact
    (⟨_, continuous_herglotzKernel hz'⟩ : C(Circle, ℂ))
  rw [ContinuousAt]
  simp only [Measure.herglotzTransform_def]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 μ)) G

/-- A finite circle measure is determined by its Herglotz transform on the unit disc. -/
theorem finiteMeasure_eq_of_herglotzTransform_eq {μ ν : FiniteMeasure Circle}
    (h : ∀ z : ℂ, ‖z‖ < 1 → (μ : Measure Circle).herglotzTransform z =
      (ν : Measure Circle).herglotzTransform z) : μ = ν := by
  have him (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      (μ : Measure Circle).real {1} * z.im +
        upperHalfPlanePoissonIntegral (μ : Measure Circle).cayleyPushforward.unweightCayley z =
      (ν : Measure Circle).real {1} * z.im +
        upperHalfPlanePoissonIntegral (ν : Measure Circle).cayleyPushforward.unweightCayley z := by
    have hz' : ‖(z - I) / (z + I)‖ < 1 := by
      let u : UpperHalfPlane := ⟨z, hz⟩
      let i : UpperHalfPlane := ⟨I, by simp⟩
      simpa only [UpperHalfPlane.discCoordinate_def, u, i, UpperHalfPlane.coe_mk, map_neg,
        conj_I, sub_neg_eq_add] using UpperHalfPlane.norm_discCoordinate_lt_one i u
    rw [← im_I_mul_herglotzTransform_cayley_eq (μ : Measure Circle) hz,
      ← im_I_mul_herglotzTransform_cayley_eq (ν : Measure Circle) hz, h _ hz']
  obtain ⟨ha, hρ⟩ := eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq
    (isPoissonFinite_unweightCayley (μ : Measure Circle).cayleyPushforward)
    (isPoissonFinite_unweightCayley (ν : Measure Circle).cayleyPushforward) him
  have hb : (μ : Measure Circle) {1} = (ν : Measure Circle) {1} :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ha
  have hρ' : (μ : Measure Circle).cayleyPushforward = (ν : Measure Circle).cayleyPushforward := by
    rw [← withDensity_unweightCayley (μ : Measure Circle).cayleyPushforward,
      hρ, withDensity_unweightCayley]
  apply FiniteMeasure.toMeasure_injective
  calc
    (μ : Measure Circle) =
        (μ : Measure Circle).cayleyPushforward.map boundaryCayley +
          (μ : Measure Circle) {1} • Measure.dirac 1 :=
      (map_boundaryCayley_cayleyPushforward_add_atom μ).symm
    _ = (ν : Measure Circle) := by
      rw [hρ', hb, map_boundaryCayley_cayleyPushforward_add_atom]

/-- Pointwise convergence of the Herglotz transforms on the open unit disc implies weak
convergence of the corresponding finite circle measures. -/
theorem tendsto_finiteMeasure_of_herglotzTransform_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure Circle} {μ : FiniteMeasure Circle}
    (h : ∀ z : ℂ, ‖z‖ < 1 → Tendsto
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
  · refine finiteMeasure_eq_of_herglotzTransform_eq fun z hz ↦ ?_
    have hcont := (continuous_herglotzTransform_finiteMeasure hz).continuousAt (x := ν)
    have hcl : (𝓝 ν ⊓ map μs l).NeBot := hν
    have hl : Tendsto (fun m : FiniteMeasure Circle ↦ (m : Measure Circle).herglotzTransform z)
        (map μs l) (𝓝 ((μ : Measure Circle).herglotzTransform z)) :=
      tendsto_map' (h z hz)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left inf_le_left)
      (hl.mono_left inf_le_right)


end TauCeti
