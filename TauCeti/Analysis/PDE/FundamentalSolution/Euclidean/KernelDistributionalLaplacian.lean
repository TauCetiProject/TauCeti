/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Superharmonic
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Distributional identities for the fundamental-solution kernel

The real kernel `TauCeti.fundamentalSolutionKernel` is a fundamental solution of `-Δ` in every
positive dimension, including the logarithmic planar case. The point-source identity combines
the existing Newtonian and planar distributional identities. Compact-support integrability and
Fubini's theorem then give the identity for potentials of compactly supported finite measures.

The measure identity characterizes the source of the real potential in the distributional sense.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- The real fundamental-solution kernel with pole `a` is a fundamental solution of `-Δ`. -/
theorem integral_laplacian_mul_fundamentalSolutionKernel_sub (hn : n ≠ 0)
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a : Eₙ) :
    ∫ x, Δ f x * fundamentalSolutionKernel n (x - a) = -f a := by
  by_cases hn2 : n = 2
  · subst n
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have h := integral_laplacian_mul_planarNewtonianKernel_sub
      (f := f ∘ e.symm) (hf.comp e.symm.contDiff)
      (hc.comp_homeomorph e.symm.toHomeomorph) (e a)
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding] at h
    rw [laplacian_comp_linearIsometryEquiv_right] at h
    simpa only [fundamentalSolutionKernel_two_eq e, Function.comp_apply, map_sub,
      e.symm_apply_apply] using h
  · rw [fundamentalSolutionKernel_of_ne_two hn2]
    exact integral_laplacian_mul_newtonianKernel_sub hn2 hn hf hc a

/-- A continuous compactly supported factor times the translated kernel is jointly integrable
against Lebesgue measure and a compactly supported finite source measure. -/
private theorem integrable_prod_mul_fundamentalSolutionKernel_sub
    {μ : Measure Eₙ} [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    {g : Eₙ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun p : Eₙ × Eₙ ↦
      g p.1 * fundamentalSolutionKernel n (p.1 - p.2)) (volume.prod μ) := by
  let K := tsupport g - μ.support
  have hK : IsCompact K := by
    simpa only [Set.sub_image_prod] using (hc.isCompact.prod hμ).image continuous_sub
  have hk : Integrable (K.indicator (fundamentalSolutionKernel n)) :=
    IntegrableOn.integrable_indicator
      ((locallyIntegrable_fundamentalSolutionKernel n).integrableOn_isCompact hK) hK.measurableSet
  have hprod : Integrable (fun p : Eₙ × Eₙ ↦
      K.indicator (fundamentalSolutionKernel n) (p.1 - p.2)) (volume.prod μ) :=
    (measurePreserving_sub_prod volume μ).integrable_comp_of_integrable (hk.comp_fst μ)
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  have hmul : Integrable (fun p : Eₙ × Eₙ ↦
      g p.1 * K.indicator (fundamentalSolutionKernel n) (p.1 - p.2)) (volume.prod μ) :=
    hprod.bdd_mul (hg.measurable.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hC p.1)
  apply hmul.congr
  have ha : ∀ᵐ a ∂μ, a ∈ μ.support := Measure.support_mem_ae
  have hsupport : ∀ᵐ p ∂volume.prod μ, p.2 ∈ μ.support :=
    (Measure.ae_prod_iff_ae_ae
      (p := fun p : Eₙ × Eₙ ↦ p.2 ∈ μ.support)
      (Measure.isClosed_support.measurableSet.preimage measurable_snd)).2
      (Filter.Eventually.of_forall fun _ ↦ ha)
  filter_upwards [hsupport] with p hp
  by_cases hx : p.1 ∈ tsupport g
  · have hmem : p.1 - p.2 ∈ K := Set.sub_mem_sub hx hp
    rw [Set.indicator_of_mem hmem]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- The distributional Laplacian of the real fundamental-solution potential of a compactly
supported finite measure is the negative of that measure. -/
theorem integral_laplacian_mul_integral_fundamentalSolutionKernel_sub
    (hn : n ≠ 0) {μ : Measure Eₙ} [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, Δ f x * ∫ a, fundamentalSolutionKernel n (x - a) ∂μ = -∫ a, f a ∂μ := by
  let J : Eₙ × Eₙ → ℝ := fun p ↦ Δ f p.1 * fundamentalSolutionKernel n (p.1 - p.2)
  have hJ : Integrable J (volume.prod μ) :=
    integrable_prod_mul_fundamentalSolutionKernel_sub hμ hf.continuous_laplacian hc.laplacian
  calc
    ∫ x, Δ f x * ∫ a, fundamentalSolutionKernel n (x - a) ∂μ =
        ∫ x, ∫ a, J (x, a) ∂μ := by simp only [J, integral_const_mul]
    _ = ∫ a, (∫ x, J (x, a) ∂volume) ∂μ :=
      integral_integral_swap (f := fun x a ↦ J (x, a)) hJ
    _ = ∫ a, -f a ∂μ := by
      simp only [J]
      apply integral_congr_ae
      filter_upwards with a
      exact integral_laplacian_mul_fundamentalSolutionKernel_sub hn hf hc a
    _ = -∫ a, f a ∂μ := by rw [integral_neg]

end TauCeti
