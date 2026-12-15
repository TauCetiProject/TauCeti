/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Dominated limits of operator-valued Fourier symbols

Let `M n` be operator-valued symbols with a common essential operator-norm bound, whose
fixed-vector orbits are strongly measurable. If they converge strongly almost everywhere to
`m`, then for every integrable frequency datum `g`, the inverse transforms of `M n · (g ·)`
converge pointwise to the inverse transform of `m · (g ·)`. Fatou's lemma passes every common
full-core multiplier estimate to this limit, for arbitrary complex normed targets.

The common essential symbol bound is an explicit hypothesis. These results supply the
dominated-limit passage used in multiplier lower semicontinuity and in limits of regularized
Riesz symbols; they do not derive an essential symbol bound from a multiplier estimate.
Neither operator-norm measurability nor operator-norm convergence is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Sections 5.2–5.3.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform Real RealInnerProductSpace

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {M : ℕ → V → X →L[ℂ] Y} {m : V → X →L[ℂ] Y} {B : ℝ}
  (hM : ∀ n x, AEStronglyMeasurable (fun ξ ↦ M n ξ x) volume)
  (hB : ∀ n, ∀ᵐ ξ ∂volume, ‖M n ξ‖ ≤ B)
  (hlim : ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ M n ξ x) atTop (𝓝 (m ξ x)))

include hM hB hlim

/-- Strong almost everywhere convergence of uniformly essentially bounded symbols gives
pointwise convergence of their inverse Fourier integrals on every integrable frequency datum.
The exceptional null set for strong convergence is common to all vectors. -/
theorem tendsto_fourierInv_clm_apply_of_ae_tendsto {g : V → X} (hg : Integrable g)
    (x : V) :
    Tendsto (fun n ↦ 𝓕⁻ (fun ξ ↦ M n ξ (g ξ)) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (g ξ)) x)) := by
  simp only [Real.fourierInv_eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ B * ‖g ξ‖)
    (fun n ↦ (Real.continuous_fourierChar_inner_right x).aestronglyMeasurable.smul
      (hg.aestronglyMeasurable.clm_apply_of_forall (hM n)))
    (hg.norm.const_mul B) ?_ ?_
  · intro n
    filter_upwards [hB n] with ξ hξ
    rw [Circle.norm_smul]
    exact (M n ξ).le_of_opNorm_le hξ (g ξ)
  · filter_upwards [hlim] with ξ hξ
    exact (hξ (g ξ)).const_smul _

/-- The inverse Fourier output seminorm is lower semicontinuous under strong almost everywhere
convergence of symbols with a common essential bound. This includes every extended exponent. -/
theorem eLpNorm_fourierInv_clm_apply_le_liminf {g : V → X} (hg : Integrable g)
    (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (g ξ))) p volume ≤
      atTop.liminf (fun n ↦ eLpNorm (𝓕⁻ (fun ξ ↦ M n ξ (g ξ))) p volume) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (𝓕⁻ (fun ξ ↦ M n ξ (g ξ))) volume :=
    (hg.clm_apply_of_forall (hM n) (hB n)).continuous_fourierInv.aestronglyMeasurable
  have ht := ae_of_all volume (tendsto_fourierInv_clm_apply_of_ae_tendsto hM hB hlim hg)
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas ht) ht

/-- A common inverse Fourier estimate passes to a strong almost everywhere limit when the
symbols have a common essential bound. Applying this to each integrable frequency datum passes
a full-core multiplier estimate to the limit. Neither the exponent nor the constant need be finite,
and no spatial integrability assumption is needed. -/
theorem eLpNorm_fourierInv_clm_apply_le_of_ae_tendsto {p : ℝ≥0∞} {C : ℝ≥0∞}
    {g : V → X} (hg : Integrable g)
    (hC : ∀ n, eLpNorm (𝓕⁻ (fun ξ ↦ M n ξ (g ξ))) p volume ≤
      C * eLpNorm (𝓕⁻ g) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (g ξ))) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
  refine (eLpNorm_fourierInv_clm_apply_le_liminf hM hB hlim hg p).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall hC)

end TauCeti
