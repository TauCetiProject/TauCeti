/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
public import Mathlib.MeasureTheory.Group.Circle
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
The same limit passage holds for finite randomized sums, with an arbitrary joint phase law.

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

omit hM hB hlim in
/-- A common randomized inverse Fourier estimate passes to strong almost-everywhere limits
of uniformly bounded symbols. Each summand may have its own symbol sequence and essential
bound. The phase law is arbitrary and the exponent may be infinite. -/
theorem eLpNorm_sum_fourierInv_clm_apply_le_of_ae_tendsto
    {ι : Type*} [Fintype ι] {ρ : Measure (ι → Circle)}
    {M : ℕ → ι → V → X →L[ℂ] Y} {m : ι → V → X →L[ℂ] Y} {B : ι → ℝ}
    (hM : ∀ n i x, AEStronglyMeasurable (fun ξ ↦ M n i ξ x) volume)
    (hB : ∀ n i, ∀ᵐ ξ ∂volume, ‖M n i ξ‖ ≤ B i)
    (hlim : ∀ i, ∀ᵐ ξ ∂volume, ∀ x,
      Tendsto (fun n ↦ M n i ξ x) atTop (𝓝 (m i ξ x)))
    (g : ι → V → X) (hg : ∀ i, Integrable (g i)) {p R : ℝ≥0∞}
    (hR : ∀ n, eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ M n i ξ (g i ξ)) z.1) p
        (volume.prod ρ) ≤ R) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i ξ (g i ξ)) z.1) p
        (volume.prod ρ) ≤ R := by
  have hc (n : ℕ) (i : ι) : Continuous (𝓕⁻ (fun ξ ↦ M n i ξ (g i ξ))) :=
    ((hg i).clm_apply_of_forall (hM n i) (hB n i)).continuous_fourierInv
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ M n i ξ (g i ξ)) z.1) (volume.prod ρ) := by
    have hcont : Continuous (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ M n i ξ (g i ξ)) z.1) := by fun_prop
    exact hcont.aestronglyMeasurable
  have ht : ∀ᵐ z ∂volume.prod ρ, Tendsto (fun n ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ M n i ξ (g i ξ)) z.1) atTop
      (𝓝 (∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i ξ (g i ξ)) z.1)) := by
    apply ae_of_all
    intro z
    exact tendsto_finsetSum _ fun i _ ↦
      (tendsto_fourierInv_clm_apply_of_ae_tendsto
        (fun n ↦ hM n i) (fun n ↦ hB n i) (hlim i) (hg i) z.1).const_smul _
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall hR) hmeas
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas ht) ht

end TauCeti
