/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Bilinear
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Topology.Sets.Opens

/-!
# Weak bilinear product rules with a classically differentiable factor

When the left factor `f₀` is continuous on `Ω` with continuous classical directional derivative
`f'₀` along `v` at every point of `Ω`, and the right factor `g` has weak directional derivative `g'`
along `v` on `Ω`, `TauCeti.HasWeakLineDerivOn.bilin_of_hasLineDerivAt_left` proves the weak
Leibniz rule `∂_v B(f₀, g) = B(f'₀, g) + B(f₀, g')` on `Ω` without any integrability hypothesis on
`g` or `g'` beyond the local integrability inherent in `HasWeakLineDerivOn`.
`TauCeti.HasWeakFDerivOn.bilin_of_hasFDerivAt_left` is the corresponding Fréchet version.

Separating these classical-factor Leibniz rules from
`TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder` avoids importing the Hölder product and
test-function pairing convergence machinery when only a classically differentiable factor is
mollified against.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2.3 (weak product rules)
  and §5.3.1 (local approximation by mollification).
-/

public section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped Convolution ENNReal Topology LineDeriv

namespace TauCeti

variable {E F G H : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Ω : Opens E} {v : E}

/-- **Endpoint directional weak Leibniz rule for a classically differentiable left factor.** If `f₀`
is continuous on `Ω` and has continuous directional derivative `f'₀` along `v` at every point of
`Ω`, and `g` has weak directional derivative `g'` along `v` on `Ω`, then `B(f₀, g)` has weak
directional derivative `B(f'₀, g) + B(f₀, g')` along `v` on `Ω`. Neither `g` nor `g'` needs any
integrability beyond the local integrability inherent in `HasWeakLineDerivOn`. -/
theorem HasWeakLineDerivOn.bilin_of_hasLineDerivAt_left (B : F →L[ℝ] G →L[ℝ] H)
    {f₀ f'₀ : E → F} (hf₀c : ContinuousOn f₀ Ω) (hf'₀c : ContinuousOn f'₀ Ω)
    (hfd : ∀ x ∈ (Ω : Set E), HasLineDerivAt ℝ f₀ (f'₀ x) x v)
    {g g' : E → G} (hg : HasWeakLineDerivOn μ Ω g g' v) :
    HasWeakLineDerivOn μ Ω (fun x => B (f₀ x) (g x))
      (fun x => B (f'₀ x) (g x) + B (f₀ x) (g' x)) v := by
  have : CompleteSpace G := hg.completeSpace
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W₀ hW₀c hW₀Ω
  obtain ⟨W, hW₀W, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hW₀c hW₀Ω
  obtain ⟨ρ, hρ0, hg_int, hg'_int, hgm_cont, hg'm_cont, hgm_deriv⟩ :=
    hg.exists_seq_normed_convolution_indicator hW₀c hW₀W hWc hWΩ
  let g_m (m : ℕ) :=
    (ρ m).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (W : Set E).indicator g
  let g'_m (m : ℕ) :=
    (ρ m).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (W : Set E).indicator g'
  have hW₀W' : (W₀ : Set E) ⊆ W := subset_closure.trans hW₀W
  have hW₀Ω' : (W₀ : Set E) ⊆ Ω := subset_closure.trans hW₀Ω
  have hf₀W₀ : ContinuousOn f₀ W₀ := hf₀c.mono hW₀Ω'
  have hf'₀W₀ : ContinuousOn f'₀ W₀ := hf'₀c.mono hW₀Ω'
  -- Classical Leibniz rule for `(f₀, g_m)` on `W₀`.
  have hweak_m (m : ℕ) : HasWeakLineDerivOn μ W₀ (fun x => B (f₀ x) (g_m m x))
      (fun x => B (f'₀ x) (g_m m x) + B (f₀ x) (g'_m m x)) v := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((B.continuous₂.comp_continuousOn (hf₀W₀.prodMk (hgm_cont m).continuousOn)
        ).locallyIntegrableOn W₀.isOpen.measurableSet)
      (((B.continuous₂.comp_continuousOn (hf'₀W₀.prodMk (hgm_cont m).continuousOn)).add
        (B.continuous₂.comp_continuousOn (hf₀W₀.prodMk (hg'm_cont m).continuousOn))
        ).locallyIntegrableOn W₀.isOpen.measurableSet)
      fun x hx => (hfd x (hW₀Ω' hx)).clm_bilin B (hgm_deriv m x hx)
  -- Local integrability of the limit functions and `L¹(W₀)` convergence of `B(f₀, g_m)` and
  -- `B(f'₀, g_m) + B(f₀, g'_m)`.
  have hloc₀ := W₀.isOpen.isLocallyClosed
  have hBf_g := (hg.locallyIntegrableOn.mono_set hW₀Ω').continuousOn_clm_apply
    hloc₀ (B.continuous.comp_continuousOn hf₀W₀)
  have hBf'_g := (hg.locallyIntegrableOn.mono_set hW₀Ω').continuousOn_clm_apply
    hloc₀ (B.continuous.comp_continuousOn hf'₀W₀)
  have hBf_g' := (hg.locallyIntegrableOn_deriv.mono_set hW₀Ω').continuousOn_clm_apply
    hloc₀ (B.continuous.comp_continuousOn hf₀W₀)
  obtain ⟨C₁, hC₁⟩ := hW₀c.exists_bound_of_continuousOn (hf₀c.mono hW₀Ω)
  obtain ⟨C₂, hC₂⟩ := hW₀c.exists_bound_of_continuousOn (hf'₀c.mono hW₀Ω)
  have hC₁' : ∀ x ∈ (W₀ : Set E), ‖f₀ x‖ ≤ C₁ := fun x hx => hC₁ x (subset_closure hx)
  have hC₂' : ∀ x ∈ (W₀ : Set E), ‖f'₀ x‖ ≤ C₂ := fun x hx => hC₂ x (subset_closure hx)
  have hgm_lim := tendsto_setLIntegral_enorm_normed_convolution_indicator_sub hρ0
    W₀.isOpen.measurableSet.nullMeasurableSet hW₀W' hg_int
  have hg'm_lim := tendsto_setLIntegral_enorm_normed_convolution_indicator_sub hρ0
    W₀.isOpen.measurableSet.nullMeasurableSet hW₀W' hg'_int
  have hL₁ := B.tendsto_setLIntegral_enorm_bilin_sub_of_norm_le W₀.isOpen.measurableSet hC₁' hgm_lim
  have hL₂ : Tendsto (fun m => ∫⁻ x in (W₀ : Set E),
      ‖(B (f'₀ x) (g_m m x) + B (f₀ x) (g'_m m x)) -
        (B (f'₀ x) (g x) + B (f₀ x) (g' x))‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_setLIntegral_enorm_add_sub
      (a := fun m x => B (f'₀ x) (g_m m x)) (b := fun m x => B (f₀ x) (g'_m m x))
      (fun m => ((B.continuous₂.comp_continuousOn
        (hf'₀W₀.prodMk (hgm_cont m).continuousOn)).aestronglyMeasurable
        W₀.isOpen.measurableSet).sub hBf'_g.aestronglyMeasurable)
      (B.tendsto_setLIntegral_enorm_bilin_sub_of_norm_le W₀.isOpen.measurableSet hC₂' hgm_lim)
      (B.tendsto_setLIntegral_enorm_bilin_sub_of_norm_le W₀.isOpen.measurableSet hC₁' hg'm_lim)
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    hBf_g (hBf'_g.add hBf_g') hweak_m hL₁ hL₂

/-- **Endpoint Fréchet weak Leibniz rule for a classically differentiable left factor.** If `f₀`
has continuous Fréchet derivative `Df₀` on `Ω`, and `g` has weak Fréchet derivative `Dg` on `Ω`,
then `B(f₀, g)` has weak Fréchet derivative `B(Df₀ ·, g) + B(f₀, Dg ·)` on `Ω`. -/
theorem HasWeakFDerivOn.bilin_of_hasFDerivAt_left (B : F →L[ℝ] G →L[ℝ] H)
    {f₀ : E → F} {Df₀ : E → E →L[ℝ] F} (hDf₀c : ContinuousOn Df₀ Ω)
    (hfd : ∀ x ∈ (Ω : Set E), HasFDerivAt f₀ (Df₀ x) x)
    {g : E → G} {Dg : E → E →L[ℝ] G} (hg : HasWeakFDerivOn μ Ω g Dg) :
    HasWeakFDerivOn μ Ω (fun x => B (f₀ x) (g x))
      (fun x => B.precompL E (Df₀ x) (g x) + B.precompR E (f₀ x) (Dg x)) := by
  have hf₀c : ContinuousOn f₀ Ω := fun x hx => (hfd x hx).continuousAt.continuousWithinAt
  rw [hasWeakFDerivOn_iff]
  intro v
  simpa only [add_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply] using
    (hg.hasWeakLineDerivOn v).bilin_of_hasLineDerivAt_left B hf₀c
      (hDf₀c.clm_apply continuousOn_const) (fun x hx => (hfd x hx).hasLineDerivAt v)

end TauCeti
