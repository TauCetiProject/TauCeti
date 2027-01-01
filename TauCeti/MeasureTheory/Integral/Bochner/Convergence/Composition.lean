/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Integrating continuous functions of uniformly convergent data

A finite measure carried by a compact set only sees convergence on that set. This allows volume
and boundary integrals of continuous functions of the same approximating data to be treated
together, even when the outer function is not uniformly continuous on its whole domain.
-/

public section

open MeasureTheory Filter Topology

/-- Let `μ` be finite on compact sets and carried by a compact measurable set `s`. If eventually
continuous maps converge uniformly on `s`, their integrals after composition with a continuous
map converge as well. -/
theorem IsCompact.tendsto_integral_comp_of_tendstoUniformlyOn {X Y F ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [UniformSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {s : Set X} (hs : IsCompact s) (hsm : MeasurableSet s) (hμ : μ.restrict s = μ)
    {l : Filter ι} {g : ι → X → Y} {f : X → Y} (hg : ∀ᶠ i in l, ContinuousOn (g i) s)
    (hlim : TendstoUniformlyOn g f l s) {P : Y → F} (hP : Continuous P) :
    Tendsto (fun i ↦ ∫ x, P (g i x) ∂μ) l (𝓝 (∫ x, P (f x) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hc := hlim.continuousOn hg.frequently
  have h := (hs.image_of_continuousOn hc).comp_tendstoUniformlyOn
    (fun _ _ ↦ hP.continuousAt) hlim
  simpa only [hμ, Function.comp_def] using h.tendsto_setIntegral_of_continuousOn (μ := μ)
    hs hsm (hg.mono fun _ hi ↦ hP.comp_continuousOn hi)
