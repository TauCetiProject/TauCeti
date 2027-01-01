/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation

/-!
# Differentiating a Ricci-flow pairing along a curve

When the clock locally stays in the flow domain, the derivative of the pairing splits into
the time derivative of the metric and the covariant product rule for the frozen metric.
The clock and both fields need only be differentiable at the parameter in question.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ}

/-- The derivative of the pairing measured by a Ricci flow at times `τ t` consists of a
Ricci term from the clock and two covariant derivatives for the metric frozen at `τ t`. -/
theorem IsRicciFlowOn.hasDerivAt_inner_alongCurve (hg : IsRicciFlowOn g s)
    {τ : ℝ → ℝ} {d : ℝ} (hτ : HasDerivAt τ d t) (hs : ∀ᶠ r in 𝓝 t, τ r ∈ s)
    (hU : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (U r)) t)
    (hV : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t) :
    let k := g (τ t)
    let c := k.leviCivitaConnection (by simp)
    HasDerivAt (fun r ↦ (g (τ r)).inner (γ r) (U r) (V r))
      ((-2 * k.ricciTensor (γ t) (U t) (V t) * d) +
        (k.inner (γ t) (alongCurve c γ U t) (V t) +
          k.inner (γ t) (U t) (alongCurve c γ V t))) t := by
  let f (p : ℝ × M) := (τ p.1, p.2)
  have hf : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) f (t, γ t) :=
    (hτ.differentiableAt.mdifferentiableAt.comp (t, γ t) mdifferentiableAt_fst).prodMk
      mdifferentiableAt_snd
  have hmem : (τ ⁻¹' s) ×ˢ (univ : Set M) ∈ 𝓝 (t, γ t) :=
    prod_mem_nhds hs univ_mem
  have hmap : MapsTo f ((τ ⁻¹' s) ×ˢ (univ : Set M)) (s ×ˢ univ) := fun _ hp ↦ hp
  have hmetric := ((hg.isSmoothMetricFamilyOn.contMDiffOn (τ t, γ t)
    ⟨hs.self_of_nhds, mem_univ _⟩).mdifferentiableWithinAt (by simp)).comp (t, γ t)
    hf.mdifferentiableWithinAt hmap
  exact Manifold.hasDerivAt_movingMetric_inner (g := g ∘ τ) (by simp)
    (hmetric.mdifferentiableAt hmem) hU hV
    ((hg.hasDerivWithinAt (τ t) hs.self_of_nhds (γ t) (U t) (V t)).comp_hasDerivAt t hτ hs)

end TauCeti
