/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.Density
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv

/-!
# Volume variation along Ricci flow

On a compact manifold, a jointly `C¹` integrand differentiates against
the evolving volume as `d/dt ∫ u dV = ∫ (∂ₜu - Scal u) dV`. The integral identity
allows manifolds with boundary and requires the Ricci equation only at the base time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture* (2007), Chapter 13.
* P. Topping, *Lectures on the Ricci Flow* (2006), Section 2.3.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle Function Set MeasureTheory Riemannian.Tensor
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

namespace TauCeti

open Bundle.ContMDiffRiemannianMetric

variable [CompactSpace M] {u : ℝ → M → ℝ} {t₀ : ℝ}

/-- **Differentiation against a Ricci-flow volume measure.** A jointly `C¹` integrand has
derivative `∫ (∂ₜu - Scal u) dV` when the metric satisfies the Ricci equation at the base time.
The metric and integrand need only be jointly `C¹` along that time slice. -/
theorem hasDerivAt_integral_riemannianVolume_of_ricciFlow
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hflow : ∀ x v w, HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t₀).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w)) t₀)
    (hu : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x)) :
    HasDerivAt (fun t ↦ ∫ x, u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t)))
      (∫ x, deriv (fun s ↦ u s x.ofWithMetric) t₀ -
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) t₀ := by
  let F (t : ℝ) (x : WithMetric (g t₀)) :=
    relativeVolumeDensity (g t₀) (g t) x.ofWithMetric * u t x.ofWithMetric
  have hF (x : WithMetric (g t₀)) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry F) (t₀, x) := by
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hc : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) 1
        (fun p : ℝ × WithMetric (g t₀) ↦ (p.1, p.2.ofWithMetric)) (t₀, x) :=
      contMDiffAt_fst.prodMk
        ((WithMetric.contMDiff_ofWithMetric (g := g t₀)).contMDiffAt.comp _ contMDiffAt_snd)
    exact ((contMDiffAt_uncurry_relativeVolumeDensity (g₀ := g t₀) (g := g)
      ((hg x.ofWithMetric).comp x.ofWithMetric (contMDiffAt_const.prodMk contMDiffAt_id))
      (hg x.ofWithMetric)).comp (t₀, x) hc).mul ((hu x.ofWithMetric).comp (t₀, x) hc)
  have hd (x : WithMetric (g t₀)) :
      deriv (fun t ↦ F t x) t₀ = deriv (fun t ↦ u t x.ofWithMetric) t₀ -
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric := by
    have hJ : HasDerivAt (fun t ↦ relativeVolumeDensity (g t₀) (g t) x.ofWithMetric)
        (-(g t₀).scalarCurvature x.ofWithMetric) t₀ := by
      simpa only [hasDerivWithinAt_univ, relativeVolumeDensity_self, mul_one] using
        hasDerivWithinAt_relativeVolumeDensity_of_ricciFlow (g t₀) x.ofWithMetric
          (fun v w ↦ (hflow x.ofWithMetric v w).hasDerivWithinAt (s := univ))
    have hu' : DifferentiableAt ℝ (fun t ↦ u t x.ofWithMetric) t₀ :=
      (hu x.ofWithMetric).differentiableAt_slice_fst one_ne_zero
    simp only [F, ← Pi.mul_def]
    rw [(hJ.mul hu'.hasDerivAt).deriv, relativeVolumeDensity_self]
    ring
  have h := hasDerivAt_parametric_integral (J := I)
    (μ := riemannianVolume I (WithMetric (g t₀))) hF
  have hmass : (fun t ↦ ∫ x, u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) =
      fun t ↦ ∫ x, F t x ∂riemannianVolume I (WithMetric (g t₀)) := by
    funext t
    simpa only [F, smul_eq_mul] using
      integral_riemannianVolume_eq_integral_relativeVolumeDensity_smul (g t₀) (g t) (u t)
  rw [hmass]
  simpa only [hd] using h

end TauCeti
