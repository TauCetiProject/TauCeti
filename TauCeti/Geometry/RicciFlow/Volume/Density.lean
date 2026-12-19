/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Variation

/-!
# Relative volume density along Ricci flow

At a fixed point the relative volume density satisfies `J' = -Scal J` for any fixed
reference metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture* (2007), Chapter 13.
* P. Topping, *Lectures on the Ricci Flow* (2006), Section 2.3.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle Set Riemannian.Tensor
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

namespace Bundle.ContMDiffRiemannianMetric

/-- Along the native Ricci equation the relative volume density satisfies
`J' = -Scal(g) J`, for an arbitrary fixed reference metric. -/
theorem hasDerivWithinAt_relativeVolumeDensity_of_ricciFlow
    {n : ℕ∞ω} (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {s : Set ℝ} {t : ℝ} (x : M)
    (hg : ∀ v w, HasDerivWithinAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w)) s t) :
    HasDerivWithinAt (fun τ ↦ relativeVolumeDensity g₀ (g τ) x)
      (-(g t).scalarCurvature x * relativeVolumeDensity g₀ (g t) x) s t := by
  let ρ (τ : ℝ) : ℝ :=
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g τ).toRiemannianMetric⟩
    TauCeti.chartVolumeDensity (I := I) x x
  let ρ₀ : ℝ := TauCeti.chartVolumeDensity (I := I)
    (TauCeti.WithMetric.toWithMetric g₀ x) (TauCeti.WithMetric.toWithMetric g₀ x)
  have heq (τ : ℝ) : relativeVolumeDensity g₀ (g τ) x = ρ τ / ρ₀ := by
    rw [relativeVolumeDensity_eq_div_chartVolumeDensity g₀ (g τ) (mem_chart_source H x),
      (g τ).chartVolumeDensity_toWithMetric]
  have hd : HasDerivWithinAt ρ (-(g t).scalarCurvature x * ρ t) s t :=
    TauCeti.hasDerivWithinAt_chartVolumeDensity_of_ricciFlow x (mem_chart_source H x) hg
  simpa only [← heq, mul_div_assoc] using hd.div_const ρ₀

end Bundle.ContMDiffRiemannianMetric
