/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Transport.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Linear

/-!
# Local construction of Ricci-adapted fields

In a fixed tangent chart, the adapted equation is the linear equation whose
coefficient is the raised Ricci term minus the connection term on the curve
velocity. A solution with prescribed value on a closed interval gives an
adapted tangent field by the inverse trivialization.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T : ℝ} {γ : ℝ → M}

/-- The linear ODE coefficient of the adapted equation read in one tangent chart. -/
def ricciAdaptedChartCoefficient
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T : ℝ) (γ : ℝ → M) (x : M) (t : ℝ) : E →L[ℝ] E :=
  linearTransportChartCoefficient (fun r ↦ (g (T - r ^ 2)).leviCivitaConnection (by simp))
    (fun r ↦ squareTimeRicciEndomorphism g T r (γ r)) x t

/-- In the tangent trivialization, the adapted coefficient is the raised Ricci term minus
the connection term evaluated on the chart velocity. -/
theorem ricciAdaptedChartCoefficient_def (x : M) (t : ℝ) :
    ricciAdaptedChartCoefficient g T γ x t =
      let e := trivializationAt E (TangentSpace I) x
      let c := (g (T - t ^ 2)).leviCivitaConnection (by simp)
      (e.continuousLinearMapAt ℝ (γ t)).comp
          ((squareTimeRicciEndomorphism g T t (γ t)).comp (e.symmL ℝ (γ t))) -
        (christoffelMap (Module.finBasis ℝ E)
          (c.isCovariantDerivativeOn (s := e.baseSet)) (γ t)).flip
            (deriv (extChartAt I x ∘ γ) t) := by
  rw [ricciAdaptedChartCoefficient, linearTransportChartCoefficient_def]

/-- Within a single tangent chart, a continuous adapted coefficient gives a field with any
prescribed value at any point of the closed parameter interval. -/
theorem exists_isRicciAdaptedOn_Icc_of_continuousOn_chartCoefficient {x : M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 1 γ t)
    (hchart : MapsTo γ (Icc a b) (trivializationAt E (TangentSpace I) x).baseSet)
    (hA : ContinuousOn (ricciAdaptedChartCoefficient g T γ x) (Icc a b))
    (v : TangentSpace I (γ t₀)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V t₀ = v ∧ IsRicciAdaptedOn g T γ V (Icc a b) := by
  unfold ricciAdaptedChartCoefficient at hA
  obtain ⟨V, hv, hV⟩ := exists_alongCurve_eq_linear_Icc
    (fun r ↦ (g (T - r ^ 2)).leviCivitaConnection (by simp))
    (fun r ↦ squareTimeRicciEndomorphism g T r (γ r)) ht₀ hγ hchart hA v
  exact ⟨V, hv, fun t ht ↦ (hV t ht).1, fun t ht ↦ (hV t ht).2⟩

end TauCeti
