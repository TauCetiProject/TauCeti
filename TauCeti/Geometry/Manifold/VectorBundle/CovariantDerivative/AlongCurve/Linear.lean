/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.LinearODE
import TauCeti.Topology.Order.ProjIcc

/-!
# Linear transport along a curve in a bundle chart

For a time-dependent covariant derivative and tangent endomorphism, the coordinate equation
subtracts the connection term from the coordinate reading of the endomorphism.
Continuity of this combined coefficient on a closed interval suffices, even when neither term
has a global continuous extension on its own.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

open CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M}

section Coefficient

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- The chart coefficient for `alongCurve (c t) γ W t = A t (W t)`: conjugate `A` by the
tangent trivialization and subtract the connection evaluated on the chart velocity. -/
def linearTransportChartCoefficient
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : ∀ t, TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t)) (x : M) (t : ℝ) : E →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) x
  (e.continuousLinearMapAt ℝ (γ t)).comp ((A t).comp (e.symmL ℝ (γ t))) -
    (christoffelMap (Module.finBasis ℝ E)
      ((c t).isCovariantDerivativeOn (s := e.baseSet)) (γ t)).flip
        (deriv (extChartAt I x ∘ γ) t)

/-- The linear chart coefficient is the coordinate endomorphism minus the connection term. -/
theorem linearTransportChartCoefficient_def
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : ∀ t, TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t)) (x : M) (t : ℝ) :
    linearTransportChartCoefficient c A x t =
      let e := trivializationAt E (TangentSpace I) x
      (e.continuousLinearMapAt ℝ (γ t)).comp ((A t).comp (e.symmL ℝ (γ t))) -
        (christoffelMap (Module.finBasis ℝ E)
          ((c t).isCovariantDerivativeOn (s := e.baseSet)) (γ t)).flip
            (deriv (extChartAt I x ∘ γ) t) := by
  unfold linearTransportChartCoefficient
  rfl

end Coefficient

variable [IsManifold I 2 M]

/-- A continuous chart coefficient for a linear tangent equation on `[a, b]` gives a field
solving it at every point of the closed interval, with any prescribed value at `t₀ ∈ [a, b]`. -/
theorem exists_alongCurve_eq_linear_Icc
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : ∀ t, TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t)) {x : M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 1 γ t)
    (hx : MapsTo γ (Icc a b) (trivializationAt E (TangentSpace I) x).baseSet)
    (hA : ContinuousOn (linearTransportChartCoefficient (γ := γ) c A x) (Icc a b))
    (v : TangentSpace I (γ t₀)) :
    ∃ W : ∀ t, TangentSpace I (γ t), W t₀ = v ∧ ∀ t ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) t ∧
        alongCurve (c t) γ W t = A t (W t) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC, hEq⟩ := hA.exists_continuous_eqOn_Icc
  obtain ⟨W, hw, hW⟩ := exists_hasDerivAt_sectionCoord ht₀ hγ hx hC v
  refine ⟨W, hw, fun t ht ↦ ⟨(hW t ht).1, ?_⟩⟩
  have hd := differentiableAt_sectionCoord γ W ((hW t ht).1.mdifferentiableAt one_ne_zero)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hchart := symmL_alongCurveInChartWithin (c t) γ W (s := univ) (hx ht)
    ((hγ t ht).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt hd.differentiableWithinAt
  rw [← alongCurveWithin_of_mem_nhds (c t) γ W univ_mem, ← hchart]
  simp only [alongCurveInChartWithin_apply, derivWithin_univ]
  rw [(hW t ht).2.deriv, hEq ht]
  -- Expose the inverse trivialization in the chart formula before cancelling the connection term.
  change (trivializationAt E (TangentSpace I) x).symmL ℝ (γ t)
    (linearTransportChartCoefficient (γ := γ) c A x t (sectionCoord ℝ γ W x t) + _) = A t (W t)
  rw [linearTransportChartCoefficient_def]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    sub_add_cancel, sectionCoord_apply,
    (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt (hx ht)]

end TauCeti.Manifold
