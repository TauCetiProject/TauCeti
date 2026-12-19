/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family

/-!
# The regularized action density of a smooth metric family

Joint regularity on a backward time slab gives continuity of the density along a curve.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T : ℝ}

/-- The regularized action density is continuous on a subset of the square-time slab
if the curve is `C¹` at its points and the metric family is smooth on that slab. -/
theorem continuousOn_regularizedReducedActionDensity {γ : ℝ → M} {U : Set ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hγ : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ) I 1 γ s) (hU : U ⊆ Icc 0 B)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) :
    ContinuousOn (regularizedReducedActionDensity g T γ) U := by
  have hV : ContMDiffOn 𝓘(ℝ) I.tangent 0 (curveVelocityLift I γ) U :=
    fun s hs ↦ ((hγ s hs).contMDiffAt_curveVelocityLift (by norm_num)).contMDiffWithinAt
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 0 (fun s : ℝ ↦ T - s ^ 2) :=
    contMDiff_const.sub (contMDiff_id.pow 2)
  have htime := (Real.mapsTo_sub_sq_Icc (T := T) hB).mono_left hU
  have hkin : ContinuousOn (fun s ↦ (g (T - s ^ 2)).inner (γ s)
      (curveVelocity I γ s) (curveVelocity I γ s)) U := by
    apply (hg.contMDiffOn_inner_comp (by simp) ht.contMDiffOn
      htime hV hV).continuousOn.congr
    intro s _
    dsimp only
    rw [curveVelocityLift_apply]
  have hcont : ContinuousOn γ U := fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have hpot : ContinuousOn (fun s ↦ (g (T - s ^ 2)).scalarCurvature (γ s)) U :=
    (continuousOn_scalarCurvature_Icc g hg).comp
      (ht.continuous.continuousOn.prodMk hcont) (fun _ hs ↦ ⟨htime hs, mem_univ _⟩)
  rw [regularizedReducedActionDensity_def]
  exact (hkin.div_const 2).add
    (((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul hpot)

end TauCeti.Manifold
