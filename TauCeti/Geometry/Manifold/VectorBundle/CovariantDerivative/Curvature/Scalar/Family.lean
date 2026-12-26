/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates

/-!
# Scalar curvature of smooth metric families

The scalar curvature of a jointly smooth family of native Riemannian metrics is jointly
continuous in time and space. This follows from the native coordinate two-jet formula.
It provides the closed-slab continuity needed by scalar Ricci-flow comparison.

## References

* P. Topping, *Lectures on the Ricci Flow*, Section 2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.IsSmoothMetricFamilyOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Native scalar curvature is jointly continuous for a smooth positive metric family.
No compactness, connectedness, or flow equation is required. -/
theorem continuous_scalarCurvature
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) :
    Continuous (fun q : ℝ × M ↦ (r q.1).scalarCurvature q.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  let b := Module.finBasis ℝ E
  obtain ⟨h₀, h₁, h₂⟩ :=
    hr.continuousAt_chartMetric_jets b x (t := t) (mem_extChartAt_target x)
  apply continuousAt_scalarCurvature_of_continuousAt_chartMetric b r _ h₀ h₁ h₂
  rw [ModelWithCorners.Boundaryless.range_eq_univ, interior_univ]
  trivial

end TauCeti.IsSmoothMetricFamilyOn

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- Scalar curvature is continuous on a closed slab where the metric coefficients
are jointly smooth within the slab. -/
theorem continuousOn_scalarCurvature_Icc {a b : ℝ}
    (hr : IsSmoothMetricFamilyOn r (Icc a b)) :
    ContinuousOn (fun p : ℝ × M ↦ (r p.1).scalarCurvature p.2) (Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨f, k, hf, hmem, hk, hright⟩ := exists_contDiff_surjOn_Icc_of_le hab
    have hcomp : IsSmoothMetricFamilyOn (r ∘ f) univ :=
      hr.comp hf.contDiffOn (fun t _ ↦ hmem t)
    exact continuousOn_prod_of_comp_time hk.continuousOn
      (fun t ht ↦ hright t ht) Subset.rfl
      hcomp.continuous_scalarCurvature.continuousOn
  · have hempty : Icc a b = ∅ := Icc_eq_empty hab
    simp [hempty]

end TauCeti.Manifold
