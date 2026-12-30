/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Convex.Measure

/-!
# Length of a maximal integral curve

On a charted space with homogeneous extended norms on its tangent spaces, the length of a maximal
integral curve from `a` to `b` is the integral of its speed over the intersection of `(a, b)`
with its interval of existence. This works for arbitrary vector fields, even when the
interval of existence is empty or the selected curve is not continuous.
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ENNReal Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]

private theorem eNorm_tangent_zero (x : M) : ‖(0 : TangentSpace I x)‖ₑ = 0 := by
  simpa using eNorm_smul (0 : ℝ) (0 : TangentSpace I x)

/-- Only the part of `(a, b)` where a trajectory exists contributes to its length. Outside
the closure of the maximal interval, the curve is locally constant at its initial value.
The frontier of the maximal interval has measure zero. -/
theorem pathELength_maximalIntegralCurve_eq_setLIntegral
    {v : (x : M) → TangentSpace I x}
    {z : M} {a b : ℝ} :
    Manifold.pathELength I (maximalIntegralCurve v z) a b =
      ∫⁻ t in maximalIntegralCurveInterval v z ∩ Ioo a b,
        ‖curveVelocity I (maximalIntegralCurve v z) t‖ₑ := by
  have hcv : Convex ℝ (maximalIntegralCurveInterval v z) :=
    convex_iff_ordConnected.mpr ordConnected_maximalIntegralCurveInterval
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← setLIntegral_indicator isOpen_maximalIntegralCurveInterval.measurableSet]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [closure_ae_eq_of_null_frontier (hcv.addHaar_frontier volume)] with t hcl
  by_cases ht : t ∈ maximalIntegralCurveInterval v z
  · rw [indicator_of_mem ht, curveVelocity_apply]
    rfl
  · have heq : maximalIntegralCurve v z =ᶠ[𝓝 t] fun _ ↦ z := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt hcl.mp ht)] with u hu
      exact maximalIntegralCurve_eq_of_not_mem (fun h ↦ hu (subset_closure h))
    rw [indicator_of_notMem ht, heq.mfderiv_eq]
    simp [mfderiv_const, eNorm_tangent_zero]

/-- Once a maximal curve misses a nonnegative time, every sufficiently late segment
has zero length. No regularity of the field is needed. -/
theorem eventually_pathELength_maximalIntegralCurve_eq_zero
    {v : (x : M) → TangentSpace I x} {z : M}
    (h : ¬ Ici 0 ⊆ maximalIntegralCurveInterval v z) :
    ∀ᶠ t in atTop, ∀ s, Manifold.pathELength I (maximalIntegralCurve v z) t s = 0 := by
  obtain ⟨u, hu⟩ := eventually_atTop.1 (maximalIntegralCurve_eventuallyEq_of_not_Ici_subset h)
  filter_upwards [eventually_ge_atTop u] with t ht s
  rw [Manifold.pathELength_congr (γ' := fun _ ↦ z) fun r hr ↦ hu r (ht.trans hr.1)]
  simp [Manifold.pathELength_eq_lintegral_mfderiv_Icc, mfderiv_const, eNorm_tangent_zero]

end TauCeti.Manifold
