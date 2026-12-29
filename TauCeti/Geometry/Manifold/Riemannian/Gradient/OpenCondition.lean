/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.OpenCondition

/-!
# Open conditions on the gradient, as the metric varies

Let `f` be a `C²` function on a compact boundaryless manifold `M`, and `P` a condition on vector
fields which is open along `C¹` families: for every family `v s` of vector fields, `s ∈ ℝ`, which
is jointly `C¹` on `ℝ × M`, the parameters `s` with `P (v s)` form an open set. Conditions on
finitely many trajectories on a compact time interval, and on their first derivatives, are often of
this kind. This file proves that the smooth metrics `g` for which the gradient of `f` satisfies `P`
then form an open set, already for the topology of `C¹` convergence of metrics
(`Bundle.ContMDiffRiemannianMetric.isOpen_setOf_mgradient_of_forall_isOpen`).

Along a jointly `C¹` family of `C¹` metrics, the gradient of `f` is a jointly `C¹` family of vector
fields (`Bundle.ContMDiffRiemannianMetric.contMDiff_mgradient_family`), and a condition on metrics
which is open along such families is open
(`Bundle.ContMDiffRiemannianMetric.isOpen_chartCkTopology_of_forall_isOpen`).

## Main results

* `Bundle.ContMDiffRiemannianMetric.isOpen_setOf_mgradient_of_forall_isOpen`: a condition on vector
  fields which is open along `C¹` families is an open condition on the metric, when imposed on the
  gradient of a fixed `C²` function.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, AMS, 1997, §4, for
  testing openness along curves.
-/

public section

open Bundle TauCeti Topology
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {f : M → ℝ} {P : ((x : M) → TangentSpace I x) → Prop}

/-- **Open conditions on the gradient are open conditions on the metric.** Let `f` be a `C²`
function on a compact boundaryless manifold, and `P` a condition on vector fields such that, for
every family `v` of vector fields indexed by `ℝ` that is jointly `C¹` on `ℝ × M`, the parameters
`s` with `P (v s)` form an open set. Then the smooth metrics for which the gradient of `f`
satisfies `P` form an open set in the chart `C^k` topology, for every `k ≥ 1`. -/
theorem isOpen_setOf_mgradient_of_forall_isOpen [I.Boundaryless] {k : ℕ∞} (hk : 1 ≤ k)
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hP : ∀ v : ℝ → (x : M) → TangentSpace I x, ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) → IsOpen {s | P (v s)}) :
    IsOpen[chartCkTopology k]
      {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
        letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
        P (Manifold.mgradient I f)} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let Q (r : RiemannianMetric (fun x : M ↦ TangentSpace I x)) : Prop :=
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨r⟩
    P (Manifold.mgradient I f)
  have h := isOpen_chartCkTopology_of_forall_isOpen hk (P := fun g ↦ Q g.toRiemannianMetric)
    fun g hg ↦ hP _ (contMDiff_mgradient_family hg (hf.of_le (by norm_num)))
  simpa only [toRiemannianMetric_ofLE] using h

end Bundle.ContMDiffRiemannianMetric
