/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
public import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Riemannian slices of a positive smooth metric family

A positive native smooth family of nondegenerate metrics determines native smooth Riemannian
slices with precisely the original coefficients, on any finite-dimensional manifold model.
The slice coefficients remain jointly smooth in the parameter and the base point. The parameter
space only needs its charted-space structure.

## Main results

* `ContMDiffNondegenerateMetricFamily.riemannianMetric`: the positive Riemannian slice.
* `ContMDiffNondegenerateMetricFamily.riemannianMetric_inner`: identification of its coefficients.
* `ContMDiffNondegenerateMetricFamily.contMDiff_riemannianMetric_inner`: joint smoothness.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (g : ContMDiffNondegenerateMetricFamily I M IP P)
  (hpos : ∀ q : P × M, ∀ v : TangentSpace I q.2, v ≠ 0 → 0 < g q v v)

/-- The positive Riemannian slice of the native family.
Its inner product is the original family coefficient; see `riemannianMetric_inner`. -/
def riemannianMetric (p : P) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection (g.metric p).toContMDiffSection
    ((mem_positiveDefiniteBilinearSections _).2
    ⟨(mem_symmetricBilinearSections _).2 (by
      intro x v w
      -- The single-metric coercion evaluates its underlying smooth section.
      rw [show (g.metric p).toContMDiffSection x v w = (g.metric p) x v w from rfl,
        show (g.metric p).toContMDiffSection x w v = (g.metric p) x w v from rfl,
        metric_apply]
      exact g.apply_comm (p, x) v w), by
      intro x v hv
      rw [show (g.metric p).toContMDiffSection x v v = (g.metric p) x v v from rfl,
        metric_apply]
      exact hpos (p, x) v hv⟩)

/-- The Riemannian slice uses precisely the original family coefficients. -/
@[simp]
theorem riemannianMetric_inner (p : P) (x : M) (v w : TangentSpace I x) :
    (g.riemannianMetric hpos p).inner x v w = g (p, x) v w := by
  rw [riemannianMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    show (g.metric p).toContMDiffSection x v w = (g.metric p) x v w from rfl,
    metric_apply]

/-- The native Riemannian coefficients retain the family's joint smoothness. -/
theorem contMDiff_riemannianMetric_inner :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        ((g.riemannianMetric hpos q.1).inner q.2)) := by
  have hinner (p : P) (x : M) : (g.riemannianMetric hpos p).inner x = g (p, x) := by
    ext v w
    exact g.riemannianMetric_inner hpos p x v w
  simpa only [hinner] using g.contMDiff

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
