/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Positive definite nondegenerate metrics are Riemannian metrics

A nondegenerate metric of class `C^k` that is positive definite on every tangent space of a
finite-dimensional manifold is a `C^k` Riemannian metric. This is inverse to
`Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric`. It applies to the metric induced on a
submanifold by an indefinite metric, for instance on a spacelike submanifold of a Lorentzian
manifold.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.toContMDiffRiemannianMetric`: the Riemannian
  metric of a positive definite nondegenerate metric.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

/-- A nondegenerate metric that is positive definite on every tangent space, as a Riemannian metric
of the same class. -/
def toContMDiffRiemannianMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v) :
    ContMDiffRiemannianMetric I k E (TangentSpace I : M → Type _) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection g.toContMDiffSection <|
    (mem_positiveDefiniteBilinearSections _).2 ⟨(mem_symmetricBilinearSections _).2 g.apply_comm,
      hpos⟩

/-- The Riemannian metric of a positive definite nondegenerate metric has the same values. -/
@[simp]
theorem toContMDiffRiemannianMetric_inner (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v) (x : M) :
    (g.toContMDiffRiemannianMetric hpos).inner x = g x := by
  ext v w
  exact ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w

/-- Forgetting that the Riemannian metric of a positive definite nondegenerate metric is positive
definite gives back the metric. -/
@[simp]
theorem toNondegenerateMetric_toContMDiffRiemannianMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v) :
    (g.toContMDiffRiemannianMetric hpos).toNondegenerateMetric = g :=
  ext fun x v w ↦ by
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_eq_inner, toContMDiffRiemannianMetric_inner]

/-- A Riemannian metric is recovered from its nondegenerate metric. -/
@[simp]
theorem _root_.Bundle.ContMDiffRiemannianMetric.toContMDiffRiemannianMetric_toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I k E (TangentSpace I : M → Type _))
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g.toNondegenerateMetric x v v) :
    g.toNondegenerateMetric.toContMDiffRiemannianMetric hpos = g :=
  ContMDiffRiemannianMetric.ext fun x v w ↦ by
    rw [toContMDiffRiemannianMetric_inner, ContMDiffRiemannianMetric.toNondegenerateMetric_eq_inner]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
