/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Support
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Weak barriers on Grassmann-bundle varifolds

The Grassmann-bundle projection is proper. Consequently, a continuous test function positive
on every plane over a point is positive on every plane over some open neighborhood of the
point. If the test is integrable against a varifold, has nonpositive integral, and is
nonnegative almost everywhere for the varifold, that point lies outside the support of the weight.

For a stationary varifold finite on compact sets and a compactly supported C¹ field, apply
`notMem_support_weight_of_firstVariation_nonpos` with integrability supplied by
`integrable_tangentialDivergence I V hX hXc` and the sign premise supplied by
`((isStationary_iff I V).1 hV X hX hXc).le`.

## References

* B. White, *The maximum principle for minimal varieties of arbitrary codimension*,
  Comm. Anal. Geom. 18 (2010), 421–432, proof of Theorem 1.
* Riccardo Brasca, *ColdingMinicozziTheory*,
  [staged Grassmann-bundle barrier](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/25b939dc/ForTauCeti/Geometry/MeasureTheory/Varifold/BarrierBundle.lean),
  the source of this port.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.grassmannBundle

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

/-- **Weak tangential-divergence barrier.** Suppose a C¹ vector field has integrable tangential
divergence, nonpositive first variation, and nonnegative tangential divergence almost everywhere
for the varifold. Then its weight support excludes every point at which the divergence is
positive on every tangent plane. This applies when only the tested direction is admissible. -/
theorem notMem_support_weight_of_firstVariation_nonpos
    {V : Measure (G k)}
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hi : Integrable (tangentialDivergence I X) V)
    (hXnonneg : 0 ≤ᵐ[V] tangentialDivergence I X) (hδ : firstVariation I V X ≤ 0)
    {a : M} (hXa : ∀ p : G k, proj p = a → 0 < tangentialDivergence I X p) :
    a ∉ (weight V).support := by
  intro ha
  rw [firstVariation_def] at hδ
  rw [weight_def] at ha
  exact hδ.not_gt (integral_pos_of_mem_support_map measurable_proj
    (isProperMap_proj E (TangentSpace I) k).isClosedMap
    (continuous_tangentialDivergence I hX) hi hXnonneg ha hXa)

end FirstVariation

end TauCeti.grassmannBundle
