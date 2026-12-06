/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Weak barriers on Grassmann-bundle varifolds

The Grassmann-bundle projection is proper. Consequently, a continuous test function positive
on every plane over a point is positive on every plane over some open neighborhood of the
point. If a varifold has nonpositive integral against such a test and the test is nonnegative
almost everywhere for the varifold, that point lies outside the support of the weight.

## References

* B. White, *The maximum principle for minimal varieties of arbitrary codimension*,
  Comm. Anal. Geom. 18 (2010), 421–432, proof of Theorem 1.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.grassmannBundle

section Integral

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (Bundle.TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]
  {k : ℕ} {V : Measure (grassmannBundle F E k)}

/-- A continuous integrable test on the Grassmann bundle whose values are almost everywhere
nonnegative has strictly positive integral if it is positive on every plane over a point in
the weight support. -/
theorem integral_pos_of_mem_support_weight
    {D : grassmannBundle F E k → ℝ} (hD : Continuous D) (hi : Integrable D V)
    (hn : 0 ≤ᵐ[V] D) {a : B} (ha : a ∈ (weight V).support)
    (hp : ∀ p, proj p = a → 0 < D p) : 0 < ∫ p, D p ∂V := by
  let U : Set B := (proj '' {p | D p ≤ 0})ᶜ
  have hU : IsOpen U :=
    ((isProperMap_proj F E k).isClosedMap _ (isClosed_le hD continuous_const)).isOpen_compl
  have haU : a ∈ U := by
    rintro ⟨p, hp', hpa⟩
    exact (not_lt_of_ge hp') (hp p hpa)
  have hmass : 0 < V (proj ⁻¹' U) := by
    have h := ((Measure.mem_support_iff_forall a).1 ha) U (hU.mem_nhds haU)
    rwa [weight_apply hU.measurableSet] at h
  have hsub : proj ⁻¹' U ⊆ Function.support D := by
    intro p hpu
    exact (lt_of_not_ge fun hp' ↦ hpu ⟨p, hp', rfl⟩).ne'
  exact (integral_pos_iff_support_of_nonneg_ae hn hi).2
    (hmass.trans_le (measure_mono hsub))

end Integral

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

/-- **Weak tangential-divergence barrier.** Suppose a compactly supported vector field has
nonpositive first variation and nonnegative tangential divergence almost everywhere for the
varifold. Then its weight support excludes every point at which the divergence is positive on
every tangent plane. This applies when only the tested direction is admissible. -/
theorem notMem_support_weight_of_firstVariation_nonpos
    {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X)
    (hXnonneg : 0 ≤ᵐ[V] tangentialDivergence I X) (hδ : firstVariation I V X ≤ 0)
    {a : M} (hXa : ∀ p : G k, proj p = a → 0 < tangentialDivergence I X p) :
    a ∉ (weight V).support := by
  intro ha
  rw [firstVariation_def] at hδ
  exact hδ.not_gt (integral_pos_of_mem_support_weight (continuous_tangentialDivergence I hX)
    (integrable_tangentialDivergence I V hX hXc) hXnonneg ha hXa)

variable {I} in
/-- A stationary varifold cannot contain a point over which one compactly supported test field
has positive tangential divergence on every plane and nonnegative tangential divergence almost
everywhere for the varifold. -/
theorem IsStationary.notMem_support_weight_of_tangentialDivergence_pos
    {V : Measure (G k)} [IsFiniteMeasureOnCompacts V] (hV : IsStationary I V)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X)
    (hXnonneg : 0 ≤ᵐ[V] tangentialDivergence I X)
    {a : M} (hXa : ∀ p : G k, proj p = a → 0 < tangentialDivergence I X p) :
    a ∉ (weight V).support :=
  notMem_support_weight_of_firstVariation_nonpos I hX hXc hXnonneg
    ((isStationary_iff I V).1 hV X hX hXc).le hXa

end FirstVariation

end TauCeti.grassmannBundle
