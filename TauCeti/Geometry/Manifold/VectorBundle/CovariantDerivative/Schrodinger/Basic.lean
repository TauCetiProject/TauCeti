/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.DifferentialOperator.Bochner.Section
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Schrödinger operators on a Riemannian vector bundle

Let `V` be a smooth real vector bundle with a smooth fibre metric over a Riemannian manifold `M`,
let `∇` be a smooth connection on `V`, and let `K` be a smooth section of the endomorphism bundle
`End V = Hom(V, V)`. The **Schrödinger operator** `∇*∇ + K` acts on the smooth sections of `V` by
`σ ↦ ∇*∇ σ + K σ`, where `∇*∇` is the rough Laplacian built with the Levi-Civita connection of `M`.
For `V` the pullback of the tangent bundle along a geodesic, or the normal bundle of a minimal
submanifold, operators of this form are the Jacobi operators of second variation formulas.

The endomorphism `K` enters through an operator of order zero, so `∇*∇ + K` is a differential
operator of order at most two of Laplace type, hence elliptic. Over a manifold without boundary,
when `∇` is compatible with the fibre metric and every `K x` is symmetric, it is formally
self-adjoint for the Riemannian volume.

## Main definitions

* `CovariantDerivative.smoothSchrodinger`: the operator `∇*∇ + K` on smooth sections.

## Main results

* `CovariantDerivative.smoothSchrodinger_mem_differentialOperators_two`: it has order at most two.
* `CovariantDerivative.isSectionLaplaceType_smoothSchrodinger`: it is of Laplace type.
* `CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothSchrodinger`: over a manifold
  without boundary, for a metric connection, the formal adjoint of `∇*∇ + K` is `∇*∇ + K'`, with
  `K'` the fibrewise adjoint of `K`.
* `CovariantDerivative.isFormalAdjoint_smoothSchrodinger_iff`: over a manifold without boundary it
  is formally self-adjoint exactly when `∇` is metric and `K` is symmetric.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §8, and Chapter III, §5.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (K : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯)

/-- The **Schrödinger operator** `σ ↦ ∇*∇ σ + K σ` of a smooth connection `∇` and a smooth
endomorphism field `K`, on the smooth sections of `V`. The rough Laplacian `∇*∇` is built with the
Levi-Civita connection. -/
def smoothSchrodinger : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  cov.smoothRoughLaplacian (leviCivitaConnection I M) + K.clmApplyLinearMap.restrictScalars ℝ

/-- The Schrödinger operator is the sum of the rough Laplacian and the action of `K`. -/
theorem smoothSchrodinger_apply (σ : Cₛ^∞⟮I; F, V⟯) :
    cov.smoothSchrodinger K σ =
      cov.smoothRoughLaplacian (leviCivitaConnection I M) σ + K.clmApply σ := by
  rw [smoothSchrodinger, LinearMap.add_apply, LinearMap.restrictScalars_apply,
    ContMDiffSection.clmApplyLinearMap_apply]

/-- The value of `∇*∇ σ + K σ` at a point. -/
@[simp]
theorem smoothSchrodinger_apply_apply (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.smoothSchrodinger K σ x =
      cov.roughLaplacian (leviCivitaConnection I M) σ x + K x (σ x) := by
  rw [smoothSchrodinger_apply, ContMDiffSection.coe_add, Pi.add_apply, smoothRoughLaplacian_apply,
    ContMDiffSection.clmApply_apply]

/-- Without zeroth-order term the Schrödinger operator is the rough Laplacian. -/
@[simp]
theorem smoothSchrodinger_zero :
    cov.smoothSchrodinger 0 = cov.smoothRoughLaplacian (leviCivitaConnection I M) := by
  ext σ x
  simp [smoothRoughLaplacian_apply]

/-- The Schrödinger operator is a differential operator of order at most two. -/
theorem smoothSchrodinger_mem_differentialOperators_two :
    cov.smoothSchrodinger K ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2 :=
  add_mem (cov.smoothRoughLaplacian_mem_differentialOperators_two _)
    (differentialOperators_mono (Nat.zero_le _)
      K.clmApplyLinearMap.restrictScalars_mem_differentialOperators_zero)

/-- **The Schrödinger operator is of Laplace type** with constant `1`, since `K` does not contribute
to the principal symbol of order two. In particular it is elliptic. -/
theorem isSectionLaplaceType_smoothSchrodinger [FiniteDimensional ℝ F] :
    IsSectionLaplaceType
      ⟨cov.smoothSchrodinger K, cov.smoothSchrodinger_mem_differentialOperators_two K⟩ 1 :=
  (cov.isSectionLaplaceType_smoothRoughLaplacian _).add_of_mem_differentialOperators_one
    (Q := ⟨_, differentialOperators_mono (Nat.zero_le _)
      K.clmApplyLinearMap.restrictScalars_mem_differentialOperators_zero⟩)
    (differentialOperators_mono (Nat.zero_le _)
      K.clmApplyLinearMap.restrictScalars_mem_differentialOperators_zero)

/-- **The formal adjoint of a Schrödinger operator.** Over a manifold without boundary, for a metric
connection `∇` and smooth endomorphism fields `K` and `K'` that are fibrewise adjoint to each other,
`∇*∇ + K` and `∇*∇ + K'` are formally adjoint for the Riemannian volume. -/
theorem IsMetricCompatible.isFormalAdjoint_smoothSchrodinger [I.Boundaryless]
    [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I ∞ F V] [MeasurableSpace M]
    [BorelSpace M] [SigmaCompactSpace M] {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {K K' : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}
    (hK : ∀ x v w, ⟪K x v, w⟫_ℝ = ⟪v, K' x w⟫_ℝ) :
    haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (cov.smoothSchrodinger K).IsFormalAdjoint (cov.smoothSchrodinger K')
      (riemannianVolume I M) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have h₂ := tsupport_differentialOperators_section_apply_subset
    (cov.smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection I M))
  have h₀ (K : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯) :=
    tsupport_differentialOperators_section_apply_subset
      K.clmApplyLinearMap.restrictScalars_mem_differentialOperators_zero
  exact hcov.isFormalAdjoint_smoothRoughLaplacian.add
    (LinearMap.isFormalAdjoint_of_forall_inner_eq fun σ τ x ↦ by simpa using hK x (σ x) (τ x))
    h₂ (h₀ K) h₂ (h₀ K')

/-- **Formal self-adjointness.** Over a manifold without boundary, `∇*∇ + K` is formally
self-adjoint for the Riemannian volume if and only if `∇` is compatible with the fibre metric and
every `K x` is symmetric. -/
theorem isFormalAdjoint_smoothSchrodinger_iff [I.Boundaryless] [FiniteDimensional ℝ F]
    [IsContMDiffRiemannianBundle I ∞ F V] [MeasurableSpace M] [BorelSpace M]
    [SigmaCompactSpace M] :
    haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (cov.smoothSchrodinger K).IsFormalAdjoint (cov.smoothSchrodinger K) (riemannianVolume I M) ↔
      cov.IsMetricCompatible ∧ ∀ x, (K x).toLinearMap.IsSymmetric := by
  have h := isFormalAdjoint_smul_smoothRoughLaplacian_add_iff (cov := cov) (one_ne_zero (α := ℝ))
    K.clmApplyLinearMap.restrictScalars_mem_differentialOperators_zero
  rw [one_smul] at h
  refine h.trans (and_congr_right fun _ ↦ ⟨fun hK x v w ↦ ?_, fun hK s t x ↦ ?_⟩)
  swap
  · simpa using hK x (s x) (t x)
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
  obtain ⟨t, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x w
  simpa using hK s t x

end CovariantDerivative
