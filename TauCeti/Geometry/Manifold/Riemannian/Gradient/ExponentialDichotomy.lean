/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChartDerivative
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Hyperbolic
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace

/-!
# Exponential dichotomy of the negative gradient at a nondegenerate critical point

The gradient derivative is symmetric in the tangent metric, whereas the local graph theorem
needs exponential estimates in the model norm. The roots of the characteristic polynomial
give hyperbolicity and count the unstable dimension independently of the norm. If the model space
is an inner product space, the chart derivative of the negative gradient has a Lyapunov form for
that inner product
(`TauCeti.IsManifoldNondegenerateCriticalPoint.hasLyapunovForm_neg_mgradient`).
-/

public section

open Bundle Module
open scoped Manifold NNReal InnerProductSpace

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}

variable [IsManifold I 2 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (h : IsManifoldNondegenerateCriticalPoint I f x)
  (hgrad : MDifferentiableAt I I.tangent
    (fun y ↦ (mgradient I f y : TangentBundle I M)) x)

include h hgrad

private theorem hyperbolic_and_finrank_neg_mgradient :
    let D := (vectorFieldChartDerivative I (mgradient I f) x).toContinuousLinearMap
    (∀ z : ℂ, Polynomial.aeval z ((-D : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0) ∧
      finrank ℝ (-D).unstableSubspace = manifoldMorseIndex I f x := by
  intro D
  obtain ⟨hf, hcrit, hinv⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp h
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  -- The tangent fibre and the chart model have the same underlying topological vector space.
  let T : TangentSpace I x →L[ℝ] TangentSpace I x := D
  have hT : (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x).IsSymmetric := fun v w ↦ by
    rw [real_inner_comm]
    exact inner_vectorFieldChartDerivative_mgradient_comm hgrad hf hcrit v w
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv ↦ hinv.injective ?_
    rw [map_zero]
    exact (vectorFieldChartDerivative_mgradient_apply_eq_zero_iff hgrad hf hcrit v).mp hv
  have hL := ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective hT hinj
  refine ⟨fun _ ↦ hL.neg.re_ne_zero_of_aeval_charpoly_eq_zero, ?_⟩
  have hd : finrank ℝ D.stableSubspace = finrank ℝ T.stableSubspace :=
    (ContinuousLinearMap.finrank_stableSubspace_eq_card_filter_aroots (A := D)
      (fun _ ↦ hL.re_ne_zero_of_aeval_charpoly_eq_zero)).trans
        hL.finrank_stableSubspace_eq_card_filter_aroots.symm
  have hs : T.stableSubspace = hT.negativeSpectralSubspace rfl := by
    apply SetLike.coe_injective
    rw [ContinuousLinearMap.coe_stableSubspace, hT.stableSet_flow_eq_negativeSpectralSubspace rfl]
  rw [ContinuousLinearMap.unstableSubspace_neg, hd, hs, hT.finrank_negativeSpectralSubspace,
    manifoldMorseIndex_eq_sigNeg_criticalHessian]
  refine (hT.sigNeg_eq_ncard_eigenvalues_neg rfl fun v ↦ ?_).symm
  rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    real_inner_comm]
  exact (inner_vectorFieldChartDerivative_mgradient hgrad hf hcrit v v).symm

/-- A nondegenerate critical point where the gradient is differentiable is a hyperbolic zero of the
negative gradient: no complex root of the characteristic polynomial of its chart derivative lies on
the imaginary axis. -/
theorem re_ne_zero_of_aeval_charpoly_neg_mgradient {z : ℂ}
    (hz : Polynomial.aeval z (vectorFieldChartDerivative I (-mgradient I f) x).charpoly = 0) :
    z.re ≠ 0 := by
  refine (h.hyperbolic_and_finrank_neg_mgradient hgrad).1 z ?_
  rwa [ContinuousLinearMap.toLinearMap_neg, LinearMap.coe_toContinuousLinearMap,
    ← vectorFieldChartDerivative_neg]

/-- At a nondegenerate critical point where the gradient is differentiable, the chart
derivative of the negative gradient admits an exponential dichotomy in the model norm.
The rank of the complementary projection equals the Morse index. -/
theorem exists_stableProjection_exponential_bounds_neg_mgradient :
    let A := (vectorFieldChartDerivative I (-mgradient I f) x).toContinuousLinearMap
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧
      finrank ℝ P.range = finrank ℝ E - manifoldMorseIndex I f x ∧
      finrank ℝ (ContinuousLinearMap.id ℝ E - P).range = manifoldMorseIndex I f x ∧
      ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : E,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : E,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  dsimp only
  rw [vectorFieldChartDerivative_neg, map_neg]
  obtain ⟨hroots, hdim⟩ := h.hyperbolic_and_finrank_neg_mgradient hgrad
  obtain ⟨P, hP, hAP, K, α, hK, hα, hs, hu⟩ :=
    ContinuousLinearMap.exists_projection_exponential_bounds_of_charpoly _ hroots
  have hr := ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds
    (K := K) (alpha := α) hα hP hAP hs hu
  have hu' := (congrArg (fun U : Submodule ℝ E ↦ finrank ℝ U) hr).trans hdim
  refine ⟨P, hP, hAP, ?_, hu', K, α, hK, hα, hs, hu⟩
  have hker : LinearMap.ker (P : E →ₗ[ℝ] E) = (ContinuousLinearMap.id ℝ E - P).range :=
    LinearMap.IsIdempotentElem.ker_eq_range (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP)
  have hsum := (P : E →ₗ[ℝ] E).finrank_range_add_finrank_ker
  rw [hker, hu'] at hsum
  exact Nat.eq_sub_of_add_eq hsum

omit h hgrad in
open ContinuousLinearMap in
/-- At a nondegenerate critical point where the gradient is differentiable, the chart derivative of
the negative gradient has a Lyapunov form for the inner product of the model space, which need not
be the metric at the point: if `A` is this derivative, then `Hess f (A v, v) < 0` for `v ≠ 0`. -/
theorem hasLyapunovForm_neg_mgradient
    {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}
    (h : IsManifoldNondegenerateCriticalPoint I f x)
    (hgrad : MDifferentiableAt I I.tangent
      (fun y ↦ (mgradient I f y : TangentBundle I M)) x) :
    (vectorFieldChartDerivative I (-mgradient I f) x).toContinuousLinearMap.HasLyapunovForm := by
  obtain ⟨hf, hcrit, hinv⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp h
  let D : E →L[ℝ] E := (vectorFieldChartDerivative I (mgradient I f) x).toContinuousLinearMap
  let B : E →L[ℝ] E →L[ℝ] ℝ := criticalHessian I f x
  have hD : D.HasLyapunovForm := by
    refine hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul.2
      fun ω v w hv hw ↦
        eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos (B := B)
          (criticalHessian_apply_swap hf) (fun v hv ↦ ?_) hv hw
    -- `Hess f (D v, v) = Hess f (v, D v) = g (D v, D v)`.
    have hne : D v ≠ 0 := fun h0 ↦ hv (hinv.injective
      (((vectorFieldChartDerivative_mgradient_apply_eq_zero_iff hgrad hf hcrit v).1 h0).trans
        (map_zero _).symm))
    exact (real_inner_self_pos (F := TangentSpace I x).2 hne).trans_eq
      ((inner_vectorFieldChartDerivative_mgradient hgrad hf hcrit v (D v)).trans
        (criticalHessian_apply_swap hf v (D v)))
  have hneg : (vectorFieldChartDerivative I (-mgradient I f) x).toContinuousLinearMap = -D := by
    rw [vectorFieldChartDerivative_neg, map_neg]
  exact hneg ▸ hD.neg

end TauCeti.IsManifoldNondegenerateCriticalPoint
