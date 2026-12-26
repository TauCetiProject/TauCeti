/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChartDerivative
public import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Embedded
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Descent

/-!
# Embedded stable and unstable manifolds of a negative gradient

At a nondegenerate critical point of a `C^(n+1)` function, the stable and unstable sets for
the complete negative gradient flow of a `C^n` Riemannian metric are embedded `C^n`
submanifolds. The unstable dimension is the Morse index, and the stable dimension is its
complement. This includes `n = 1` and requires no special form of the metric near the point.

The gradient derivative is symmetric in the tangent metric, whereas the local graph theorem
needs exponential estimates in the model norm. We pass between the two via the characteristic
polynomial. Its roots give hyperbolicity and count the unstable dimension independently of
the norm. Strict decrease of the function along nonconstant orbits then gives global
embeddedness by the trapping argument of
`TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Embedded`.
-/

public section

open Bundle Module VectorField
open scoped ContDiff Manifold NNReal InnerProductSpace

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}

section Linearization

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

/-- The chart derivative of the negative gradient admits an exponential dichotomy in the
model norm. The complementary projection has rank the Morse index. -/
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
  intro A
  have he : A = -(vectorFieldChartDerivative I (mgradient I f) x).toContinuousLinearMap := by
    unfold A
    rw [vectorFieldChartDerivative_def, vectorFieldChartDerivative_def, mpullback_neg]
    exact congrArg (fun L : E →L[ℝ] E ↦ L.toLinearMap.toContinuousLinearMap)
      (fderiv_neg (f := (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (mgradient I f) : E → E))
        (𝕜 := ℝ) (x := extChartAt I x x))
  rw [he]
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

end Linearization

variable [T2Space M] {n : ℕ} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
  (h : IsManifoldNondegenerateCriticalPoint I f x) (hn : 1 ≤ n)
  (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hc : IsCompleteVectorField (-mgradient I f))

include h

private theorem embedded_neg_mgradient :
    let φ := globalFlow (-mgradient I f)
      ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc
    (∀ y ∈ φ.stableSet x, IsEmbeddedSubmanifoldAt I n (finrank ℝ E - manifoldMorseIndex I f x)
      (φ.stableSet x) y) ∧
    (∀ y ∈ φ.unstableSet x, IsEmbeddedSubmanifoldAt I n (manifoldMorseIndex I f x)
      (φ.unstableSet x) y) := by
  intro φ
  have : IsManifold I n M := IsManifold.of_le (n := n + 1) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := n + 1) (by exact_mod_cast Nat.succ_le_succ hn)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  have hV := contMDiff_neg_mgradient (n := n) hf
  have hgrad := (contMDiff_mgradient (n := n) hf).mdifferentiable
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn) x
  have hx : (-mgradient I f) x = 0 := by
    rw [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff]
    exact (isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp h).2.1
  have hlt (y : M) (t : ℝ) (ht : 0 < t) (hne : φ t y ≠ y) : f (φ t y) < f y :=
    ContMDiff.apply_globalFlow_lt_of_smul_neg_mgradient _ hc
      (fun _ _ ↦ ⟨1, zero_le_one, (one_smul ℝ _).symm⟩) ht hne
  let A := (vectorFieldChartDerivative I (-mgradient I f) x).toContinuousLinearMap
  obtain ⟨P, hP, hAP, hds, hdu, K, α, -, hα, hs, hu⟩ :=
    h.exists_stableProjection_exponential_bounds_neg_mgradient hgrad
  rw [← hds, ← hdu]
  exact ⟨fun _ hy ↦ A.isEmbeddedSubmanifoldAt_stableSet_globalFlow P hs hu hα hP hAP hn hV hc
      hx (LinearMap.coe_toContinuousLinearMap _) hf.continuous hlt hy,
    fun _ hy ↦ A.isEmbeddedSubmanifoldAt_unstableSet_globalFlow P hs hu hα hP hAP hn hV hc
      hx (LinearMap.coe_toContinuousLinearMap _) hf.continuous hlt hy⟩

/-- The stable set of a nondegenerate critical point for the complete negative gradient
flow is an embedded submanifold of codimension the Morse index. -/
theorem isEmbeddedSubmanifoldAt_stableSet_globalFlow_neg_mgradient {y : M}
    (hy : y ∈ (globalFlow (-mgradient I f)
      ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).stableSet x) :
    IsEmbeddedSubmanifoldAt I n (finrank ℝ E - manifoldMorseIndex I f x)
      ((globalFlow (-mgradient I f)
        ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).stableSet x) y :=
  (h.embedded_neg_mgradient hn hf hc).1 y hy

/-- The unstable set of a nondegenerate critical point for the complete negative gradient
flow is an embedded submanifold of dimension the Morse index. -/
theorem isEmbeddedSubmanifoldAt_unstableSet_globalFlow_neg_mgradient {y : M}
    (hy : y ∈ (globalFlow (-mgradient I f)
      ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).unstableSet x) :
    IsEmbeddedSubmanifoldAt I n (manifoldMorseIndex I f x)
      ((globalFlow (-mgradient I f)
        ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).unstableSet x) y :=
  (h.embedded_neg_mgradient hn hf hc).2 y hy

end TauCeti.IsManifoldNondegenerateCriticalPoint
