/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Rellich

/-!
# The eigensection expansion of the rough Laplacian

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
manifold `M` without boundary with a smooth Riemannian metric, and let `∇` be a smooth connection
on `V` compatible with the metric. The rough Laplacian `∇*∇` is realized on `L²(V)` as the operator
of the energy form on the Sobolev space `H¹(V)`
(`CovariantDerivative.SobolevH1.roughLaplacian`). Since the value map `H¹(V) → L²(V)` is compact
(`CovariantDerivative.SobolevH1.isCompactOperator_toLp`), this file proves the spectral theorem for
`∇*∇`:

* it has compact resolvent
  (`CovariantDerivative.SobolevH1.hasCompactResolvent_roughLaplacian`);
* `L²(V)` has a Hilbert basis of eigensections of `∇*∇`, the values of weak eigensections in
  `H¹(V)`, with nonnegative eigenvalues, only finitely many below any bound
  (`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`).

These are the bundle versions of `TauCeti.Manifold.SobolevH1.hasCompactResolvent_negLaplacian` and
`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace` for functions. The eigensection
expansions of the rough Laplacians of two bundles `V → M` and `W → N` are the input for comparing
the Sobolev space of the external tensor product `V ⊠ W` with completed tensor products of the
Sobolev spaces of the factors.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (the spectral decomposition of a self-adjoint elliptic operator on a
  compact manifold).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRoughLaplacianSpectrum :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **The rough Laplacian has compact resolvent**, by the Rellich–Kondrachov theorem for sections.
-/
theorem hasCompactResolvent_roughLaplacian (hcov : cov.IsMetricCompatible) :
    (roughLaplacian cov).HasCompactResolvent := by
  rw [roughLaplacian_def]
  exact isCoercive_innerSL.hasCompactResolvent_formOperator (isCompactOperator_toLp hcov)
    denseRange_toLp

/-- **The eigensection expansion of the rough Laplacian.** For a metric connection on a bundle over
a closed manifold, `L²(V)` has a Hilbert basis consisting of eigensections of `∇*∇`: every basis
vector `x` is the value of a weak eigensection `u x ∈ H¹(V)`, with
`Q(u x, v) = μ x ⟪x, J v⟫_{L²}` for every `v ∈ H¹(V)`, so it lies in the domain with
`∇*∇ x = μ x • x`. The eigenvalues `μ x` are nonnegative, and only finitely many basis vectors
have eigenvalue below any given bound. As in
`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace`, `L²(V)` is not assumed
separable and the basis is indexed by a set of vectors of `L²(V)`. -/
theorem exists_hilbertBasis_roughLaplacian_apply_eq_smul (hcov : cov.IsMetricCompatible) :
    ∃ (s : Set (LpSection ℝ F V 2 (riemannianVolume I M)))
      (b : HilbertBasis s ℝ (LpSection ℝ F V 2 (riemannianVolume I M))) (μ : s → ℝ)
      (u : s → cov.SobolevH1),
      ⇑b = ((↑) : s → LpSection ℝ F V 2 (riemannianVolume I M)) ∧ (∀ x, 0 ≤ μ x) ∧
        (∀ x, toLp cov (u x) = x) ∧
        (∀ x v, energyForm (u x) v = μ x * ⟪toLp cov (u x), toLp cov v⟫_ℝ) ∧
        (∀ x : s,
          ∃ hx : (x : LpSection ℝ F V 2 (riemannianVolume I M)) ∈ (roughLaplacian cov).domain,
          roughLaplacian cov ⟨x, hx⟩ = μ x • (x : LpSection ℝ F V 2 (riemannianVolume I M))) ∧
        ∀ C : ℝ, {x : s | μ x ≤ C}.Finite := by
  rw [roughLaplacian_def]
  obtain ⟨s, b, μ, u, hb, -, hJu, hQ, hdom, hfin⟩ :=
    isCoercive_innerSL.exists_hilbertBasis_formOperator (isCompactOperator_toLp hcov)
      denseRange_toLp inner_eq_energyForm_add energyForm_comm
  refine ⟨s, b, μ, u, hb, fun x ↦ ?_, hJu, hQ, hdom, hfin⟩
  -- The eigenvalue is the energy of the unit vector `x`, which is nonnegative.
  have hnorm : ‖toLp cov (u x)‖ = 1 := by
    rw [hJu x, ← congrFun hb x]
    exact b.orthonormal.1 x
  have h := energyForm_self_nonneg (u x)
  rw [hQ x, real_inner_self_eq_norm_sq, hnorm] at h
  simpa using h

end CovariantDerivative.SobolevH1
