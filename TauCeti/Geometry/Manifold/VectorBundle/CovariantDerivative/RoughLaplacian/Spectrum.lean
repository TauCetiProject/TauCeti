/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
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
* `L²(V)` has a Hilbert basis of eigensections of `∇*∇`, with nonnegative eigenvalues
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
vector `x` lies in the domain, with `∇*∇ x = μ x • x` for an eigenvalue `μ x ≥ 0`. As in
`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace`, `L²(V)` is not assumed
separable and the basis is indexed by a set of vectors of `L²(V)`. -/
theorem exists_hilbertBasis_roughLaplacian_apply_eq_smul (hcov : cov.IsMetricCompatible) :
    ∃ (s : Set (LpSection ℝ F V 2 (riemannianVolume I M)))
      (b : HilbertBasis s ℝ (LpSection ℝ F V 2 (riemannianVolume I M))) (μ : s → ℝ),
      ⇑b = ((↑) : s → LpSection ℝ F V 2 (riemannianVolume I M)) ∧ (∀ x, 0 ≤ μ x) ∧
        ∀ x : s,
          ∃ hx : (x : LpSection ℝ F V 2 (riemannianVolume I M)) ∈ (roughLaplacian cov).domain,
          roughLaplacian cov ⟨x, hx⟩ = μ x • (x : LpSection ℝ F V 2 (riemannianVolume I M)) := by
  obtain ⟨s, b, κ, u, hb, -, -, hJu, heq, -⟩ :=
    isCoercive_innerSL.exists_hilbertBasis_forall_apply_eq_smul_inner
      (isCompactOperator_toLp hcov) denseRange_toLp fun v w ↦ real_inner_comm w v
  -- A variational eigensection with eigenvalue `κ` of the `H¹` inner product is a weak
  -- eigensection of `∇*∇` with eigenvalue `κ - 1`.
  have hQ (x : s) (v : cov.SobolevH1) :
      energyForm (u x) v = (κ x - 1) * ⟪toLp cov (u x), toLp cov v⟫_ℝ := by
    have h := heq x v
    rw [innerSL_apply_apply] at h
    rw [energyForm_apply]
    linear_combination h
  refine ⟨s, b, fun x ↦ κ x - 1, hb, fun x ↦ ?_, fun x ↦
    exists_roughLaplacian_apply_eq_smul_iff.2 ⟨u x, hJu x, hQ x⟩⟩
  have hnorm : ‖toLp cov (u x)‖ = 1 := by
    rw [hJu x, ← congrFun hb x]
    exact b.orthonormal.1 x
  have h := energyForm_self_nonneg (u x)
  rw [hQ x, real_inner_self_eq_norm_sq, hnorm] at h
  simpa using h

end CovariantDerivative.SobolevH1
