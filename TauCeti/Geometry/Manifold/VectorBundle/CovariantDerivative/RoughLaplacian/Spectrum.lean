/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion.Integral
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

Every Hilbert basis `b` of `L²(V)` made of the values `bᵢ = J uᵢ` of weak eigensections
`uᵢ ∈ H¹(V)`, `Q(uᵢ, v) = μᵢ ⟪J uᵢ, J v⟫_{L²}` for the energy form `Q` and the value map `J`,
describes `H¹(V)` in coordinates `cᵢ = ⟪bᵢ, f⟫_{L²}`:

* `f ∈ L²(V)` is the value of a section in `H¹(V)` exactly when `∑ (μᵢ + 1) cᵢ² < ∞`
  (`CovariantDerivative.SobolevH1.mem_range_toLp_iff_summable`);
* the expansion `w = ∑ cᵢ uᵢ` of `w ∈ H¹(V)` converges in `H¹(V)`, and
  `‖w‖²_{H¹} = ∑ (μᵢ + 1) cᵢ²` (`CovariantDerivative.SobolevH1.hasSum_inner_toLp_smul`,
  `CovariantDerivative.SobolevH1.hasSum_norm_sq`);
* for any square-integrable form-space-valued function, the finite eigensection sums converge
  in the integrated squared norm
  (`CovariantDerivative.IsMetricCompatible.tendsto_integral_norm_sq_sum_inner_toLp_smul_sub`);
* a cofinal sequence of finite eigensums gives separability of the form space
  (`CovariantDerivative.IsMetricCompatible.separableSpace_sobolevH1_of_tendsto_finset`);
* dual norms sum the squares of the eigensection evaluations, weighted by `(μᵢ + 1)⁻¹`
  (`CovariantDerivative.IsMetricCompatible.hasSum_dual_norm_sq`);
* in any orthonormal family of weak eigensections only finitely many eigenvalues lie below a
  given bound (`CovariantDerivative.SobolevH1.finite_setOf_le_of_orthonormal`).

A smooth section `σ` with `∇*∇ σ = μ σ` is such a weak eigensection, by Green's identity
(`CovariantDerivative.SobolevH1.energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul`).

So `H¹(V)` is the form domain of `∇*∇`, with the `H¹` norm the graph norm of `(1 + ∇*∇)^{1/2}`
in the eigenbasis. These are the bundle versions of
`TauCeti.Manifold.SobolevH1.hasCompactResolvent_negLaplacian`,
`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace`,
`TauCeti.Manifold.SobolevH1.mem_range_toLp_iff_summable` and
`TauCeti.Manifold.SobolevH1.hasSum_norm_sq` for functions. The eigensection
expansions of the rough Laplacians of two bundles `V → M` and `W → N` are the input for comparing
the Sobolev space of the external tensor product `V ⊠ W` with completed tensor products of the
Sobolev spaces of the factors.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (the spectral decomposition of a self-adjoint elliptic operator on a
  compact manifold).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace Topology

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

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- The eigenvalue of a weak eigensection of `∇*∇` with nonzero value in `L²(V)` is nonnegative. -/
theorem nonneg_of_forall_energyForm_eq {w : cov.SobolevH1} {μ : ℝ}
    (hw : ∀ v, energyForm w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ) (hw₀ : toLp cov w ≠ 0) :
    0 ≤ μ := by
  have h := energyForm_self_nonneg w
  rw [hw, real_inner_self_eq_norm_sq] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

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
  refine ⟨s, b, μ, u, hb, fun x ↦ nonneg_of_forall_energyForm_eq (hQ x) ?_, hJu, hQ, hdom, hfin⟩
  rw [hJu x, ← congrFun hb x]
  exact b.orthonormal.ne_zero x

/-! ### `H¹(V)` in an eigenbasis -/

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- A weak eigensection `w ∈ H¹(V)` of `∇*∇`, with `Q(w, v) = μ ⟪J w, J v⟫_{L²}` for every
`v ∈ H¹(V)`, is an eigenvector of the `H¹` inner product relative to the `L²` inner product, with
eigenvalue `μ + 1`: `⟪w, v⟫_{H¹} = (μ + 1) ⟪J w, J v⟫_{L²}`. -/
theorem inner_eq_add_one_mul_inner_toLp {w : cov.SobolevH1} {μ : ℝ}
    (hw : ∀ v, energyForm w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ) (v : cov.SobolevH1) :
    ⟪w, v⟫_ℝ = (μ + 1) * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  have h := hw v
  rw [energyForm_apply] at h
  linear_combination h

/-- **Smooth eigensections are weak eigensections.** For a metric connection on a bundle over a
closed manifold, a smooth section `σ` with `∇*∇ σ = μ σ`, for the rough Laplacian built with the
Levi-Civita connection, satisfies `Q(σ, v) = μ ⟪J σ, J v⟫_{L²}` for every `v ∈ H¹(V)`. -/
theorem energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul
    (hcov : cov.IsMetricCompatible) {σ : Cₛ^∞⟮I; F, V⟯} {μ : ℝ}
    (hσ : cov.smoothRoughLaplacian (leviCivitaConnection I M) σ = μ • σ) (v : cov.SobolevH1) :
    energyForm (ofSmooth cov σ) v = μ * ⟪toLp cov (ofSmooth cov σ), toLp cov v⟫_ℝ := by
  rw [energyForm_comm, energyForm_ofSmooth_right hcov, hσ, map_smul, map_smul,
    real_inner_smul_right, real_inner_comm]

variable {ι : Type*} {u : ι → cov.SobolevH1} {μ : ι → ℝ}

/-- **Finitely many eigenvalues below any bound.** For a metric connection, in an orthonormal
family of values of weak eigensections `uᵢ` of `∇*∇` only finitely many eigenvalues `μᵢ` are at
most `C`. This is the Rellich–Kondrachov theorem: the family is bounded in `H¹(V)` below any
eigenvalue bound. -/
theorem finite_setOf_le_of_orthonormal (hcov : cov.IsMetricCompatible)
    (hu : Orthonormal ℝ (toLp cov ∘ u))
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (C : ℝ) :
    {i | μ i ≤ C}.Finite := by
  have h := isCoercive_innerSL.finite_setOf_le_of_orthonormal (isCompactOperator_toLp hcov) hu
    (κ := fun i ↦ μ i + 1)
    (fun i ↦ by linarith [nonneg_of_forall_energyForm_eq (hμ i) (hu.ne_zero i)]) (fun _ ↦ rfl)
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (hμ i) v))
    (C + 1)
  simpa only [add_le_add_iff_right] using h

variable {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- **`H¹(V)` in an eigenbasis.** If a Hilbert basis `b` of `L²(V)` consists of the values of weak
eigensections `uᵢ` of `∇*∇` with eigenvalues `μᵢ`, then `f ∈ L²(V)` is the value of some
`w ∈ H¹(V)` if and only if its coordinates satisfy `∑ (μᵢ + 1) ⟪bᵢ, f⟫² < ∞`. -/
theorem mem_range_toLp_iff_summable (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ)
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    f ∈ Set.range (toLp cov) ↔ Summable fun i ↦ (μ i + 1) * ⟪b i, f⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq (fun v w ↦ real_inner_comm w v) hu
    fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (hμ i) v)

/-- **The eigensection expansion converges in `H¹(V)`.** For a metric connection, if a Hilbert
basis `b` of `L²(V)` consists of the values of weak eigensections `uᵢ` of `∇*∇`, then every
`w ∈ H¹(V)` is the sum `∑ ⟪bᵢ, J w⟫_{L²} uᵢ`, converging in `H¹(V)`. -/
theorem hasSum_inner_toLp_smul (hcov : cov.IsMetricCompatible) (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (w : cov.SobolevH1) :
    HasSum (fun i ↦ ⟪b i, toLp cov w⟫_ℝ • u i) w :=
  isCoercive_innerSL.hasSum_inner_smul (fun v w ↦ real_inner_comm w v) (toLp_injective hcov) hu
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (hμ i) v)) w

/-- **The `H¹` norm in an eigenbasis.** For a metric connection, if a Hilbert basis `b` of `L²(V)`
consists of the values of weak eigensections `uᵢ` of `∇*∇` with eigenvalues `μᵢ`, then
`‖w‖²_{H¹} = ∑ (μᵢ + 1) ⟪bᵢ, J w⟫²_{L²}` for every `w ∈ H¹(V)`. -/
theorem hasSum_norm_sq (hcov : cov.IsMetricCompatible) (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (w : cov.SobolevH1) :
    HasSum (fun i ↦ (μ i + 1) * ⟪b i, toLp cov w⟫_ℝ ^ 2) (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (toLp_injective hcov) hu (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_add_one_mul_inner_toLp (hμ i) v)) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

/-- The squares of the values of a dual vector on the `L²`-normalized eigensections, weighted
by the inverse shifted eigenvalues, sum to its squared dual norm. -/
theorem _root_.CovariantDerivative.IsMetricCompatible.hasSum_dual_norm_sq
    (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    (f : StrongDual ℝ cov.SobolevH1) :
    HasSum (fun i ↦ (f (z i)) ^ 2 / (μ i + 1)) (‖f‖ ^ 2) :=
  IsCoercive.hasSum_sq_div_of_innerSL (toLp_injective hcov) hval
    (fun i v ↦ inner_eq_add_one_mul_inner_toLp (heig i) v) f

/-- The form space is separable if its eigensections have a cofinal sequence of finite sums. -/
theorem _root_.CovariantDerivative.IsMetricCompatible.separableSpace_sobolevH1_of_tendsto_finset
    (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) : SeparableSpace cov.SobolevH1 :=
  isCoercive_innerSL.separableSpace_of_tendsto_finset (fun v w ↦ real_inner_comm w v)
    (toLp_injective hcov) hval
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (heig i) v)) hK

/-- The finite eigensection sums converge in the integrated squared `H¹` norm for any
square-integrable form-space-valued function. -/
theorem
    _root_.CovariantDerivative.IsMetricCompatible.tendsto_integral_norm_sq_sum_inner_toLp_smul_sub
    (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → cov.SobolevH1} (hu : MemLp u 2 ν)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    Tendsto (fun n ↦ ∫ t, ‖(∑ i ∈ K n, ⟪e i, toLp cov (u t)⟫_ℝ • z i) - u t‖ ^ 2 ∂ν)
      atTop (𝓝 0) :=
  isCoercive_innerSL.tendsto_integral_norm_sq_sum_inner_smul_sub
    (fun v w ↦ real_inner_comm w v) (toLp_injective hcov) hval
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (heig i) v)) hu hK

end CovariantDerivative.SobolevH1
