/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric.LpIsometry
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.RiemannianBundle
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The realization of a Schrödinger operator on a vector bundle over a closed manifold

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a closed
Riemannian manifold `M` modelled on `ℝⁿ`, let `∇` be a metric connection on `V` and `K` a smooth
field of endomorphisms of `V`, with fibrewise adjoint `K'`. This file applies elliptic regularity to
the operator `∇*∇ + K` on `L²(V)` defined by its form on `H¹(V)`
(`CovariantDerivative.SobolevH1.schrodinger`), which is self-adjoint when `K' = K`.

Its graph consists of the pairs `(f, g)` with `⟪f, ∇*∇ φ + K' φ⟫ = ⟪g, φ⟫` for all smooth sections
`φ`, the `L²` weak solutions of `(∇*∇ + K) f = g`
(`mem_graph_schrodinger_iff_forall_inner_eq`). So it is the realization of `∇*∇ + K` as an
elliptic pseudodifferential operator (`Bundle.ContMDiffRiemannianMetric.realRealization`). For every
`K`, symmetric or not, its domain consists of the `f` with `1 ⊗ f` in the Sobolev space
`H²(M; ℂ ⊗ V)` of chart and frame data
(`mem_domain_schrodinger_iff_exists_sectionChartSobolevToLpSection_eq`).

For `K = 0` the operator is the rough Laplacian `∇*∇`
(`CovariantDerivative.SobolevH1.schrodinger_zero`). Its kernel consists of the smooth parallel
sections, and also of the sections `u ∈ L²(V)` whose distributional covariant derivative vanishes,
`∫ ⟪u, ∇*η⟫ dV = 0` for every smooth `V`-valued one-form `η`.

## Main results

All in the namespace `CovariantDerivative.SobolevH1`:

* `mem_graph_schrodinger_iff_forall_inner_eq`: the graph of `∇*∇ + K`, by weak equations.
* `mem_graph_schrodinger_iff_mem_graph_realRealization`,
  `mem_domain_schrodinger_iff_exists_sectionChartSobolevToLpSection_eq`: the operator is the
  pseudodifferential realization of `∇*∇ + K`, with domain `H²`.
* `exists_schrodinger_apply_eq_smul_iff_exists_smooth`: its eigenvectors are the classes of the
  smooth eigensections, so its spectrum is the set of eigenvalues of `∇*∇ + K` on smooth sections
  (`mem_spectrum_schrodinger_iff_hasEigenvalue`).
* `mem_ker_roughLaplacian_iff_exists_smooth`,
  `mem_ker_roughLaplacian_iff_forall_integral_inner_formalAdjoint_eq_zero`: the kernel for `K = 0`.

For symmetric `K`, a Hilbert basis of `L²(V)` consisting of eigenvectors is given by
`CovariantDerivative.exists_hilbertBasis_smoothSchrodinger_eq_smul`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5.
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions

namespace CovariantDerivative.SobolevH1

-- A smooth metric on the tangent bundle is continuous, and of class `C¹`.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V} [ContMDiffCovariantDerivative cov ∞]
  {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Weak equations -/

/-- **The graph of the Schrödinger operator, by weak equations.** Let `∇` be a metric connection on
a bundle over a closed manifold, and let `K` and `K'` be smooth fields of endomorphisms, fibrewise
adjoint to each other. Then `(f, g)` lies on the graph of `∇*∇ + K` exactly when
`⟪f, ∇*∇ φ + K' φ⟫_{L²} = ⟪g, φ⟫_{L²}` for every smooth section `φ`. For symmetric `K` one takes
`K' = K`. -/
theorem mem_graph_schrodinger_iff_forall_inner_eq
    {K' : Cₛ^∞⟮I₀; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯} (hcov : cov.IsMetricCompatible)
    (hK : ∀ x v w, ⟪K x v, w⟫_ℝ = ⟪v, K' x w⟫_ℝ) {f g : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    (f, g) ∈ (schrodinger cov K).graph ↔
      ∀ φ : Cₛ^∞⟮I₀; F, V⟯, ⟪f, toLp cov (ofSmooth cov (cov.smoothSchrodinger K' φ))⟫_ℝ =
        ⟪g, toLp cov (ofSmooth cov φ)⟫_ℝ := by
  have hweak {f g : LpSection ℝ F V 2 (riemannianVolume I₀ M)}
      (h : (f, g) ∈ (schrodinger cov K).graph) (φ : Cₛ^∞⟮I₀; F, V⟯) :
      ⟪f, toLp cov (ofSmooth cov (cov.smoothSchrodinger K' φ))⟫_ℝ =
        ⟪g, toLp cov (ofSmooth cov φ)⟫_ℝ := by
    obtain ⟨w, rfl, hw⟩ := mem_graph_schrodinger_iff.1 h
    rw [← hw, energyForm_comm, endomorphismForm_eq_of_forall_inner_eq hK,
      energyForm_add_endomorphismForm_ofSmooth_left hcov, real_inner_comm]
  refine ⟨hweak, fun h ↦ ?_⟩
  -- Let `(f', g')` be the point of the graph with `g' + c f' = g + c f`. Then `f - f'` is a weak
  -- solution of `(∇*∇ + K) u = -c u`, hence smooth, so `(f - f', -c (f - f'))` is on the graph too.
  obtain ⟨c, hB⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
  set f' := hB.formSolutionOperator (toLp cov) (g + c • f) with hf'
  have hmem : (f', g + c • f - c • f') ∈ (schrodinger cov K).graph := by
    rw [schrodinger_eq_formOperator hB,
      hB.mem_graph_formOperator_iff_formSolutionOperator denseRange_toLp]
    simp only [sub_add_cancel, ← hf']
  obtain ⟨σ, hσu, hσ⟩ :=
    exists_toLp_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_inner_eq hcov hK (u := f - f')
      (μ := -c) (f := 0) fun φ ↦ by
        rw [inner_sub_left, h φ, hweak hmem φ]
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left, map_zero, inner_zero_left]
        ring
  have hsum := add_mem hmem (mem_graph_schrodinger_toLp_ofSmooth (K := K) hcov σ)
  rw [hσ, add_zero, map_smul, map_smul, hσu] at hsum
  convert hsum using 1
  exact Prod.ext (by simp) (by simp only [Prod.mk_add_mk]; module)

/-! ### The `H²` realization -/

section Realization

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  (g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (hg₀ : ∀ x (v w : V x), g₀.toContinuousRiemannianMetric.inner x v w = ⟪v, w⟫_ℝ)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

/-- **The Schrödinger operator is the `H²` realization of `∇*∇ + K`.** For a metric connection `∇`
and a smooth field `K` of endomorphisms on a bundle `V` over a closed manifold, `(f, g)`
lies on the graph of the operator of the form `∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV` on `H¹(V)` exactly when it
lies on the graph of the realization of the elliptic operator `∇*∇ + K` whose domain is the Sobolev
space `H²` of chart and frame data
(`CovariantDerivative.SobolevH1.mem_domain_schrodinger_iff_exists_sectionChartSobolevToLpSection_eq`).
The smooth metric `g₀` is the metric of the fibres. -/
theorem mem_graph_schrodinger_iff_mem_graph_realRealization (hcov : cov.IsMetricCompatible)
    {f g : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    (f, g) ∈ (schrodinger cov K).graph ↔
      (WithFiberMetric.lpSectionEquiv _ 2 g₀.toContinuousRiemannianMetric hg₀ f,
          WithFiberMetric.lpSectionEquiv _ 2 g₀.toContinuousRiemannianMetric hg₀ g) ∈
        (g₀.realRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
          (cov.smoothSchrodinger K) zero_le_two).graph := by
  obtain ⟨K', hK⟩ := K.exists_forall_inner_apply_eq
  have hL := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (cov.smoothSchrodinger_mem_differentialOperators_two K)
  rw [Nat.cast_ofNat] at hL
  rw [mem_graph_schrodinger_iff_forall_inner_eq hcov hK,
    lpSectionEquiv_mem_graph_realRealization_iff_forall_inner_eq _ g₀ hg₀ he ψ t ρ hρ b hψ hρψ
      zero_le_two hL
      (cov.isSectionLaplaceType_smoothSchrodinger K).isSectionClassicalElliptic_complexifyLinearMap
      (hcov.isFormalAdjoint_smoothSchrodinger hK).symm]
  simp only [toLp_ofSmooth]

/-- **The domain of the Schrödinger operator is `H²`.** For a metric connection `∇` and a smooth
field `K` of endomorphisms on a bundle `V` over a closed manifold, a section `f ∈ L²(V)` lies in the
domain of the operator of the form `∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV` on `H¹(V)` exactly when `1 ⊗ f` lies
in the Sobolev space `H²(M; ℂ ⊗ V)` of chart and frame data. In particular the domain does not
depend on `K`. The smooth metric `g₀` is the metric of the fibres. -/
theorem mem_domain_schrodinger_iff_exists_sectionChartSobolevToLpSection_eq
    (hcov : cov.IsMetricCompatible) {f : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    letI := fun x ↦ g₀.complexificationNormedAddCommGroup x
    letI := fun x ↦ g₀.complexificationInnerProductSpace x
    letI := g₀.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    f ∈ (schrodinger cov K).domain ↔
      ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b 2,
        sectionChartSobolevToLpSection (riemannianVolume I₀ M) he ψ t ρ hρ b
            hasSmoothPositiveDensity_riemannianVolume hψ hρψ zero_le_two x =
          g₀.oneTmulLp _ 2
            (WithFiberMetric.lpSectionEquiv _ 2 g₀.toContinuousRiemannianMetric hg₀ f) := by
  have hL := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (cov.smoothSchrodinger_mem_differentialOperators_two K)
  rw [Nat.cast_ofNat] at hL
  -- The two operators have the same graph, so the same domain.
  have hdom : f ∈ (schrodinger cov K).domain ↔
      WithFiberMetric.lpSectionEquiv _ 2 g₀.toContinuousRiemannianMetric hg₀ f ∈
        (g₀.realRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
          (cov.smoothSchrodinger K) zero_le_two).domain := by
    rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff,
      (WithFiberMetric.lpSectionEquiv _ 2 g₀.toContinuousRiemannianMetric hg₀).surjective.exists]
    exact exists_congr fun g ↦ mem_graph_schrodinger_iff_mem_graph_realRealization g₀ hg₀ he ψ t ρ
      hρ b hψ hρψ hcov
  rw [hdom, g₀.mem_domain_realRealization_iff hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ
    b hψ hρψ zero_le_two hL
    (cov.isSectionLaplaceType_smoothSchrodinger K).isSectionClassicalElliptic_complexifyLinearMap]
  exact g₀.mem_domain_complexifiedRealization_iff hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
    hρ b hψ hρψ _ zero_le_two

end Realization

/-! ### Eigenvectors -/

/-- **The eigenvectors of the Schrödinger operator are the smooth eigensections.** For a metric
connection `∇` and a smooth field `K` of endomorphisms on a bundle over a closed manifold,
`f ∈ L²(V)` lies in the domain of `∇*∇ + K` with `(∇*∇ + K) f = μ f` exactly when `f` is the class
of a smooth section `σ` with `∇*∇ σ + K σ = μ σ`. -/
theorem exists_schrodinger_apply_eq_smul_iff_exists_smooth (hcov : cov.IsMetricCompatible)
    {μ : ℝ} {f : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    (∃ hf : f ∈ (schrodinger cov K).domain, schrodinger cov K ⟨f, hf⟩ = μ • f) ↔
      ∃ σ : Cₛ^∞⟮I₀; F, V⟯, toLp cov (ofSmooth cov σ) = f ∧
        cov.smoothSchrodinger K σ = μ • σ := by
  rw [LinearPMap.exists_apply_eq_iff_mem_graph]
  constructor
  · intro h
    obtain ⟨K', hK⟩ := K.exists_forall_inner_apply_eq
    simpa using exists_toLp_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_inner_eq hcov hK
      (u := f) (μ := μ) (f := 0) fun φ ↦ by
        rw [(mem_graph_schrodinger_iff_forall_inner_eq hcov hK).1 h φ, real_inner_smul_left]
        simp
  · rintro ⟨σ, rfl, hσ⟩
    simpa [hσ] using mem_graph_schrodinger_toLp_ofSmooth (K := K) hcov σ

/-- **The spectrum of the Schrödinger operator is the set of eigenvalues of `∇*∇ + K` on smooth
sections**, for a metric connection `∇` and a smooth field `K` of endomorphisms on a bundle
over a closed manifold. -/
theorem mem_spectrum_schrodinger_iff_hasEigenvalue (hcov : cov.IsMetricCompatible) {μ : ℝ} :
    μ ∈ (schrodinger cov K).spectrum ↔ End.HasEigenvalue (cov.smoothSchrodinger K) μ := by
  rw [mem_spectrum_schrodinger_iff hcov]
  constructor
  · rintro ⟨w, hw₀, hw⟩
    obtain ⟨σ, rfl, hσ⟩ :=
      exists_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_eq_mul_inner_add hcov (f := 0)
        (w := w) (μ := μ) fun φ ↦ by simpa using hw (ofSmooth cov φ)
    exact End.hasEigenvalue_of_hasEigenvector (x := σ)
      ⟨End.mem_eigenspace_iff.2 (by simpa using hσ), fun h ↦ hw₀ (by simp [h])⟩
  · intro h
    obtain ⟨σ, hσ, hσ₀⟩ := h.exists_hasEigenvector
    refine ⟨ofSmooth cov σ, ofSmooth_eq_zero_iff.not.2 hσ₀, fun v ↦ ?_⟩
    rw [energyForm_add_endomorphismForm_ofSmooth_left hcov, End.mem_eigenspace_iff.1 hσ, map_smul,
      map_smul, real_inner_smul_left]

/-- **The kernel of the Schrödinger operator** consists of the classes of the smooth sections `σ`
with `∇*∇ σ + K σ = 0`, for a metric connection `∇` and a smooth field `K` of endomorphisms
on a bundle over a closed manifold. -/
theorem mem_ker_schrodinger_iff (hcov : cov.IsMetricCompatible)
    {f : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    f ∈ (schrodinger cov K).ker ↔
      ∃ σ : Cₛ^∞⟮I₀; F, V⟯, toLp cov (ofSmooth cov σ) = f ∧ cov.smoothSchrodinger K σ = 0 := by
  have h := exists_schrodinger_apply_eq_smul_iff_exists_smooth (K := K) hcov (μ := 0) (f := f)
  simp only [LinearPMap.exists_apply_eq_iff_mem_graph, zero_smul] at h
  rw [LinearPMap.mem_ker_iff_mem_graph, h]
  exact exists_congr fun σ ↦ by rw [zero_smul ℝ σ]

/-! ### The kernel for `K = 0` -/

/-- **The kernel of `∇*∇` on `L²(V)` consists of the smooth parallel sections**: for a metric
connection `∇` on a bundle over a closed manifold, `f ∈ L²(V)` lies in the kernel of the rough
Laplacian, the operator `∇*∇ + K` for `K = 0`, exactly when `f` is the class of a smooth section `σ`
with `∇σ = 0`. -/
theorem mem_ker_roughLaplacian_iff_exists_smooth (hcov : cov.IsMetricCompatible)
    {f : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    f ∈ (roughLaplacian cov).ker ↔
      ∃ σ : Cₛ^∞⟮I₀; F, V⟯, toLp cov (ofSmooth cov σ) = f ∧ cov σ = 0 := by
  rw [← schrodinger_zero, mem_ker_schrodinger_iff hcov]
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [← hcov.roughLaplacian_eq_zero_iff_apply_eq_zero σ.contMDiff, smoothSchrodinger_zero]
  exact ⟨fun h ↦ funext fun x ↦ by rw [← smoothRoughLaplacian_apply, h]; rfl,
    fun h ↦ ContMDiffSection.ext fun x ↦ by rw [smoothRoughLaplacian_apply, h]; rfl⟩

/-- **The kernel of `∇*∇` on `L²(V)` consists of the sections with vanishing distributional
covariant derivative**: for a metric connection `∇` on a bundle over a closed manifold, `f ∈ L²(V)`
lies in the kernel of the rough Laplacian, the operator `∇*∇ + K` for `K = 0`, exactly when
`∫ ⟪f, ∇*η⟫ dV = 0` for every smooth `V`-valued one-form `η`. By
`CovariantDerivative.SobolevH1.mem_ker_roughLaplacian_iff_exists_smooth` such an `f` is almost
everywhere equal to a smooth parallel section. -/
theorem mem_ker_roughLaplacian_iff_forall_integral_inner_formalAdjoint_eq_zero
    (hcov : cov.IsMetricCompatible) {f : LpSection ℝ F V 2 (riemannianVolume I₀ M)} :
    f ∈ (roughLaplacian cov).ker ↔
      ∀ η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯,
        ∫ x, ⟪f x, cov.formalAdjoint (leviCivitaConnection I₀ M) η x⟫_ℝ ∂riemannianVolume I₀ M =
          0 := by
  constructor
  · intro hf η
    obtain ⟨σ, rfl, hσ⟩ := (mem_ker_roughLaplacian_iff_exists_smooth hcov).1 hf
    have h := hcov.integral_inner_formalAdjoint η.contMDiff σ.contMDiff isClosed_closure.isCompact
    rw [hσ] at h
    refine Eq.trans (integral_congr_ae ?_) (h.trans (by simp))
    filter_upwards [toLp_ofSmooth_ae_eq (cov := cov) σ] with x hx
    rw [hx, real_inner_comm]
  · intro h
    rw [← schrodinger_zero, LinearPMap.mem_ker_iff_mem_graph,
      mem_graph_schrodinger_iff_forall_inner_eq (K' := 0) hcov fun x v w ↦ by simp]
    intro φ
    rw [inner_zero_left, smoothSchrodinger_zero, smoothRoughLaplacian_eq_smoothFormalAdjoint_comp,
      LinearMap.comp_apply, LpSection.inner_def, ← h (cov.smoothCovariantDerivative φ)]
    refine integral_congr_ae ?_
    filter_upwards [toLp_ofSmooth_ae_eq (cov := cov) (cov.smoothFormalAdjoint
      (leviCivitaConnection I₀ M) (cov.smoothCovariantDerivative φ))] with x hx
    rw [hx, smoothFormalAdjoint_apply]

end CovariantDerivative.SobolevH1
