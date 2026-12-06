/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint
public import TauCeti.MeasureTheory.Function.LpSection.RestrictScalars

/-!
# The domain of the rough Laplacian of a Hermitian bundle is `H²`

Let `M` be a closed manifold modelled on `ℝⁿ` with a smooth Riemannian metric and its Riemannian
volume `dV`, let `E` be a smooth complex vector bundle over `M` with a Hermitian metric whose real
part is a smooth Riemannian metric, and let `∇` be a complex-linear connection on `E` which is
metric for that real part. The rough Laplacian `∇*∇` has two self-adjoint realizations on `L²(E)`:

* the **form realization** `CovariantDerivative.SobolevH1.roughLaplacian ∇`, the operator of the
  energy form `Q(σ, τ) = ∫ ⟪∇σ, ∇τ⟫ dV` on the Sobolev space `H¹(E)` of `∇`, on the real space
  `L²(E)` of the underlying real bundle with the real parts of the Hermitian inner products; its
  domain is the maximal weak domain `{f ∈ H¹(E) | v ↦ Q(f, v) is L²-bounded}`;
* the **`H²` realization** `TauCeti.sectionChartSobolevRealization` of the complex-linear operator
  `∇*∇` (`CovariantDerivative.complexSmoothRoughLaplacian`), an elliptic classical
  pseudodifferential operator of order `2`, on the complex space `L²(E)`, whose domain is the
  Sobolev space `H²(M; E)` of chart and frame data (`TauCeti.sectionChartSobolevSpace`).

The real and complex spaces `L²(E)` have the same elements (`TauCeti.LpSection.complexToReal`).
This file shows that the two realizations are the same operator: a pair `(f, g)` of `L²` sections
lies on the graph of the form realization exactly when it lies on the graph of the `H²` realization
(`SobolevH1.mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization`, in the
namespace `CovariantDerivative`). In particular the domain of the form realization is exactly
`H²(M; E)` (`SobolevH1.mem_domain_roughLaplacian_iff_exists_sectionChartSobolevToLpSection_eq`),
where the form realization takes the values of the `H²` realization
(`CovariantDerivative.SobolevH1.roughLaplacian_complexToReal`). So the energy-form construction and
the pseudodifferential construction of the Laplace-type operator `∇*∇` give the same analytic
object.

## The argument

Both inclusions come from self-adjointness, together with elliptic regularity, as for the scalar
Laplacian
(`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization`).

* If `(f, g)` lies on the graph of the form realization, then `f` is a weak solution of
  `∇*∇ f = g`: since the form realization is symmetric and agrees with `∇*∇` on smooth sections,
  `re ⟪f, ∇*∇ u⟫ = re ⟪g, u⟫` for every smooth section `u`, and applying this to `i u` gives the
  imaginary parts, since `∇*∇` is complex linear. Elliptic regularity for weak `L²` solutions
  (`IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq`, in
  the namespace `TauCeti`) puts `f` in `H²(M; E)`, and since the `H²` realization is symmetric its
  value at `f` is `g`.
* Conversely let `(f, g)` lie on the graph of the `H²` realization. For every `h` in the domain of
  the form realization, the first step and the symmetry of the `H²` realization give
  `re ⟪∇*∇ h, f⟫ = re ⟪h, g⟫`, so `f` lies in the domain of the adjoint of the form realization,
  with value `g`, and the form realization is self-adjoint.

## Main results

All in the namespace `CovariantDerivative.SobolevH1`:

* `mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization`: the form realization of
  `∇*∇` is its `H²` realization.
* `mem_domain_roughLaplacian_iff_exists_sectionChartSobolevToLpSection_eq`: the domain of the form
  realization is `H²(M; E)`.
* `roughLaplacian_complexToReal`: on its domain, the form realization takes the values of the `H²`
  realization.
* `toLp_ofSmooth_eq_complexToReal`: the value in the real `L²(E)` of a smooth section, read in
  `H¹(E)`, is its class in the complex `L²(E)`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
* T. Kato, *Perturbation Theory for Linear Operators*, Chapter VI, §2 (the operator of a closed
  form).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace Distributions

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
  [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

local instance instIsContinuousRiemannianBundleTangentSpaceRoughLaplacianH2 :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceRoughLaplacianH2 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-! ### Smooth sections -/

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
include hE in
/-- The value in the real space `L²(E)` of a smooth section, read in `H¹(E)`, is its class in the
complex space `L²(E)`. -/
theorem toLp_ofSmooth_eq_complexToReal (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    toLp cov (ofSmooth cov u) = LpSection.complexToReal
      (ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  rw [toLp_ofSmooth, ContMDiffSection.toLp_apply, LpSection.complexToReal_ofCompactlySupported]

include hE hcov in
/-- The value in the real `L²` space of the class of the complex rough Laplacian of a smooth
section `u` is the value of the form realization at the class of `u`. -/
private theorem mem_graph_roughLaplacian_complexToReal_toLp
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    (LpSection.complexToReal (ContMDiffSection.toLp 2
        (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u),
      LpSection.complexToReal (ContMDiffSection.toLp 2
        (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ u))) ∈
      (roughLaplacian cov).graph := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have hL : cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ u =
      cov.smoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) u :=
    LinearMap.congr_fun (cov.restrictScalars_complexSmoothRoughLaplacian _ hJ) u
  rw [← toLp_ofSmooth_eq_complexToReal (cov := cov) hE, hL,
    ← toLp_ofSmooth_eq_complexToReal (cov := cov) hE]
  exact mem_graph_roughLaplacian_toLp_ofSmooth hcov u

include hE hcov in
/-- **A pair on the graph of the form realization is a weak solution.** If `(f, g)` lies on the
graph of the form realization of `∇*∇`, then `⟪f, ∇*∇ u⟫ = ⟪g, u⟫` in the complex `L²(E)` for every
smooth section `u`. The real parts come from the symmetry of the form realization, and the
imaginary parts from the real parts at `i u`. -/
private theorem inner_toLp_complexSmoothRoughLaplacian_eq_of_mem_graph
    {f g : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (h : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      haveI := hE
      haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
      (LpSection.complexToReal f, LpSection.complexToReal g) ∈ (roughLaplacian cov).graph)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ⟪f, ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ u)⟫_ℂ =
      ⟪g, ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u⟫_ℂ := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have hre (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      RCLike.re ⟪f, ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
          u)⟫_ℂ =
      RCLike.re ⟪g, ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u⟫_ℂ := by
    have hu := mem_graph_roughLaplacian_complexToReal_toLp hJ hE hcov u
    have hs := isSelfAdjoint_roughLaplacian.mem_graph_iff_forall_inner_eq.1 h
      ⟨_, LinearPMap.mem_domain_of_mem_graph hu⟩
    rw [(roughLaplacian cov).mem_graph_snd_inj (LinearPMap.mem_graph _ _) hu rfl,
      LpSection.inner_complexToReal, LpSection.inner_complexToReal] at hs
    exact hs.symm
  refine Complex.ext (hre u) ?_
  have hI := hre (Complex.I • u)
  simpa only [map_smul, inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, neg_inj] using hI

/-! ### The two realizations of the rough Laplacian -/

include hE hcov in
/-- **The form realization lies in the `H²` realization.** If `(f, g)` lies on the graph of the
form realization of `∇*∇`, then `f` lies in `H²(M; E)` and the `H²` realization of `∇*∇` sends it
to `g`. -/
private theorem mem_graph_sectionChartSobolevRealization_of_mem_graph_roughLaplacian
    {f g : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (h : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      haveI := hE
      haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
      (LpSection.complexToReal f, LpSection.complexToReal g) ∈ (roughLaplacian cov).graph) :
    (f, g) ∈ (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ
      b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).graph := by
  have hL := cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  -- `f` is a weak solution of `∇*∇ f = g`.
  have hweak := inner_toLp_complexSmoothRoughLaplacian_eq_of_mem_graph hJ hE hcov h
  -- By elliptic regularity, `f` lies in `H²(M; E)`.
  obtain ⟨x, hx⟩ := (cov.isSectionClassicalElliptic_complexSmoothRoughLaplacian _
    hJ).exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq
      hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ zero_le_two hE hL
      (cov.integral_inner_complexSmoothRoughLaplacian_left_eq_right hJ hE hcov) hweak
  have hdom := (mem_domain_sectionChartSobolevRealization_iff
    hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
    zero_le_two).2 ⟨x, hx⟩
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hdom⟩, rfl, ext_inner_right ℂ fun w ↦ ?_⟩
  -- Both sides have the same inner products with the classes of smooth sections, which are dense.
  refine (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2
    (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) ENNReal.ofNat_ne_top).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  have hsymm := cov.isFormalAdjoint_sectionChartSobolevRealization_complexSmoothRoughLaplacian hJ
    hE hcov he ψ t ρ hρ b hψ hρψ ⟨_, hdom⟩
    ⟨_, toLp_mem_domain_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      _ _ u⟩
  rw [sectionChartSobolevRealization_toLp _ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ _ hL u]
    at hsymm
  exact hsymm.trans (hweak u)

include hE hcov in
/-- **The form realization of `∇*∇` is its `H²` realization.** On a closed manifold modelled on
`ℝⁿ` with a smooth Riemannian metric, let `∇` be a complex-linear connection on a Hermitian bundle
`E`, metric for the real part of the Hermitian metric. A pair `(f, g)` of `L²` sections lies on the
graph of the operator of the energy form `∫ ⟪∇σ, ∇τ⟫ dV` of `∇`, on the real space `L²(E)` with the
real parts of the Hermitian inner products, exactly when it lies on the graph of the realization of
the complex-linear operator `∇*∇` with domain the Sobolev space `H²(M; E)` of chart and frame
data. -/
theorem mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization
    {f g : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    (LpSection.complexToReal f, LpSection.complexToReal g) ∈ (roughLaplacian cov).graph ↔
      (f, g) ∈ (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
        hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
        zero_le_two).graph := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  set A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
    hψ hρψ he ψ t ρ hρ b hψ hρψ
    (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
    zero_le_two
  refine ⟨mem_graph_sectionChartSobolevRealization_of_mem_graph_roughLaplacian hJ hE hcov he ψ t ρ
    hρ b hψ hρψ, fun h ↦ isSelfAdjoint_roughLaplacian.mem_graph_iff_forall_inner_eq.2 fun z ↦ ?_⟩
  -- Read `z` and its image as complex `L²` sections; they lie on the graph of `A`, which is
  -- symmetric, and the real parts of the complex inner products are the real inner products.
  have hz := mem_graph_sectionChartSobolevRealization_of_mem_graph_roughLaplacian hJ hE hcov he ψ t
    ρ hρ b hψ hρψ (f := LpSection.complexToReal.symm z)
    (g := LpSection.complexToReal.symm (roughLaplacian cov z)) (by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using (roughLaplacian cov).mem_graph z)
  obtain ⟨⟨_, hzA⟩, rfl, hAz⟩ := (LinearPMap.mem_graph_iff _).1 hz
  obtain ⟨⟨f, hfA⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  have hsymm := cov.isFormalAdjoint_sectionChartSobolevRealization_complexSmoothRoughLaplacian hJ
    hE hcov he ψ t ρ hρ b hψ hρψ ⟨f, hfA⟩ ⟨_, hzA⟩
  have h₁ := LpSection.inner_complexToReal (A ⟨f, hfA⟩) (LpSection.complexToReal.symm z)
  have h₂ := LpSection.inner_complexToReal f
    (LpSection.complexToReal.symm (roughLaplacian cov z))
  rw [LinearIsometryEquiv.apply_symm_apply] at h₁ h₂
  rw [h₁, h₂, hsymm, hAz]

include hJ hE hcov in
/-- **The domain of the form realization of `∇*∇` is `H²`.** On a closed manifold modelled on `ℝⁿ`
with a smooth Riemannian metric, for a complex-linear connection `∇` on a Hermitian bundle `E`,
metric for the real part of the Hermitian metric, an `L²` section lies in the domain of the
operator of the energy form `∫ ⟪∇σ, ∇τ⟫ dV` exactly when it lies in the Sobolev space `H²(M; E)` of
chart and frame data. -/
theorem mem_domain_roughLaplacian_iff_exists_sectionChartSobolevToLpSection_eq
    {f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    LpSection.complexToReal f ∈ (roughLaplacian cov).domain ↔
      ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b 2,
        sectionChartSobolevToLpSection (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b
          hasSmoothPositiveDensity_riemannianVolume hψ hρψ zero_le_two x = f := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  set A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
    hψ hρψ he ψ t ρ hρ b hψ hρψ
    (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
    zero_le_two
  rw [← mem_domain_sectionChartSobolevRealization_iff hasSmoothPositiveDensity_riemannianVolume he
    ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
    zero_le_two]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h := (roughLaplacian cov).mem_graph ⟨_, hf⟩
    rw [← LinearIsometryEquiv.apply_symm_apply LpSection.complexToReal
      (roughLaplacian cov ⟨_, hf⟩)] at h
    exact LinearPMap.mem_domain_of_mem_graph
      ((mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization hJ hE hcov he ψ t ρ
        hρ b hψ hρψ).1 h)
  · exact LinearPMap.mem_domain_of_mem_graph
      ((mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization hJ hE hcov he ψ t ρ
        hρ b hψ hρψ).2 (A.mem_graph ⟨f, hf⟩))

include hE hcov in
/-- **The form realization of `∇*∇` on its domain is the `H²` realization.** For `f` in the domain
`H²(M; E)` of the realization of the complex-linear operator `∇*∇`, the operator of the energy form
`∫ ⟪∇σ, ∇τ⟫ dV` takes at `f` the value of that realization. -/
theorem roughLaplacian_complexToReal
    (f : (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ
      hρψ he ψ t ρ hρ b hψ hρψ
      (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).domain)
    (hf : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      haveI := hE
      haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
      LpSection.complexToReal (f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) ∈
        (roughLaplacian cov).domain) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    roughLaplacian cov ⟨_, hf⟩ =
      LpSection.complexToReal (sectionChartSobolevRealization
        hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
        zero_le_two f) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  exact (roughLaplacian cov).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    ((mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization hJ hE hcov he ψ t ρ hρ
      b hψ hρψ).2 (LinearPMap.mem_graph _ f)) rfl

end CovariantDerivative.SobolevH1
