/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.RiemannianMetric
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.HermitianMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.ComplexInnerProductSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily.SpecialCurve

/-!
# Powers of connection Laplacians when the metrics and the connection vary

Let `M` be a closed manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M`. A
Riemannian metric `g` on `M`, a Hermitian metric `h` on `E` and a complex-linear connection `∇` on
`E` that is metric for `h` determine the positive connection Laplacian `1 + ∇*∇`, formed with the
Levi-Civita connection of `g`, and its realization `A` in `L²(E, h, dV_g)` with domain `H²(M; E)`.
It is a strictly positive self-adjoint operator with compact resolvent, so it has spectral powers.
This file shows that they depend continuously on the triple `(g, h, ∇)`.

Let `g_y`, `h_y` and `∇^y` be indexed by the points `y` of a topological space `Y`, for instance a
compact set of parameters. The metrics are continuous in `y` for the `C^∞` topology
(`Bundle.ContMDiffRiemannianMetric.frameTopology`), and so are the sections `∇^y_X σ` for every
smooth vector field `X` and smooth section `σ`. No smoothness in the parameter is assumed. For all
real `s ≥ 0` and `r`, the isomorphisms `H^r(M; E) ≃ H^{r + 2 s}(M; E)` that extend the powers
`A_y^{-s}` from smooth sections, and their inverses, which extend `A_y^s`, depend continuously on
`y` in the operator norm
(`exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian_of_continuous_metric` in the
namespace `TauCeti.Manifold`).
In particular, on a compact set of parameters these operators are bounded uniformly.

If the data depend jointly smoothly on a parameter in a manifold and on the point of `M`, they are
continuous in this sense, by
`Bundle.ContMDiffRiemannianMetric.continuous_frameTopology_of_contMDiff` and
`TauCeti.Manifold.IsSmoothConnectionFamily.continuous_alongVectorField_apply`.

## The argument

The Sobolev spaces `H^r(M; E)` depend on none of the data. The Hilbert spaces `L²(E, h_y, dV_{g_y})`
in which the powers are defined do vary, but they are those of the theorem on powers of elliptic
operators for continuous families of metrics
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_continuous_metric`). It
remains to show that `1 + ∇^y*∇^y` is continuous in `y` on the Sobolev scale.

For data that are jointly smooth in the point of `M` and a parameter `p` in a normed space this
holds because the sections `∇ᵖ*∇ᵖ u` are jointly smooth
(`continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian` in the namespace
`TauCeti.Manifold.IsSmoothConnectionFamily`). For data that are only continuous, continuity at a
point `y₀` is tested on smooth families indexed by the real line
(`TauCeti.Manifold.continuousAt_of_forall_smoothFamily`), by the special curve lemma. The members of
these families are convex combinations of the data at `y₀` and at another point, so the connections
stay complex linear. They need not be metric, but the operators are defined without that.

With `h` fixed, families of Riemannian metrics are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.RiemannianMetric` and
families of connections are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.ConnectionLaplacian`;
there `h` is the given inner product of the fibres, whereas here the bundle carries no metric of its
own.

## Main results

* `exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian_of_continuous_metric`, in the
  namespace `TauCeti.Manifold`: the powers of `1 + ∇*∇` depend continuously on the metrics and the
  connection.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, AMS, 1997, §2.8 (the special curve lemma).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions Topology

noncomputable section

namespace TauCeti.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

section OneTriple

/-! ### One metric triple -/

variable {g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}
  {h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
  {cov₀ : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E} [ContMDiffCovariantDerivative cov₀ ∞]

/-- For one Riemannian metric `g₀`, one Hermitian metric and one metric connection, `1 + ∇*∇` is an
elliptic classical operator of order `2`, and its realization is a self-adjoint operator with
compact resolvent, nonnegative and injective. -/
private theorem isSectionClassicalElliptic_and_isSelfAdjoint_of_hermitianMetric
    (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
      cov₀ (Complex.I • ⇑σ) x v = Complex.I • cov₀ σ x v)
    (hI : ∀ x (v v' : E x), h₀.inner x (Complex.I • v) (Complex.I • v') = h₀.inner x v v')
    (hcov : letI : RiemannianBundle E := ⟨h₀.toRiemannianMetric⟩
      IsMetricCompatible (F := V) (V := E) cov₀) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      ⟨g₀.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    letI : RiemannianBundle E := ⟨h₀.toRiemannianMetric⟩
    letI := h₀.complexInnerProductSpace hI
    letI := h₀.continuousFiberNorm_complexInnerProductSpace hI
    let P := LinearMap.id + complexSmoothRoughLaplacian (V := V) (E := E) cov₀
      (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
    let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ P zero_le_two
    (P ∈ sectionClassicalPseudodifferentialOperators 2 ∧ IsSectionClassicalElliptic 2 P) ∧
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧
      (∀ f : A.domain, 0 ≤ RCLike.re
        ⟪A f, (f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))⟫_ℂ) ∧
      A.ker = ⊥ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    ⟨g₀.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let : RiemannianBundle E := ⟨h₀.toRiemannianMetric⟩
  let := h₀.complexInnerProductSpace hI
  have hE := h₀.isContMDiffRiemannianBundle_complexInnerProductSpace hI
  have := h₀.continuousFiberNorm_complexInnerProductSpace hI
  exact isSectionClassicalElliptic_and_isSelfAdjoint_id_add_complexSmoothRoughLaplacian (V := V)
    (E := E) cov₀ hJ hE (h₀.isMetricCompatible_rclikeToReal (by simp) hI hcov) he ψ t ρ hρ b
    hψ hρψ

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
variable (g₀ cov₀) in
/-- The extension `H^r(M; E) → H^{r - 2}(M; E)` of `1 + ∇*∇`, as a function of the Riemannian metric
and the connection. -/
private abbrev laplacianExtension
    (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
      cov₀ (Complex.I • ⇑σ) x v = Complex.I • cov₀ σ x v) (r : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r - 2) :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    ⟨g₀.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (LinearMap.id +
    cov₀.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ) r (r - 2)

end OneTriple

section ContinuousFamily

/-! ### Continuous families -/

variable {Y : Type*} [TopologicalSpace Y]
  {g : Y → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}
  {h : Y → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
  {cov : Y → CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
  [∀ y, ContMDiffCovariantDerivative (cov y) ∞]
  (hJ : ∀ (y : Y) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    cov y (Complex.I • ⇑σ) x v = Complex.I • cov y σ x v)
  (hI : ∀ y x (v v' : E x), (h y).inner x (Complex.I • v) (Complex.I • v') = (h y).inner x v v')
  (hcov : ∀ y, letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩
    IsMetricCompatible (F := V) (V := E) (cov y))

variable
  {ι₁ : Type*} (e₁ : ι₁ → Trivialization
    (symmetricBilinearMaps ℝ (CoordinateSpace n) ℝ)
    (π (symmetricBilinearMaps ℝ (CoordinateSpace n) ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) ℝ)))
  [∀ i, MemTrivializationAtlas (e₁ i)]
  (U₁ : ι₁ → Opens M) (hU₁ : ∀ i, (U₁ i : Set M) ⊆ (e₁ i).baseSet) (hcover₁ : ∀ x, ∃ i, x ∈ U₁ i)
  (hg : letI := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₁ U₁ hU₁
    Continuous g)
  {ι₂ : Type*} (e₂ : ι₂ → Trivialization (symmetricBilinearMaps ℝ V ℝ)
    (π (symmetricBilinearMaps ℝ V ℝ) (fun x ↦ symmetricBilinearMaps ℝ (E x) ℝ)))
  [∀ i, MemTrivializationAtlas (e₂ i)]
  (U₂ : ι₂ → Opens M) (hU₂ : ∀ i, (U₂ i : Set M) ⊆ (e₂ i).baseSet) (hcover₂ : ∀ x, ∃ i, x ∈ U₂ i)
  (hh : letI := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₂ U₂ hU₂
    Continuous h)
  {ι₃ : Type*} (e₃ : ι₃ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (e₃ i)]
  (U₃ : ι₃ → Opens M) (hU₃ : ∀ i, (U₃ i : Set M) ⊆ (e₃ i).baseSet) (hcover₃ : ∀ x, ∃ i, x ∈ U₃ i)
  (hc : letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e₃ U₃ hU₃
    ∀ (X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n,
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)⟯)
      (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        Continuous fun y ↦ (cov y).alongVectorField X σ)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
include hψ hρψ hcover₁ hg h hU₂ hcover₂ hcover₃ hc in
/-- The extensions of `1 + ∇*∇` to the Sobolev spaces depend continuously on the metric and the
connection, in the `C^∞` topology. By the special curve lemma this follows from the case of jointly
smooth families. The operators involve no metric on `E`, so at `y₀` the lemma is applied with the
constant family of metrics `h y₀` on `E`, and no continuity of `h` is needed. -/
private theorem continuous_laplacianExtension (r : ℝ) :
    Continuous fun y ↦ laplacianExtension he ψ t ρ hρ b (g y) (cov y) (hJ y) r := by
  let := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₁ U₁ hU₁
  let := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₂ U₂ hU₂
  let := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e₃ U₃ hU₃
  refine continuous_iff_continuousAt.2 fun y₀ ↦ continuousAt_of_forall_smoothFamily
    (h := fun _ ↦ h y₀) e₁ U₁ hU₁ hcover₁ e₂ U₂ hU₂ hcover₂ e₃ U₃ hU₃ hcover₃ hg.continuousAt
    continuousAt_const (fun X σ ↦ (hc X σ).continuousAt) fun τ k θ hτ hθ₀ hθ₁ hg' _ hs ↦ ?_
  have (s : ℝ) : ContMDiffCovariantDerivative
      ((cov (k s)).affineCombination (cov y₀) fun _ ↦ (θ s : ℝ)) ∞ :=
    .affineCombination _ _ contMDiff_const inferInstance inferInstance
  have hJ' (s : ℝ) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :
      (cov (k s)).affineCombination (cov y₀) (fun _ ↦ (θ s : ℝ)) (Complex.I • ⇑σ) x v =
        Complex.I • (cov (k s)).affineCombination (cov y₀) (fun _ ↦ (θ s : ℝ)) σ x v := by
    simp [hJ, smul_comm _ Complex.I]
  -- At the times `0` and `τⱼ` the smooth family consists of the given data at `y₀` and `k (τⱼ)`.
  have h₀ (y : Y) : (cov y).affineCombination (cov y₀) (fun _ ↦ ((0 : unitInterval) : ℝ)) =
      cov y₀ := by
    ext σ x v
    simp
  have h₁ (y : Y) : (cov y).affineCombination (cov y₀) (fun _ ↦ ((1 : unitInterval) : ℝ)) =
      cov y := by
    ext σ x v
    simp
  have H : Continuous fun s ↦ laplacianExtension he ψ t ρ hρ b
      ((g y₀).convexCombination (g (k s)) (θ s))
      ((cov (k s)).affineCombination (cov y₀) fun _ ↦ (θ s : ℝ)) (hJ' s) r :=
    hs.continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian hJ' hg' he ψ t ρ
      hρ b hψ hρψ r
  simpa only [Function.comp_def, hθ₀, hθ₁, h₀, h₁, ContMDiffRiemannianMetric.convexCombination_zero,
    ContMDiffRiemannianMetric.convexCombination_one] using (H.tendsto 0).comp hτ

include hcov hcover₁ hg hcover₂ hh hcover₃ hc in
/-- **Powers of connection Laplacians depend continuously on the metrics and the connection.** On a
compact manifold `M`, let `g_y` be Riemannian metrics on `M`, `h_y` Hermitian metrics on a complex
bundle `E`, given by their real parts, and `∇^y` complex-linear connections on `E` that are metric
for `h_y`, indexed by a topological space `Y`. Suppose that `g_y`, `h_y` and, for every smooth
vector field `X` and every smooth section `σ`, the sections `∇^y_X σ` depend continuously on `y` in
the `C^∞` topologies of covering families of smooth frames. Let `A` be the realization of `1 + ∇*∇`,
formed with `∇ = ∇^y`, `g = g_y` and the Levi-Civita connection of `g`, in `L²(E, h_y, dV_g)`, with
domain `H²(M; E)`; it is self-adjoint with compact resolvent. For all real `s ≥ 0` and `r` there are
isomorphisms `L y : H^r(M; E) ≃ H^{r + 2 s}(M; E)` that extend the spectral powers `A^{-s}` from
smooth sections and whose inverses extend `A^s`, the domain of which contains the smooth sections,
and both `L y` and `(L y)⁻¹` depend continuously on `y` in the operator norm. -/
theorem exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian_of_continuous_metric
    (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2),
      (∀ y,
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          ⟨(g y).toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          instIsContinuousRiemannianBundle (g y).toContinuousRiemannianMetric
        letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩
        letI := (h y).complexInnerProductSpace (hI y)
        letI := (h y).continuousFiberNorm_complexInnerProductSpace (hI y)
        let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
          hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
            complexSmoothRoughLaplacian (V := V) (E := E) (cov y)
              (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ y)) zero_le_two
        let μ := riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
        ∃ (hA : IsSelfAdjoint A) (hA' : A.HasCompactResolvent),
          (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            ContMDiffSection.toLp 2 μ v = A.negPow hA hA' s (ContMDiffSection.toLp 2 μ u) →
              L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
                toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) v) ∧
          ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            ∃ hu : ContMDiffSection.toLp 2 μ u ∈ (A.posPow hA hA' s).domain,
            ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
              A.posPow hA hA' s ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ v →
              (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) u) =
                toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  have H (y : Y) := isSectionClassicalElliptic_and_isSelfAdjoint_of_hermitianMetric (g₀ := g y)
    he ψ t ρ hρ b hψ hρψ (hJ y) (hI y) (hcov y)
  obtain ⟨L, hL, hLc⟩ :=
    IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_continuous_metric hI e₁ U₁ hU₁
      hcover₁ hg e₂ U₂ hU₂ hcover₂ hh two_pos (fun y ↦ (H y).1.1) (fun y ↦ (H y).1.2)
      (continuous_laplacianExtension he ψ t ρ hρ b hψ hρψ hJ e₁ U₁ hU₁ hcover₁ hg (h := h) e₂ U₂
        hU₂ hcover₂ e₃ U₃ hU₃ hcover₃ hc) (fun y ↦ (H y).2) s r
  exact ⟨L, fun y ↦ ⟨(H y).2.1, (H y).2.2.1, hL y⟩, hLc⟩

end ContinuousFamily

end TauCeti.Manifold
