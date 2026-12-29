/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.RiemannianMetric
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.HermitianMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Powers of connection Laplacians when the metrics and the connection vary

Let `M` be a closed manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M`. A
Riemannian metric `g` on `M`, a Hermitian metric `h` on `E` and a complex-linear connection `∇` on
`E` that is metric for `h` determine the positive connection Laplacian `1 + ∇*∇`, formed with the
Levi-Civita connection of `g`, and its realization `A` in `L²(E, h, dV_g)` with domain `H²(M; E)`.
It is a strictly positive self-adjoint operator with compact resolvent, so it has spectral powers.
This file shows that they depend continuously on the triple `(g, h, ∇)`.

Let `g_p`, `h_p` and `∇ᵖ` be indexed by the points `p` of a real normed space `Q`. The inner
products of `g_p` and the real parts of `h_p` are jointly smooth in `p` and the point, and `∇ᵖ` is a
smooth family of connections (`TauCeti.Manifold.IsSmoothConnectionFamily`). Let `c : Y → Q` be a
continuous family of parameters, for instance the inclusion of a compact set, such that `∇^{c y}` is
metric for `h_{c y}` for every `y`. For all real `s ≥ 0` and `r`, the isomorphisms
`H^r(M; E) ≃ H^{r + 2 s}(M; E)` that extend the powers `A_y^{-s}` from smooth sections, and their
inverses, which extend `A_y^s`, depend continuously on `y` in the operator norm
(`exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian_of_contMDiff_metric` in the
namespace `TauCeti.Manifold.IsSmoothConnectionFamily`). In particular, on a compact set of
parameters these operators are bounded uniformly.

## The argument

The Sobolev spaces `H^r(M; E)` depend on none of the data, and `1 + ∇ᵖ*∇ᵖ` is continuous in `p` on
the Sobolev scale, as the sections `∇ᵖ*∇ᵖ u` are jointly smooth
(`continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian`, same namespace). The
Hilbert spaces `L²(E, h_p, dV_{g_p})` in which the powers are defined do vary. The volumes are
`dV_{g_p} = J_p dV_{g_0}` for the relative volume densities `J_p`
(`Bundle.ContMDiffRiemannianMetric.relativeVolumeDensity`), which are positive and jointly smooth,
so the result is the theorem on powers of elliptic operators for smooth families of Hermitian
metrics and densities
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_contMDiff_metric`).

With `h` fixed, families of Riemannian metrics are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.RiemannianMetric` and
families of connections are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.ConnectionLaplacian`;
there `h` is the given inner product of the fibres, whereas here the bundle carries no metric of its
own.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
-/

public section

open Bundle CovariantDerivative MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace TauCeti.Manifold.IsSmoothConnectionFamily

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {g : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}
  {cov : Q → CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
  [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
  (hs : IsSmoothConnectionFamily 𝓘(ℝ, Q) cov)
  (hJ : ∀ (p : Q) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    cov p (Complex.I • ⇑σ) x v = Complex.I • cov p σ x v)
  (hg : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod
      𝓘(ℝ, CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)) ∞
    (fun q : Q × M ↦ TotalSpace.mk' (CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
        TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2)))
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {h : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
  (hI : ∀ p x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
  (hh : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
    (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
    (fun q : Q × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
      (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [∀ p, ContMDiffCovariantDerivative (cov p) ∞] in
/-- A connection that is metric for an `i`-invariant real metric is metric for the real part of the
associated Hermitian metric. -/
private theorem isMetricCompatible_rclikeToReal {p : Q}
    (hI : ∀ x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hcov : letI : RiemannianBundle E := ⟨(h p).toRiemannianMetric⟩
      IsMetricCompatible (F := V) (V := E) (cov p)) :
    letI : RiemannianBundle E := ⟨(h p).toRiemannianMetric⟩
    letI := (h p).complexInnerProductSpace hI
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := (h p).isContMDiffRiemannianBundle_complexInnerProductSpace hI
    IsMetricCompatible (F := V) (V := E) (cov p) := by
  let : RiemannianBundle E := ⟨(h p).toRiemannianMetric⟩
  let := (h p).complexInnerProductSpace hI
  have hcov' := ((h p).isMetricCompatible_iff_inner (by simp) (cov p)).1 hcov
  have hin (x : M) (v v' : E x) :
      (InnerProductSpace.rclikeToReal ℂ (E x)).inner v v' = (h p).inner x v v' :=
    congr(($((h p).rclikeToReal_complexInnerProductSpace hI x)).inner v v')
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := (h p).isContMDiffRiemannianBundle_complexInnerProductSpace hI
  refine (isMetricCompatible_iff (V := E) (cov p)).2 fun hX hσ hτ ↦ ?_
  simp only [hin]
  exact hcov' hX hσ hτ

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- For one Riemannian metric `g₀`, one Hermitian metric and one metric connection, `1 + ∇*∇` is an
elliptic classical operator of order `2`, and its realization is a strictly positive self-adjoint
operator with compact resolvent. -/
private theorem isElliptic_and_isStrictlyPositive_of_metric
    (g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)) {p : Q}
    (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
      cov p (Complex.I • ⇑σ) x v = Complex.I • cov p σ x v)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ V)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hI : ∀ x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hcov : letI : RiemannianBundle E := ⟨(h p).toRiemannianMetric⟩
      IsMetricCompatible (F := V) (V := E) (cov p)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      ⟨g₀.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    letI : RiemannianBundle E := ⟨(h p).toRiemannianMetric⟩
    letI := (h p).complexInnerProductSpace hI
    letI : ContinuousFiberNorm V E := .of_isContMDiffRiemannianBundle_rclikeToReal
      ((h p).isContMDiffRiemannianBundle_complexInnerProductSpace hI)
    let P := LinearMap.id + complexSmoothRoughLaplacian (V := V) (E := E) (cov p)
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
  let : RiemannianBundle E := ⟨(h p).toRiemannianMetric⟩
  let := (h p).complexInnerProductSpace hI
  have hE := (h p).isContMDiffRiemannianBundle_complexInnerProductSpace hI
  let : ContinuousFiberNorm V E := .of_isContMDiffRiemannianBundle_rclikeToReal hE
  exact id_add_complexSmoothRoughLaplacian_isElliptic_and_isStrictlyPositive (V := V) (E := E)
    (cov p) hJ he ψ t ρ hρ b hψ hρψ hE (isMetricCompatible_rclikeToReal hI hcov)

include hs hg hh in
/-- **Powers of connection Laplacians depend continuously on the metrics and the connection.** On a
compact manifold `M`, let `g_p` be Riemannian metrics on `M`, `h_p` Hermitian metrics on a complex
bundle `E`, given by their real parts, and `∇ᵖ` complex-linear connections on `E`, indexed by a real
normed space. Suppose that `g_p` and `h_p` are jointly smooth in `p` and the point and `∇ᵖ` is a
smooth family, and let `c` be a continuous map from a topological space `Y` to the parameters such
that `∇^{c y}` is metric for `h_{c y}` for every `y`. Let `A` be the realization of `1 + ∇*∇`,
formed with `∇ = ∇^{c y}`, `g = g_{c y}` and the Levi-Civita connection of `g`, in
`L²(E, h_{c y}, dV_g)`, with domain `H²(M; E)`; it is self-adjoint with compact resolvent. For all
real `s ≥ 0` and `r` there are isomorphisms `L y : H^r(M; E) ≃ H^{r + 2 s}(M; E)` that extend the
spectral powers `A^{-s}` from smooth sections and whose inverses extend `A^s`, the domain of which
contains the smooth sections, and both `L y` and `(L y)⁻¹` depend continuously on `y` in the
operator norm. -/
theorem exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian_of_contMDiff_metric
    {Y : Type*} [TopologicalSpace Y] {c : Y → Q} (hc : Continuous c)
    (hcov : ∀ y, letI : RiemannianBundle E := ⟨(h (c y)).toRiemannianMetric⟩
      IsMetricCompatible (F := V) (V := E) (cov (c y))) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2),
      (∀ y,
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          ⟨(g (c y)).toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          instIsContinuousRiemannianBundle (g (c y)).toContinuousRiemannianMetric
        letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        letI : RiemannianBundle E := ⟨(h (c y)).toRiemannianMetric⟩
        letI := (h (c y)).complexInnerProductSpace (hI (c y))
        letI : ContinuousFiberNorm V E := .of_isContMDiffRiemannianBundle_rclikeToReal
          ((h (c y)).isContMDiffRiemannianBundle_complexInnerProductSpace (hI (c y)))
        let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
          hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
            complexSmoothRoughLaplacian (V := V) (E := E) (cov (c y))
              (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ (c y))) zero_le_two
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
  -- The volumes `dV_p` of the metrics `g p`.
  let R (p : Q) : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    ⟨(g p).toRiemannianMetric⟩
  have R₀ (p : Q) : letI := R p
      IsContinuousRiemannianBundle (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    instIsContinuousRiemannianBundle (g p).toContinuousRiemannianMetric
  have R₁ (p : Q) : letI := R p
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    instIsContMDiffRiemannianBundle (g p)
  let ν (p : Q) : Measure M :=
    letI := R p; letI := R₀ p; riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
  have (p : Q) : IsFiniteMeasure (ν p) := by
    let := R p; let := R₀ p; exact inferInstanceAs (IsFiniteMeasure (riemannianVolume _ M))
  have hν (p : Q) : HasSmoothPositiveDensity (CoordinateSpace n) (ν p) := by
    let := R p; let := R₀ p; let := R₁ p; exact hasSmoothPositiveDensity_riemannianVolume
  have H (y : Y) := isElliptic_and_isStrictlyPositive_of_metric (g (c y)) (hJ (c y)) he ψ t ρ hρ b
    hψ hρψ (hI (c y)) (hcov y)
  -- `dV_p = J_p dV_0` for the relative volume density `J_p` of `g p` with respect to `g 0`.
  obtain ⟨L, hL, hLc, hLc'⟩ :=
    IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_contMDiff_metric hI hh (hν 0)
      (w := fun p ↦ (g 0).relativeVolumeDensity (g p))
      (fun q ↦ ContMDiffRiemannianMetric.contMDiffAt_uncurry_relativeVolumeDensity
        ((g 0).contMDiff q.2) (hg q))
      (fun p ↦ (g 0).relativeVolumeDensity_pos (g p)) hc (hν := fun y ↦ hν (c y))
      (fun y ↦ (g 0).riemannianVolume_eq_withDensity_relativeVolumeDensity (g (c y))) two_pos
      (fun y ↦ (H y).1.1) (fun y ↦ (H y).1.2)
      (fun r ↦ (hs.continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian hJ hg
        he ψ t ρ hρ b hψ hρψ r).comp hc) (fun y ↦ (H y).2) s r
  exact ⟨L, fun y ↦ ⟨(H y).2.1, (H y).2.2.1, hL y⟩, hLc, hLc'⟩

end TauCeti.Manifold.IsSmoothConnectionFamily
