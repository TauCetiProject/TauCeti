/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Density
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.DifferentialOperator
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MetricFamily
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Powers of the connection Laplacian for a smooth family of Riemannian metrics

Let `M` be a closed manifold modelled on `ℝⁿ`, `E` a Hermitian bundle over `M` and `∇` a
complex-linear metric connection on `E`. A Riemannian metric `g` on `M` determines the rough
Laplacian `∇*∇_g` on the smooth sections of `E`, formed with the Levi-Civita connection of `g`, and
the Riemannian volume `dV_g`. The realization `A_g` of the positive connection Laplacian
`1 + ∇*∇_g` in `L²(E, dV_g)`, with domain `H²(M; E)`, is a strictly positive self-adjoint operator
with compact resolvent, so it has spectral powers. This file shows that the powers depend
continuously on `g`.

Let `g_p` be a family of metrics, indexed by a real normed space, whose inner products are jointly
smooth in the parameter `p` and the point. Read the Sobolev spaces `H^r(M; E)` through fixed chart
and frame data whose chart cutoffs add up to `1`.

* The extensions `H^r(M; E) → H^{r - 2}(M; E)` of `1 + ∇*∇_{g_p}` depend continuously on `p` in the
  operator norm, also when `∇` varies in a smooth family
  (`continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian` in the namespace
  `TauCeti.Manifold.IsSmoothConnectionFamily`).
* For all real `s ≥ 0` and `r`, the isomorphisms `H^r(M; E) ≃ H^{r + 2 s}(M; E)` extending the
  spectral powers `A_{g_p}^{-s}` from smooth sections, and their inverses, which extend `A_{g_p}^s`,
  depend continuously on `p` in the operator norm
  (`CovariantDerivative.exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian`).

In particular, on a compact set of parameters these operators are bounded uniformly in `p`. The case
in which the connection and the Hermitian metric vary as well is
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.MetricFamily`.

## The argument

The operators `1 + ∇*∇_{g_p}` are differential operators of order at most `2`, and they are jointly
smooth in `p` and the point on every smooth section
(`contMDiff_roughLaplacian_leviCivitaConnection` in the namespace
`TauCeti.Manifold.IsSmoothConnectionFamily`), so they are continuous in `p` on the Sobolev scale.

The Hilbert space `L²(E, dV_{g_p})` in which the powers are defined varies with `p`. The volumes are
`dV_{g_p} = J_p dV_{g_0}`, where the relative volume density
`J_p = √(det g_p / det g_0)` (`Bundle.ContMDiffRiemannianMetric.relativeVolumeDensity`) is positive
and jointly smooth in `p` and the point, and the powers of a family of operators for such a family
of densities are continuous
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_eq_withDensity`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* P. B. Gilkey, *Invariance Theory, the Heat Equation, and the Atiyah–Singer Index Theorem*, 2nd
  ed., CRC Press, 1995, §1.2 (operators of Laplace type).
-/

public section

open Bundle CovariantDerivative MeasureTheory TauCeti TauCeti.Manifold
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

include hs hg hψ hρψ in
/-- **Connection Laplacians of smooth families are continuous on the Sobolev scale.** Let `g_p` be
Riemannian metrics on `M`, indexed by a real normed space, whose inner products are jointly smooth
in `p` and the point, and `∇ᵖ` a smooth family of complex-linear connections on `E`. For every real
`r`, the extension `H^r(M; E) → H^{r - 2}(M; E)` of `1 + ∇ᵖ*∇ᵖ`, formed with the metric `g_p` and
its Levi-Civita connection, depends continuously on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian (r : ℝ) :
    Continuous fun p ↦
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
        ⟨(g p).toRiemannianMetric⟩
      letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
          (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (LinearMap.id +
        (cov p).complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M)
          (hJ p)) r (r - 2) := by
  refine continuous_sectionChartSobolevExtension_of_mem_differentialOperators (m := 2)
    (fun p ↦ ?_) (fun u ↦ ?_) hψ hρψ (by norm_num)
  · let : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      ⟨(g p).toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact add_mem (differentialOperators_mono (Nat.zero_le 2)
        (mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl))
      ((cov p).complexSmoothRoughLaplacian_mem_differentialOperators_two _ (hJ p))
  · refine (ContMDiff.add_sectionAlong (u.contMDiff.comp contMDiff_snd)
      (hs.contMDiff_roughLaplacian_leviCivitaConnection hg (σ := fun _ ↦ u)
        (u.contMDiff.comp contMDiff_snd))).congr fun q ↦ ?_
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      ⟨(g q.1).toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    refine congrArg (TotalSpace.mk' V q.2) ?_
    rw [(g q.1).leviCivitaConnection_def]
    exact congrArg (u q.2 + ·) ((cov q.1).complexSmoothRoughLaplacian_apply _ (hJ q.1) u q.2)

end TauCeti.Manifold.IsSmoothConnectionFamily

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {g : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}

section Powers

variable [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E]
  [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E)
  [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hg : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod
      𝓘(ℝ, CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)) ∞
    (fun q : Q × M ↦ TotalSpace.mk' (CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
        TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2)))

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E]
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)

include hE hcov in
/-- For one Riemannian metric, `P = 1 + ∇*∇` is an elliptic classical operator of order `2`, and its
realization in `L²(E, dV)` is a strictly positive self-adjoint operator with compact resolvent. -/
theorem id_add_complexSmoothRoughLaplacian_isElliptic_and_isStrictlyPositive
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)]
    [IsContinuousRiemannianBundle (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)] :
    let P := LinearMap.id +
      cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
    let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ P zero_le_two
    (P ∈ sectionClassicalPseudodifferentialOperators 2 ∧ IsSectionClassicalElliptic 2 P) ∧
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧
      (∀ f : A.domain, 0 ≤ RCLike.re
        ⟪A f, (f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))⟫_ℂ) ∧
      A.ker = ⊥ :=
  ⟨⟨cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ,
      cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ⟩,
    cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE hcov
      he ψ t ρ hρ b hψ hρψ,
    cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
      hcov he ψ t ρ hρ b hψ hρψ,
    fun f ↦ (sq_nonneg _).trans
      (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
        hE hcov he ψ t ρ hρ b hψ hρψ f),
    cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hcov he
      ψ t ρ hρ b hψ hρψ⟩

include hg hE hcov in
/-- **The powers of the connection Laplacian depend continuously on the Riemannian metric.** On a
compact manifold `M`, let `g_p` be a family of Riemannian metrics, indexed by a real normed space,
whose inner products are jointly smooth in `p` and the point, and let `∇` be a complex-linear
connection on a Hermitian bundle `E`, metric for the real part of the Hermitian metric. Let `A` be
the realization of `1 + ∇*∇`, formed with `g_p` and its Levi-Civita connection, in `L²(E, dV)` for
the Riemannian volume of `g_p`, with domain `H²(M; E)`; it is self-adjoint with compact resolvent.
For all real `s ≥ 0` and `r` there are isomorphisms `L p : H^r(M; E) ≃ H^{r + 2 s}(M; E)` that
extend the spectral powers `A^{-s}` from smooth sections and whose inverses extend `A^s`, the domain
of which contains the smooth sections, and both `L p` and `(L p)⁻¹` depend continuously on `p` in
the operator norm. -/
theorem exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian (s : ℝ≥0) (r : ℝ) :
    ∃ L : Q → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2),
      (∀ p,
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          ⟨(g p).toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          instIsContinuousRiemannianBundle (g p).toContinuousRiemannianMetric
        letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
          hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
            cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
          zero_le_two
        let μ := riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
        ∃ (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent),
          (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            ContMDiffSection.toLp 2 μ v = A.negPow hA h s (ContMDiffSection.toLp 2 μ u) →
              L p (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
                toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) v) ∧
          ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            ∃ hu : ContMDiffSection.toLp 2 μ u ∈ (A.posPow hA h s).domain,
            ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
              A.posPow hA h s ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ v →
              (L p).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) u) =
                toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun p ↦ (L p : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2))) ∧
      Continuous fun p ↦ ((L p).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  -- The volumes `dV_p`, operators `1 + ∇*∇` and realizations of the metrics `g p`.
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
  have R₂ (p : Q) : letI := R p
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    letI := R p; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let ν (p : Q) : Measure M :=
    letI := R p; letI := R₀ p; riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
  have (p : Q) : IsFiniteMeasure (ν p) := by
    let := R p; let := R₀ p; exact inferInstanceAs (IsFiniteMeasure (riemannianVolume _ M))
  have hν (p : Q) : HasSmoothPositiveDensity (CoordinateSpace n) (ν p) := by
    let := R p; let := R₀ p; let := R₁ p; exact hasSmoothPositiveDensity_riemannianVolume
  let P (p : Q) : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    letI := R p; letI := R₁ p; letI := R₂ p
    LinearMap.id + cov.complexSmoothRoughLaplacian
      (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  let A (p : Q) := sectionChartSobolevRealization (hν p) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (P p) zero_le_two
  have H (p : Q) : (P p ∈ sectionClassicalPseudodifferentialOperators 2 ∧
      IsSectionClassicalElliptic 2 (P p)) ∧ IsSelfAdjoint (A p) ∧ (A p).HasCompactResolvent ∧
      (∀ f : (A p).domain, 0 ≤ RCLike.re ⟪A p f, (f : LpSection ℂ V E 2 (ν p))⟫_ℂ) ∧
      (A p).ker = ⊥ := by
    let := R p; let := R₀ p; let := R₁ p; let := R₂ p
    exact cov.id_add_complexSmoothRoughLaplacian_isElliptic_and_isStrictlyPositive hJ he ψ t ρ hρ b
      hψ hρψ hE hcov
  -- `dV_p = J_p dV_0` for the relative volume density `J_p` of `g p` with respect to `g 0`.
  obtain ⟨L, hL, hL', hLc, hLc'⟩ :=
    IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_eq_withDensity (hν 0) two_pos
      (fun p ↦ (H p).2.1) (fun p ↦ (H p).2.2.1) (fun p ↦ (H p).2.2.2.1) (fun p ↦ (H p).2.2.2.2)
      (fun p ↦ (H p).1.1) (fun p ↦ (H p).1.2)
      (w := fun p ↦ (g 0).relativeVolumeDensity (g p))
      (fun q ↦ ContMDiffRiemannianMetric.contMDiffAt_uncurry_relativeVolumeDensity
        ((g 0).contMDiff q.2) (hg q))
      (fun p ↦ (g 0).relativeVolumeDensity_pos (g p))
      (fun p ↦ (g 0).riemannianVolume_eq_withDensity_relativeVolumeDensity (g p))
      ((isSmoothConnectionFamily_const cov
        ).continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian (fun _ ↦ hJ) hg
        he ψ t ρ hρ b hψ hρψ) s r
  exact ⟨L, fun p ↦ ⟨(H p).2.1, (H p).2.2.1, hL p, fun u ↦ ⟨_, hL' p u⟩⟩, hLc, hLc'⟩

end Powers

end CovariantDerivative
