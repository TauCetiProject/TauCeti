/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.RiemannianMetric
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.HermitianMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.ComplexInnerProductSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily.SpecialCurve
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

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

Suppose first that the data `g_p`, `h_p` and `∇ᵖ` are jointly smooth in the point of `M` and a
parameter `p` in a normed space. The Sobolev spaces `H^r(M; E)` depend on none of the data, and
`1 + ∇ᵖ*∇ᵖ` is continuous in `p` on the Sobolev scale, as the sections `∇ᵖ*∇ᵖ u` are jointly smooth.
The Hilbert spaces `L²(E, h_p, dV_{g_p})` in which the powers are defined do vary. The volumes are
`dV_{g_p} = J_p dV_{g_0}` for the relative volume densities `J_p`
(`Bundle.ContMDiffRiemannianMetric.relativeVolumeDensity`), which are positive and jointly smooth,
so this case is the theorem on powers of elliptic operators for smooth families of Hermitian
metrics and densities
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_contMDiff_metric`).

For data that are only continuous, continuity at a point `y₀` is tested on smooth families indexed
by the real line (`TauCeti.Manifold.continuousAt_of_forall_smoothFamily`), by the special curve
lemma. The members of these families are convex combinations of the data at `y₀` and at another
point, so the metrics on `E` stay Hermitian and the connections complex linear. The connections need
not be metric at every time, but they are at the times at which the family takes a value of the
given one, and the smooth case only requires it there. An isomorphism of the Sobolev spaces that
extends `A^{-s}` from smooth sections is unique, so at these times the smooth case speaks about the
given isomorphisms.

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

variable (g₀ h₀ cov₀) in
/-- The isomorphism `L : H^r(M; E) ≃ H^{r + 2 s}(M; E)` extends the power `A^{-s}` of the
realization `A` of `1 + ∇*∇` in `L²(E, h₀, dV_{g₀})` from smooth sections, and its inverse extends
`A^s`. -/
private abbrev ExtendsPowers
    (hJ₀ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
      cov₀ (Complex.I • ⇑σ) x v = Complex.I • cov₀ σ x v)
    (hI₀ : ∀ x (v v' : E x), h₀.inner x (Complex.I • v) (Complex.I • v') = h₀.inner x v v')
    (s : ℝ≥0) (r : ℝ) (L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2)) : Prop :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    ⟨g₀.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  letI : RiemannianBundle E := ⟨h₀.toRiemannianMetric⟩
  letI := h₀.complexInnerProductSpace hI₀
  letI := h₀.continuousFiberNorm_complexInnerProductSpace hI₀
  let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
    hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
      complexSmoothRoughLaplacian (V := V) (E := E) cov₀
        (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ₀) zero_le_two
  let μ := riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
  ∃ (hA : IsSelfAdjoint A) (hA' : A.HasCompactResolvent),
    (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v = A.negPow hA hA' s (ContMDiffSection.toLp 2 μ u) →
        L (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) v) ∧
    ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hu : ContMDiffSection.toLp 2 μ u ∈ (A.posPow hA hA' s).domain,
      ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        A.posPow hA hA' s ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ v →
        L.symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b r v

/-- Equal data have the same extensions. -/
private theorem ExtendsPowers.congr
    {g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}
    {h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
    {cov₁ : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E} [ContMDiffCovariantDerivative cov₁ ∞]
    (hg : g₀ = g₁) (hh : h₀ = h₁) (hcov : cov₀ = cov₁) {hJ₀ hI₀ hJ₁ hI₁} {s : ℝ≥0} {r : ℝ}
    {L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2)}
    (hL : ExtendsPowers he ψ t ρ hρ b hψ hρψ g₀ h₀ cov₀ hJ₀ hI₀ s r L) :
    ExtendsPowers he ψ t ρ hρ b hψ hρψ g₁ h₁ cov₁ hJ₁ hI₁ s r L := by
  subst hg hh hcov
  exact hL

/-- The isomorphism that extends `A^{-s}` from smooth sections is unique. -/
private theorem ExtendsPowers.unique {hJ₀ hI₀}
    (hcov : letI : RiemannianBundle E := ⟨h₀.toRiemannianMetric⟩
      IsMetricCompatible (F := V) (V := E) cov₀) {s : ℝ≥0} {r : ℝ}
    {L L' : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2)}
    (hL : ExtendsPowers he ψ t ρ hρ b hψ hρψ g₀ h₀ cov₀ hJ₀ hI₀ s r L)
    (hL' : ExtendsPowers he ψ t ρ hρ b hψ hρψ g₀ h₀ cov₀ hJ₀ hI₀ s r L') : L = L' := by
  have H := isSectionClassicalElliptic_and_isSelfAdjoint_of_hermitianMetric (g₀ := g₀) he ψ t ρ hρ
    b hψ hρψ hJ₀ hI₀ hcov
  obtain ⟨hA, hA', hL, hLs⟩ := hL
  obtain ⟨_, _, hL', hLs'⟩ := hL'
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    ⟨g₀.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
  have : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) := inferInstance
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let : RiemannianBundle E := ⟨h₀.toRiemannianMetric⟩
  let := h₀.complexInnerProductSpace hI₀
  let := h₀.continuousFiberNorm_complexInnerProductSpace hI₀
  exact (H.1.2.existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    two_pos hA hA' H.2.2.2.1 H.2.2.2.2 H.1.1 s r).unique
      ⟨hL, fun u ↦ (hLs u).2⟩ ⟨hL', fun u ↦ (hLs' u).2⟩

end OneTriple

section SmoothFamily

/-! ### Jointly smooth families -/

/-- **The case of jointly smooth families.** If the metrics `g p`, `h p` and the connections `cov p`
depend jointly smoothly on the point of `M` and a parameter `p` in a normed space, and `∇^{c y}` is
metric for `h_{c y}`, then the extensions of `A_{c y}^{-s}` exist and are continuous in `y`. -/
private theorem exists_continuous_extendsPowers_of_contMDiff
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {g : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}
    {h : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
    {cov : Q → CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
    [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
    (hs : IsSmoothConnectionFamily 𝓘(ℝ, Q) cov)
    (hJ : ∀ (p : Q) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
      cov p (Complex.I • ⇑σ) x v = Complex.I • cov p σ x v)
    (hI : ∀ p x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hg : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod
        𝓘(ℝ, CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
          TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2)))
    (hh : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))
    {Y : Type*} [TopologicalSpace Y] {c : Y → Q} (hc : Continuous c)
    (hcov : ∀ y, letI : RiemannianBundle E := ⟨(h (c y)).toRiemannianMetric⟩
      IsMetricCompatible (F := V) (V := E) (cov (c y))) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2),
      (∀ y, ExtendsPowers he ψ t ρ hρ b hψ hρψ (g (c y)) (h (c y)) (cov (c y)) (hJ (c y))
        (hI (c y)) s r (L y)) ∧
      Continuous fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2)) := by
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
  have H (y : Y) := isSectionClassicalElliptic_and_isSelfAdjoint_of_hermitianMetric (g₀ := g (c y))
    he ψ t ρ hρ b hψ hρψ (hJ (c y)) (hI (c y)) (hcov y)
  -- `dV_p = J_p dV_0` for the relative volume density `J_p` of `g p` with respect to `g 0`.
  obtain ⟨L, hL, hLc, -⟩ :=
    IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_contMDiff_metric hI hh (hν 0)
      (w := fun p ↦ (g 0).relativeVolumeDensity (g p))
      (fun q ↦ ContMDiffRiemannianMetric.contMDiffAt_uncurry_relativeVolumeDensity
        ((g 0).contMDiff q.2) (hg q))
      (fun p ↦ (g 0).relativeVolumeDensity_pos (g p)) hc (hν := fun y ↦ hν (c y))
      (fun y ↦ (g 0).riemannianVolume_eq_withDensity_relativeVolumeDensity (g (c y))) two_pos
      (fun y ↦ (H y).1.1) (fun y ↦ (H y).1.2)
      (fun r ↦ (hs.continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian hJ hg
        he ψ t ρ hρ b hψ hρψ r).comp hc) (fun y ↦ (H y).2) s r
  exact ⟨L, fun y ↦ ⟨(H y).2.1, (H y).2.2.1, hL y⟩, hLc⟩

end SmoothFamily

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

omit [TopologicalSpace Y] in
include hcov in
/-- Along a smooth family of convex combinations of the data at `y₀` and at the points `k s`, which
at the times `τⱼ → 0` is the given data at `k (τⱼ)`, the extensions of the powers converge to those
at `y₀`. -/
private theorem tendsto_of_extendsPowers {s : ℝ≥0} {r : ℝ}
    {L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2)}
    (hL : ∀ y, ExtendsPowers he ψ t ρ hρ b hψ hρψ (g y) (h y) (cov y) (hJ y) (hI y) s r (L y))
    {y₀ : Y} {τ : ℕ → ℝ} {k : ℝ → Y} {θ : ℝ → unitInterval} (hτ : Tendsto τ atTop (𝓝 0))
    (hθ₀ : θ 0 = 0) (hθ₁ : ∀ j, θ (τ j) = 1)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod
        𝓘(ℝ, CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
          TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) q.2
        (((g y₀).convexCombination (g (k q.1)) (θ q.1)).inner q.2)))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2
        (((h y₀).convexCombination (h (k q.1)) (θ q.1)).inner q.2)))
    (hs : IsSmoothConnectionFamily 𝓘(ℝ, ℝ)
      (fun s ↦ (cov (k s)).affineCombination (cov y₀) fun _ ↦ (θ s : ℝ))) :
    Tendsto (fun j ↦ (L (k (τ j)) : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2))) atTop (𝓝 (L y₀)) := by
  set g' := fun s ↦ (g y₀).convexCombination (g (k s)) (θ s)
  set h' := fun s ↦ (h y₀).convexCombination (h (k s)) (θ s)
  set cov' := fun s ↦ (cov (k s)).affineCombination (cov y₀) fun _ ↦ (θ s : ℝ)
  have (s : ℝ) : ContMDiffCovariantDerivative (cov' s) ∞ :=
    .affineCombination _ _ contMDiff_const inferInstance inferInstance
  have hJ' (s : ℝ) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :
      cov' s (Complex.I • ⇑σ) x v = Complex.I • cov' s σ x v := by
    simp [cov', hJ, smul_comm _ Complex.I]
  have hI' (s : ℝ) (x : M) (v v' : E x) :
      (h' s).inner x (Complex.I • v) (Complex.I • v') = (h' s).inner x v v' := by
    simp [h', hI]
  -- At the times `0` and `τⱼ` the family consists of the given data at `y₀` and `k (τⱼ)`.
  let S := {s : ℝ // ∃ y, g' s = g y ∧ h' s = h y ∧ cov' s = cov y}
  have h0 : g' 0 = g y₀ ∧ h' 0 = h y₀ ∧ cov' 0 = cov y₀ := by
    refine ⟨by simp [g', hθ₀], by simp [h', hθ₀], ?_⟩
    ext σ x v
    simp [cov', hθ₀]
  have hτ' (j : ℕ) : g' (τ j) = g (k (τ j)) ∧ h' (τ j) = h (k (τ j)) ∧
      cov' (τ j) = cov (k (τ j)) := by
    refine ⟨by simp [g', hθ₁], by simp [h', hθ₁], ?_⟩
    ext σ x v
    simp [cov', hθ₁]
  have hcov' (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
      (cov₁ : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E) (y : Y) (hh₁ : h₁ = h y)
      (hcov₁ : cov₁ = cov y) : letI : RiemannianBundle E := ⟨h₁.toRiemannianMetric⟩
        IsMetricCompatible (F := V) (V := E) cov₁ := by
    subst hh₁ hcov₁
    exact hcov y
  obtain ⟨L', hL', hLc⟩ := exists_continuous_extendsPowers_of_contMDiff he ψ t ρ hρ b hψ hρψ
    (g := g') (h := h') (cov := cov') hs hJ' hI' hg hh (Y := S) (c := Subtype.val)
    continuous_subtypeVal
    (fun s ↦ hcov' _ _ _ s.property.choose_spec.2.1 s.property.choose_spec.2.2) s r
  -- By uniqueness, the extensions at these times are the given ones.
  have key (s : S) (y : Y) (hy : g' s = g y ∧ h' s = h y ∧ cov' s = cov y) : L' s = L y := by
    refine ExtendsPowers.unique he ψ t ρ hρ b hψ hρψ (hcov y) (.congr he ψ t ρ hρ b hψ hρψ
      hy.1 hy.2.1 hy.2.2 (hL' s)) (hL y)
  have := (hLc.tendsto ⟨0, y₀, h0⟩).comp (f := fun j ↦ ⟨τ j, k (τ j), hτ' j⟩)
    (tendsto_subtype_rng.2 hτ)
  rw [key ⟨0, y₀, h0⟩ y₀ h0] at this
  exact this.congr fun j ↦ by rw [Function.comp_apply, key ⟨τ j, k (τ j), hτ' j⟩ _ (hτ' j)]

include hcov in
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
          Continuous fun y ↦ (cov y).alongVectorField X σ) (s : ℝ≥0) (r : ℝ) :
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
  -- For each `y`, the constant family of the data at `y` is smooth.
  have H (y : Y) : ∃ L, ExtendsPowers he ψ t ρ hρ b hψ hρψ (g y) (h y) (cov y) (hJ y) (hI y) s r
      L := by
    obtain ⟨L, hL, -⟩ := exists_continuous_extendsPowers_of_contMDiff he ψ t ρ hρ b hψ hρψ
      (g := fun _ ↦ g y) (h := fun _ ↦ h y) (cov := fun _ ↦ cov y)
      (isSmoothConnectionFamily_const (P := ℝ) (cov y)) (fun _ ↦ hJ y) (fun _ ↦ hI y)
      ((g y).contMDiff.comp contMDiff_snd) ((h y).contMDiff.comp contMDiff_snd)
      (continuous_const (y := (0 : ℝ)) (X := Unit)) (fun _ ↦ hcov y) s r
    exact ⟨L (), hL ()⟩
  choose L hL using H
  let := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₁ U₁ hU₁
  let := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₂ U₂ hU₂
  let := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e₃ U₃ hU₃
  have hLc : Continuous fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2)) :=
    continuous_iff_continuousAt.2 fun y₀ ↦ continuousAt_of_forall_smoothFamily e₁ U₁ hU₁ hcover₁
      e₂ U₂ hU₂ hcover₂ e₃ U₃ hU₃ hcover₃ hg.continuousAt hh.continuousAt
      (fun X σ ↦ (hc X σ).continuousAt) fun τ k θ hτ hθ₀ hθ₁ hg' hh' hs ↦
        tendsto_of_extendsPowers he ψ t ρ hρ b hψ hρψ hJ hI hcov hL hτ hθ₀ hθ₁ hg' hh' hs
  exact ⟨L, hL, hLc, (hLc.clm_inverse fun y ↦ ContinuousLinearMap.isInvertible_equiv).congr
    fun y ↦ ContinuousLinearMap.inverse_equiv (L y)⟩

end ContinuousFamily

end TauCeti.Manifold
