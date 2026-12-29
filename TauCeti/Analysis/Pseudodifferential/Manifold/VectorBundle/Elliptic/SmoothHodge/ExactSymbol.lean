/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

/-!
# Elliptic complexes have finite-dimensional cohomology

Let `Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical pseudodifferential operators of the same order
`m > 0` between smooth complex vector bundles over a compact manifold, with `Q ∘ P = 0`. If the
principal symbols `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` form an exact sequence at every nonzero covector,
then the cohomology `ker Q / range P` is finite dimensional
(`TauCeti.finiteDimensional_ker_quotient_range_of_exact`).

No metric or measure occurs in this statement. The Hodge theory of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic` proves
finiteness from chosen Hermitian metrics, a smooth positive density and formal adjoints with an
elliptic Laplacian. Here these are supplied: smooth Hermitian metrics on the three bundles, the
Riemannian volume of a smooth metric on the manifold and classical formal adjoints all exist, and
the Laplacian is elliptic because the symbol sequence is exact
(`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`).

In particular an operator with injective principal symbol has finite-dimensional kernel
(`TauCeti.finiteDimensional_ker_of_injective_sectionClassicalPrincipalSymbol`): this is the case
`P = 0`, and covers the first term of an elliptic complex.

When Hermitian metrics, a smooth positive density `μ` and a formal adjoint `P'` of `P` are given,
the same argument describes the cohomology by harmonic sections: `ker Q = range P + ker P' ∩ ker Q`
(`TauCeti.ker_eq_range_sup_ker_inf_ker_of_exact`). Without `Q ∘ P = 0`, the harmonic sections
`ker P' ∩ ker Q` still form a finite-dimensional space
(`TauCeti.finiteDimensional_ker_inf_ker_of_exact_of_forall_integral_inner_eq`). The formal adjoint
of `Q`, which enters the Laplacian
(`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact_of_forall_integral_inner_eq`) but not
the harmonic sections, is again supplied by the calculus.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and their finite-dimensional cohomology).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] {m : ℝ}

section Hermitian

variable
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]

/-- **Exact symbol sequences have elliptic Laplacians, for Hermitian metrics.** This is
`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact` on a compact manifold, with the formal
adjoints taken for smooth Hermitian metrics on the bundles: if
`Γ(E) --P--> Γ(F) --Q--> Γ(G)` are classical pseudodifferential operators of order `m` whose
principal symbols form an exact sequence at every nonzero covector, and `P'` and `Q'` are formal
adjoints of `P` and `Q`, then `P P' + Q' Q` is elliptic of order `2m`. -/
theorem isSectionClassicalElliptic_comp_add_comp_of_exact_of_forall_integral_inner_eq
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  have := hE
  have := hF
  have := hG
  exact isSectionClassicalElliptic_comp_add_comp_of_exact hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hP hQ
    (.of_compactSpace P') (.of_compactSpace Q')
    ((LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hE hF).2 hPP')
    ((LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hF hG).2 hQQ') hexact

/-- The set-up of the Hodge theory of an exact symbol sequence, for Hermitian metrics: a formal
adjoint `P'` of `P` is classical, and the calculus supplies a classical formal adjoint `Q'` of `Q`
for which the Laplacian `P P' + Q' Q` is elliptic. -/
private theorem mem_and_exists_isSectionClassicalElliptic_of_exact
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    P' ∈ sectionClassicalPseudodifferentialOperators m ∧
      ∃ Q' ∈ sectionClassicalPseudodifferentialOperators m,
        (∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) ∧
          IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨Q', hQ', hQQ'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hF hG hQ
  exact ⟨mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF hP
    hPP', Q', hQ', hQQ',
    isSectionClassicalElliptic_comp_add_comp_of_exact_of_forall_integral_inner_eq hμ hE hF hG hP hQ
      hPP' hQQ' hexact⟩

/-- **Closed smooth sections of an elliptic complex are exact up to harmonic ones.** On a compact
manifold let `Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical pseudodifferential operators of order
`m > 0` between bundles with smooth Hermitian metrics, with `Q ∘ P = 0`, whose principal symbols
form an exact sequence at every nonzero covector, and let `P'` be a formal adjoint of `P`. Then
every smooth section `f` of `F` with `Q f = 0` is the sum of an element of the range of `P` and a
harmonic section, killed by `P'` and `Q`. Compared with
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, no formal adjoint of `Q` is
needed, as the harmonic sections do not involve it, and `P'` need not be known to be classical. -/
theorem ker_eq_range_sup_ker_inf_ker_of_exact
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨hP', Q', hQ', hQQ', hΔ⟩ :=
    mem_and_exists_isSectionClassicalElliptic_of_exact hμ hE hF hG hP hQ hPP' hexact
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hF
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hG
  exact hΔ.ker_eq_range_sup_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm

/-- **The harmonic sections of an elliptic complex are finite-dimensional, for Hermitian
metrics.** On a compact manifold let `Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical pseudodifferential
operators of order `m > 0` between bundles with smooth Hermitian metrics, whose principal symbols
form an exact sequence at every nonzero covector, and let `P'` be a formal adjoint of `P`. Then the
smooth sections of `F` killed by `P'` and `Q` form a finite-dimensional space. Compared with
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker`, no formal adjoint of `Q` is
needed, and no `Q ∘ P = 0`. -/
theorem finiteDimensional_ker_inf_ker_of_exact_of_forall_integral_inner_eq
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 < m)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨hP', Q', hQ', hQQ', hΔ⟩ :=
    mem_and_exists_isSectionClassicalElliptic_of_exact hμ hE hF hG hP hQ hPP' hexact
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hF
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hG
  exact hΔ.finiteDimensional_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm

/-- `TauCeti.finiteDimensional_ker_quotient_range_of_exact` for bundles with given smooth Hermitian
metrics. -/
private theorem finiteDimensional_ker_quotient_range_of_hermitian
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQP : Q ∘ₗ P = 0) (hm : 0 < m)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ
      (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) := by
  borelize M
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  -- The Riemannian volume of a smooth metric on `M` is a smooth positive density.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤)
    (F := CoordinateSpace n) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
  let : RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x :=
    ⟨g.toRiemannianMetric⟩
  have := Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have hμ := hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace n) (M := M)
  obtain ⟨P', -, hPP'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hE hF hP
  -- The Laplacian is elliptic, since the symbol sequence is exact.
  obtain ⟨hP', Q', hQ', hQQ', hΔ⟩ :=
    mem_and_exists_isSectionClassicalElliptic_of_exact hμ hE hF hG hP hQ hPP' hexact
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hF
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hG
  exact hΔ.finiteDimensional_ker_quotient_range hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm

end Hermitian

variable
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [mE : ∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [mF : ∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, AddCommGroup (G x)]
  [mG : ∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [∀ x, TopologicalSpace (G x)] [∀ x, IsTopologicalAddGroup (G x)]
  [∀ x, ContinuousSMul ℝ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}

/-- **Elliptic complexes have finite-dimensional cohomology.** On a compact manifold let
`Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical pseudodifferential operators of order `m > 0` between
smooth complex vector bundles, with `Q ∘ P = 0`. If the principal symbols
`σ_m(P)(x, ξ) : E_x → F_x` and `σ_m(Q)(x, ξ) : F_x → G_x` form an exact sequence at every nonzero
covector `ξ ∈ T*ₓM` of every point `x`, then the cohomology `ker Q ⧸ range P` is finite
dimensional. No metric on the bundles or measure on `M` is needed. -/
theorem finiteDimensional_ker_quotient_range_of_exact
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQP : Q ∘ₗ P = 0) (hm : 0 < m)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ
      (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) := by
  -- The real scalar multiplication of the fibres is the restriction of the complex one.
  obtain rfl : mE = fun x ↦ Module.complexToReal (E x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  obtain rfl : mF = fun x ↦ Module.complexToReal (F x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  obtain rfl : mG = fun x ↦ Module.complexToReal (G x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : ∀ x, ContinuousConstSMul ℂ (F x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ W F x
    inferInstance
  have : ∀ x, ContinuousConstSMul ℂ (G x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ X G x
    inferInstance
  -- Choose smooth fibre metrics invariant under `i`.
  obtain ⟨gE, hgE⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  obtain ⟨gF, hgF⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := W) (V := F)
  obtain ⟨gG, hgG⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := X) (V := G)
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let := gE.complexInnerProductSpace hgE
  let : RiemannianBundle F := ⟨gF.toRiemannianMetric⟩
  let := gF.complexInnerProductSpace hgF
  let : RiemannianBundle G := ⟨gG.toRiemannianMetric⟩
  let := gG.complexInnerProductSpace hgG
  exact finiteDimensional_ker_quotient_range_of_hermitian
    (gE.isContMDiffRiemannianBundle_complexInnerProductSpace hgE)
    (gF.isContMDiffRiemannianBundle_complexInnerProductSpace hgF)
    (gG.isContMDiffRiemannianBundle_complexInnerProductSpace hgG) hP hQ hQP hm hexact

/-- **Operators with injective principal symbol have finite-dimensional kernel.** On a compact
manifold let `Q : Γ(F) → Γ(G)` be a classical pseudodifferential operator of order `m > 0` between
smooth complex vector bundles. If `σ_m(Q)(x, ξ) : F_x → G_x` is injective at every nonzero covector
`ξ ∈ T*ₓM` of every point `x`, then the smooth solutions of `Q u = 0` form a finite-dimensional
space. This is the first term of an elliptic complex. -/
theorem finiteDimensional_ker_of_injective_sectionClassicalPrincipalSymbol
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hm : 0 < m)
    (hinj : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Injective (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ (LinearMap.ker Q) := by
  -- This is the cohomology of `Γ(F) --0--> Γ(F) --Q--> Γ(G)`.
  have h := finiteDimensional_ker_quotient_range_of_exact (P := (0 :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯))
    (zero_mem _) hQ (LinearMap.comp_zero Q) hm fun x ξ hξ ↦ by
      rw [sectionClassicalPrincipalSymbol_zero]
      exact (LinearMap.exact_zero_iff_injective _ _).2 (hinj x ξ hξ)
  have hbot : (LinearMap.range (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)).comap (LinearMap.ker Q).subtype = ⊥ := by
    rw [LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  rw [hbot] at h
  exact (Submodule.quotEquivOfEqBot _ rfl).finiteDimensional

end TauCeti
