/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Cohomology
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal

/-!
# The `L²` Hilbert complex and the Hodge theory of an elliptic complex on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F`, `G` smooth complex vector bundles over `M` with Hermitian fibres. Consider
classical pseudodifferential operators of a common order `m > 0`

`Γ(E) --P--> Γ(F) --Q--> Γ(G)`, `Q ∘ P = 0`,

with formal adjoints `P' : Γ(F) → Γ(E)` and `Q' : Γ(G) → Γ(F)` for `μ` and the Hermitian metrics,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P' v⟫ dμ` and `∫ ⟪Q u, v⟫ dμ = ∫ ⟪u, Q' v⟫ dμ`. The piece of complex is
**elliptic** at `F` when its Laplacian `Δ = P P' + Q' Q` is an elliptic operator of order `2m`; by
`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`, this is the exactness of the principal
symbol sequence `E_x → F_x → G_x` at every nonzero covector.

This file realizes such a complex in `L²` as a Hilbert complex, in the sense of Brüning and Lesch,
and applies the abstract Hodge theory of Hilbert complexes
(`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic`) to it. The operators are the
**weak (maximal) realizations**

`d₀ = (P')† : L²(E, μ) → L²(F, μ)`, `d₁ = (Q')† : L²(F, μ) → L²(G, μ)`,

the adjoints of the realizations of the formal adjoints with domains `H^m`
(`TauCeti.sectionChartSobolevRealization`): `u` lies in the domain of `d₀`, with `d₀ u = f`, when
`⟪f, v⟫ = ⟪u, P' v⟫` for every `v ∈ H^m(M; F)`, that is when `P u = f` weakly. They are closed and
densely defined (`TauCeti.dense_adjoint_domain_sectionChartSobolevRealization`), and they form a
complex (`TauCeti.range_adjoint_sectionChartSobolevRealization_le_ker`).

**The domain of the complex is `H^m`.** The analytic input is a Gaffney-type estimate. For
`x ∈ H^m(M; F)`,

`‖x‖_{H^m} ≤ C (‖P' x‖_{H⁰} + ‖Q x‖_{H⁰} + ‖x‖_{H⁰})`

(`IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add_add`),
since `Δ x = P (P' x) + Q' (Q x)` and `Δ` satisfies the elliptic estimate. In the same way,
elliptic regularity for `Δ` shows that a section `u ∈ L²(F, μ)` with `P' u ∈ L²` and `Q u ∈ L²`
weakly lies in `H^m(M; F)`
(`IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_mem_adjoint_domain`):
read in the Sobolev scale, `Δ u = P (P' u) + Q' (Q u)` lies in `H^{-m}(M; F)`. So the domain
`dom d₁ ∩ dom d₀†` of the complex is exactly `H^m(M; F)`
(`TauCeti.IsSectionClassicalElliptic.adjoint_domain_inf_adjoint_adjoint_domain_eq_range`).

**Hodge theory.** By Rellich's theorem the inclusion `H^m(M; F) ⊆ L²(F, μ)` is compact, so the
complex has the compactness property `LinearPMap.CompactProperty`
(`TauCeti.IsSectionClassicalElliptic.compactProperty_adjoint_sectionChartSobolevRealization`).
Consequently:

* the cohomology `ker d₁ ⧸ range d₀` is finite dimensional
  (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_cohomology`),
  and represented by the harmonic sections `ker d₁ ∩ ker d₀†`
  (`LinearPMap.harmonicSpaceEquivCohomology`);
* the ranges of `d₀` and `d₁` are closed (`LinearPMap.CompactProperty.isClosed_range_left` and
  `LinearPMap.CompactProperty.isClosed_range_right` applied to the compactness property), so
  `L²(F, μ)` is the orthogonal sum of the range of `d₀`, the harmonic sections and the range of
  `d₁†`, the **Hodge decomposition**
  (`TauCeti.IsSectionClassicalElliptic.range_sup_harmonicSpace_sup_range_adjoint`);
* the Laplacian `d₀ d₀† + d₁† d₁` of the complex is self-adjoint with compact resolvent
  (`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_hodgeLaplacian`),
  so its Green operator inverts it on the orthogonal complement of the harmonic sections.

**Smooth Hodge theory.** Suppose moreover that the Hermitian metric of `F` is smooth. The class of
every smooth section `v` of `F` lies in the domain of the Laplacian `Δ = d₀ d₀† + d₁† d₁`, with
`Δ v = (P P' + Q' Q) v` (`TauCeti.toLp_mem_domain_hodgeLaplacian`, `TauCeti.hodgeLaplacian_toLp`).
So every `g` in the domain of `Δ` is a weak solution of `(P P' + Q' Q) g = Δ g`, and elliptic
regularity for weak solutions puts it in `H^{2m}(M; F)`: `Δ` lies inside the realization of the
formally self-adjoint elliptic operator `P P' + Q' Q` with domain `H^{2m}(M; F)`. Since `Δ` is
self-adjoint, it has no proper symmetric extension, and the two operators are equal
(`TauCeti.IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization`). Elliptic
regularity for this realization then gives the Hodge theory of the complex of smooth sections:

* the harmonic sections `ker d₁ ∩ ker d₀†` are exactly the classes of the smooth sections `h` of
  `F` with `P' h = 0` and `Q h = 0`
  (`TauCeti.IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp`), which make up the kernel of the
  realization of `P P' + Q' Q`
  (`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp`);
* for `m > 0`, every smooth section `f` of `F` is `(P P' + Q' Q) w + h` for smooth sections `w` and
  `h` with `P' h = 0` and `Q h = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`): `h` is the orthogonal
  projection of `f` onto the harmonic sections, and the solution `w` of `(P P' + Q' Q) w = f - h`
  is smooth by elliptic regularity. This is the **smooth Hodge
  decomposition** `Γ(F) = P Γ(E) + ℋ + Q' Γ(G)`
  (`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`);
* a smooth section `f` with `Q f = 0` is the sum of an element of the range of `P` and a smooth
  harmonic section (`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`), so the
  cohomology `ker Q ⧸ range P` of the complex of smooth sections is isomorphic to the space of
  smooth harmonic sections (`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`), finite
  dimensional
  (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`), of the dimension of
  the space of smooth harmonic sections
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range`).

## Main results

* `IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add_add`: the
  estimate `‖x‖_{H^m} ≤ C (‖P' x‖_{H⁰} + ‖Q x‖_{H⁰} + ‖x‖_{H⁰})`.
* `TauCeti.range_adjoint_sectionChartSobolevRealization_le_ker`: the weak realizations form a
  complex.
* `IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_mem_adjoint_domain`,
  `IsSectionClassicalElliptic.adjoint_domain_inf_adjoint_adjoint_domain_eq_range`: the domain of
  the complex is `H^m(M; F)`.
* `TauCeti.IsSectionClassicalElliptic.compactProperty_adjoint_sectionChartSobolevRealization`: the
  compactness property.
* `TauCeti.IsSectionClassicalElliptic.finiteDimensional_cohomology`,
  `TauCeti.IsSectionClassicalElliptic.range_sup_harmonicSpace_sup_range_adjoint`,
  `TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_hodgeLaplacian`: finite cohomology, the
  Hodge decomposition and the compact resolvent of the Laplacian.
* `TauCeti.toLp_mem_domain_hodgeLaplacian`, `TauCeti.hodgeLaplacian_toLp`: on smooth sections
  the Laplacian of the complex is `P P' + Q' Q`.
* `TauCeti.IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization`: the
  Laplacian of the complex is the realization of `P P' + Q' Q` with domain `H^{2m}(M; F)`.
* `TauCeti.IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp`,
  `TauCeti.IsSectionClassicalElliptic.finrank_harmonicSpace`: the harmonic sections are smooth.
* `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker`: the smooth harmonic sections
  form a finite-dimensional space.
* `TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`,
  `TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`: the smooth Hodge
  decomposition.
* `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`,
  `TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`,
  `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`,
  `TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range`: the smooth cohomology is finite
  dimensional and represented by the smooth harmonic sections.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §§2–3 (Hilbert complexes,
  the compactness property, and elliptic complexes on closed manifolds).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap

namespace TauCeti

/-! ### The estimate on the Sobolev scale -/

section Estimate

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle X G]
  [VectorBundle ℝ X G] [VectorBundle ℂ X G] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}
  {ι'' κ'' : Type*} [Fintype ι''] [Fintype κ'']
  {e'' : ι'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ι'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {σ : ι'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis κ'' ℂ X}

omit [CompactSpace M] in
/-- **The Laplacian splits on the Sobolev scale.** For `s ∈ ℝ`, the extension of
`P P' + Q' Q` to `H^s(M; F) → H^{s - 2m}(M; F)` is the sum of the extensions of `P'` and `Q` to
`H^s → H^{s - m}` followed by those of `P` and `Q'` to `H^{s - m} → H^{s - 2m}`. -/
private theorem sectionChartSobolevExtension_comp_add_comp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
    (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1) (s : ℝ)
    (x : sectionChartSobolevSpace he' φ t' χ hχ b' s) :
    sectionChartSobolevExtension he' φ t' χ hχ b' he' φ t' χ hχ b' (P ∘ₗ P' + Q' ∘ₗ Q) s
        (s - 2 * m) x =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P (s - m) (s - 2 * m)
          (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P' s (s - m) x) +
        sectionChartSobolevExtension he'' ϑ t'' σ hσ b'' he' φ t' χ hχ b' Q' (s - m) (s - 2 * m)
          (sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q s (s - m) x) := by
  rw [sectionChartSobolevExtension_add_of_mem
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hP')
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ' hQ) hφ hχφ (by linarith)
      (by linarith),
    ← sectionChartSobolevExtension_comp_of_mem (t := t') (hρ := hχ) (b := b') (t' := t) (hχ := hρ)
      (b' := b) (t'' := t') (hσ := hχ) (b'' := b') hP' hP hφ hχφ hψ hρψ le_rfl (by linarith),
    ← sectionChartSobolevExtension_comp_of_mem (t := t') (hρ := hχ) (b := b') (t' := t'')
      (hχ := hσ) (b' := b'') (t'' := t') (hσ := hχ) (b'' := b') hQ hQ' hφ hχφ hϑ hσϑ le_rfl
      (by linarith)]
  simp only [add_apply, ContinuousLinearMap.comp_apply]

/-- **The estimate of an elliptic complex.** On a compact manifold, let
`Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical pseudodifferential operators of order `m ≥ 0`, and
`P' : Γ(F) → Γ(E)`, `Q' : Γ(G) → Γ(F)` classical pseudodifferential operators of order `m` such
that the Laplacian `P P' + Q' Q` is elliptic of order `2m`. Then there is `C` with

`‖x‖_{H^m} ≤ C (‖P' x‖_{H⁰} + ‖Q x‖_{H⁰} + ‖x‖_{H⁰})`

for every `x ∈ H^m(M; F)`. Neither `Q ∘ P = 0` nor the formal adjointness of `P'` and `Q'` is
needed. -/
theorem IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add_add
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
    (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1) (hm : 0 ≤ m) :
    ∃ C, ∀ x : sectionChartSobolevSpace he' φ t' χ hχ b' m, ‖x‖ ≤
      C * (‖sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P' m 0 x‖ +
        ‖sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q m 0 x‖ +
        ‖sectionChartSobolevInclusion he' φ t' χ hχ b' hm x‖) := by
  obtain ⟨C, hC⟩ := hΔ.exists_norm_le_mul_norm_sectionChartSobolevExtension_add (t := t')
    (hρ := hχ) (b := b') (t' := t') (hχ := hχ) (b' := b')
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ') hφ hχφ hφ hχφ hm
  set A := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P 0 (m - 2 * m)
  set B := sectionChartSobolevExtension he'' ϑ t'' σ hσ b'' he' φ t' χ hχ b' Q' 0 (m - 2 * m)
  set K := max (max ‖A‖ ‖B‖) 1
  refine ⟨|C| * K, fun x ↦ ?_⟩
  -- `Δ x = P (P' x) + Q' (Q x)`, with `P' x` and `Q x` in `H⁰`.
  have hΔx := sectionChartSobolevExtension_comp_add_comp (t := t) (hρ := hρ) (b := b) (t'' := t'')
    (hσ := hσ) (b'' := b'') hP hP' hQ hQ' hψ hρψ hφ hχφ hϑ hσϑ m x
  have hCx := hC x
  rw [sub_self] at hΔx
  rw [hΔx] at hCx
  refine hCx.trans ?_
  calc C * (‖A (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P' m 0 x) +
          B (sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q m 0 x)‖ +
        ‖sectionChartSobolevInclusion he' φ t' χ hχ b' hm x‖)
      ≤ |C| * (‖A‖ * ‖sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P' m 0 x‖ +
          ‖B‖ * ‖sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q m 0 x‖ +
          ‖sectionChartSobolevInclusion he' φ t' χ hχ b' hm x‖) := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (B.le_opNorm _))
    _ ≤ |C| * (K * ‖sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P' m 0 x‖ +
          K * ‖sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q m 0 x‖ +
          K * ‖sectionChartSobolevInclusion he' φ t' χ hχ b' hm x‖) := by
        gcongr
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
    _ = |C| * K * (‖sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P' m 0 x‖ +
          ‖sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q m 0 x‖ +
          ‖sectionChartSobolevInclusion he' φ t' χ hχ b' hm x‖) := by ring

end Estimate

/-! ### The `L²` Hilbert complex -/

section HilbertComplex

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm X G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {ι'' κ'' : Type*} [Fintype ι''] [Fintype κ'']
  {e'' : ι'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ι'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {σ : ι'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis κ'' ℂ X}
  (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
  (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1)

/-- If `P'` is a formal adjoint of `P`, the realization of `P` with domain `H^m(M; E)` lies in the
adjoint of the realization of `P'`, the weak realization of `P`. -/
private theorem sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm ≤
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)† :=
  sectionChartSobolevRealization_le_adjoint hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ hm hP'
    hP (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP')

/-- **The weak realization is densely defined.** If `P : Γ(E) → Γ(F)` and `P' : Γ(F) → Γ(E)` are
classical pseudodifferential operators of order `m ≥ 0` and `P'` is a formal adjoint of `P`, the
adjoint of the realization of `P'`, the weak realization of `P`, is densely defined: it extends the
realization of `P`, with domain `H^m(M; E)`. -/
theorem dense_adjoint_domain_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    Dense ((sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P'
      hm)†.domain : Set (LpSection ℂ V E 2 μ)) :=
  (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
    hm).mono (sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq hμ hψ hρψ hφ hχφ hP hP'
      hPP' hm).1

/-- If `P'` is a formal adjoint of `P`, the realization of `P'` lies in its double adjoint, the
adjoint of the weak realization of `P`: both it and its adjoint are densely defined. -/
private theorem sectionChartSobolevRealization_le_adjoint_adjoint
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm ≤
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†† :=
  LinearPMap.IsFormalAdjoint.le_adjoint
    (dense_adjoint_domain_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hP hP' hPP' hm)
    (LinearPMap.adjoint_isFormalAdjoint (dense_domain_sectionChartSobolevRealization hμ he' φ t' χ
      hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm))

/-- **The weak realizations form a complex.** Let `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(G)` be
classical pseudodifferential operators of order `m ≥ 0` with `Q ∘ P = 0`, and with formal adjoints
`P'` and `Q'` of order `m`. Then the range of the weak realization `(P')†` of `P` lies in the
kernel of the weak realization `(Q')†` of `Q`: if `P u = f` weakly, then `Q f = 0` weakly. -/
theorem range_adjoint_sectionChartSobolevRealization_le_ker
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    LinearMap.range (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
        P' hm)†.toFun ≤
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†.ker := by
  set A := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm
  set B := sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
    hm
  have hdB := dense_domain_sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ
    hχ b' hφ hχφ Q' hm
  rintro _ ⟨u, rfl⟩
  -- `P' ∘ Q' = 0`, being formally adjoint to `Q ∘ P = 0`.
  have hPQ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯) :
      ContMDiffSection.toLp 2 μ (P' (Q' w)) = 0 := by
    have h0 : Q (P (P' (Q' w))) = 0 := LinearMap.congr_fun hQP _
    rw [← inner_self_eq_zero (𝕜 := ℂ), ContMDiffSection.inner_toLp, ← hPP', ← hQQ', h0]
    simp
  -- `⟪A† u, B z⟫ = 0` for `z` in the domain `H^m(M; G)` of `B`, by density of smooth sections.
  have horth (z : B.domain) : ⟪A†.toFun u, B z⟫_ℂ = 0 := by
    obtain ⟨y, hy⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ
      he' φ t' χ hχ b' hφ hχφ Q' hm).1 z.property
    rw [sectionChartSobolevRealization_apply hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ
      Q' hm hy]
    have hL : innerSL ℂ (A†.toFun u) ∘L
        (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
          sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he'' ϑ t'' σ hσ b'' he' φ t' χ hχ b' Q' m 0 = 0 := by
      refine LinearMap.rangeClosure_ext _ fun w ↦ ?_
      have h := inner_toLp_eq_inner_adjoint_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ
        hχφ he ψ t ρ hρ b hψ hρψ hm hP' u (Q' w)
      rw [hPQ, inner_zero_right] at h
      simp only [ContinuousLinearMap.comp_apply, zero_apply,
        sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ' hϑ hσϑ (sub_self m).ge,
        ContinuousLinearEquiv.coe_coe, innerSL_apply_apply,
        sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]
      exact h.symm
    simpa using DFunLike.congr_fun hL y
  have hmem : A†.toFun u ∈ B†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun z ↦ by rw [inner_zero_left, horth]⟩
  exact LinearPMap.mem_ker_iff.2 ⟨⟨_, hmem⟩, rfl,
    LinearPMap.adjoint_apply_eq hdB _ fun z ↦ by rw [inner_zero_left, horth]⟩

/-- **Weak solutions of an elliptic complex lie in `H^m`.** On a compact manifold modelled on
`ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles
with Hermitian fibres, those of `E` and `G` smooth. Let `P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` be
classical pseudodifferential operators of order `m ≥ 0` with formal adjoints `P'` and `Q'` of order
`m`, such that the Laplacian `P P' + Q' Q` is elliptic of order `2m`. If `u ∈ L²(F, μ)` lies in the
domain of the adjoint of the realization of `P` and in that of the adjoint of the realization of
`Q'`, that is `P' u ∈ L²` and `Q u ∈ L²` weakly, then `u` lies in `H^m(M; F)`. -/
theorem IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_mem_adjoint_domain
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    {u : LpSection ℂ W F 2 μ}
    (h₀ : u ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm)†.domain)
    (h₁ : u ∈ (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ
      Q' hm)†.domain) :
    ∃ x : sectionChartSobolevSpace he' φ t' χ hχ b' m,
      sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm x = u := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
  set B := sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
    hm
  set J := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  -- `P' u = A† u` and `Q u = B† u` hold weakly, hence in `H^{-m}(M; E)` and `H^{-m}(M; G)`.
  have hg := sectionChartSobolevExtension_eq_sectionChartSobolevInclusion_of_forall_inner_eq hμ he ψ
    t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hE hP' hPP'
    (inner_toLp_eq_inner_adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
      hχ b' hφ hχφ hm hP ⟨u, h₀⟩)
  have hh := sectionChartSobolevExtension_eq_sectionChartSobolevInclusion_of_forall_inner_eq hμ he''
    ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ hm hG hQ
    (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')
    (inner_toLp_eq_inner_adjoint_sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ
      t' χ hχ b' hφ hχφ hm hQ' ⟨u, h₁⟩)
  -- So `Δ u = P (P' u) + Q' (Q u)` lies in `H^{-m}(M; F)`, and elliptic regularity applies.
  obtain ⟨x, hx⟩ := hΔ.exists_sectionChartSobolevInclusion_eq (t := t') (hρ := hχ) (b := b')
    (t' := t') (hχ := hχ) (b' := b')
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ') hφ hχφ hφ hχφ hm
    (x := J.symm u)
    (y := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P 0 (m - 2 * m)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm (A† ⟨u, h₀⟩)) +
      sectionChartSobolevExtension he'' ϑ t'' σ hσ b'' he' φ t' χ hχ b' Q' 0 (m - 2 * m)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he'' ϑ t'' σ hσ b'' hμ hϑ hσϑ).symm
          (B† ⟨u, h₁⟩))) <| by
    rw [sectionChartSobolevExtension_comp_add_comp (t := t) (hρ := hρ) (b := b) (t'' := t'')
        (hσ := hσ) (b'' := b'') hP hP' hQ hQ' hψ hρψ hφ hχφ hϑ hσϑ 0, hg, hh, map_add,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (t := t) (hρ := hρ)
        (b := b) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ (by linarith)
        (by linarith : 0 - 2 * m ≤ m - 2 * m) (by linarith) (by linarith),
      sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (t := t'') (hρ := hσ)
        (b := b'') (t' := t') (hχ := hχ) (b' := b') hQ' hϑ hσϑ (by linarith)
        (by linarith : 0 - 2 * m ≤ m - 2 * m) (by linarith) (by linarith)]
    simp only [ContinuousLinearMap.comp_apply, A, B]
  exact ⟨x, by
    rw [sectionChartSobolevToLpSection_apply, hx, ContinuousLinearEquiv.apply_symm_apply]⟩

/-- **The domain of an elliptic complex is `H^m`.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_mem_adjoint_domain`,
let `d₀ = (P')†` and `d₁ = (Q')†` be the weak realizations of `P` and `Q`. The domain
`dom d₁ ∩ dom d₀†` of the Hilbert complex they form, on which its Laplacian is defined, is the
Sobolev space `H^m(M; F)`, read in `L²(F, μ)`. -/
theorem IsSectionClassicalElliptic.adjoint_domain_inf_adjoint_adjoint_domain_eq_range
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†.domain ⊓
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P'
        hm)††.domain =
      LinearMap.range (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm).toLinearMap
    := by
  refine le_antisymm ?_ ?_
  · rintro u ⟨h₁, h₀⟩
    -- `d₀† ≤ (P)†`, since `d₀` extends the realization of `P`.
    have hle := LinearPMap.adjoint_anti
      (sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq hμ hψ hρψ hφ hχφ hP hP' hPP'
        hm)
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm)
    exact hΔ.exists_sectionChartSobolevToLpSection_eq_of_mem_adjoint_domain hμ hψ hρψ hφ hχφ hϑ
      hσϑ hE hG hP hP' hQ hQ' hPP' hQQ' hm (hle.1 h₀) h₁
  · -- `H^m(M; F)` is the domain of the realizations of `Q` and `P'`, which `d₁` and `d₀†` extend.
    rintro _ ⟨x, rfl⟩
    refine ⟨(sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq (t := t') (ρ := χ)
      (hρ := hχ) (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ'
        hm).1 (sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he' φ t'
          χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q hm x), ?_⟩
    exact (sectionChartSobolevRealization_le_adjoint_adjoint hμ hψ hρψ hφ hχφ hP hP' hPP' hm).1
      (sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b'
        hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm x)

/-- **The compactness property of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_mem_adjoint_domain`
with `m > 0`, the weak realizations `d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q` have the
compactness property at the identity: the sections `u` of `dom d₁ ∩ dom d₀†` with `‖u‖ ≤ 1`,
`‖d₁ u‖ ≤ 1` and `‖d₀† u‖ ≤ 1` form a relatively compact subset of `L²(F, μ)`. They are bounded in
`H^m(M; F)` by the estimate of the complex, and `H^m(M; F)` embeds compactly in `L²(F, μ)`. -/
theorem IsSectionClassicalElliptic.compactProperty_adjoint_sectionChartSobolevRealization
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m) :
    LinearPMap.CompactProperty
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm.le)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm.le)†
      (ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)) := by
  set J₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  set J₁ := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  set J₂ := sectionChartSobolevSpaceZeroEquivLpSection μ he'' ϑ t'' σ hσ b'' hμ hϑ hσϑ
  set D := ‖(J₀.symm : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0)‖ +
    ‖(J₂.symm : LpSection ℂ X G 2 μ →L[ℂ] sectionChartSobolevSpace he'' ϑ t'' σ hσ b'' 0)‖ +
    ‖(J₁.symm : LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' 0)‖
  obtain ⟨C, hC⟩ := hΔ.exists_norm_le_mul_norm_sectionChartSobolevExtension_add_add (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hP
    hP' hQ hQ' hψ hρψ hφ hχφ hϑ hσϑ hm.le
  rw [LinearPMap.compactProperty_id_iff]
  -- The set lies in the image of the ball of radius `|C| D` of `H^m(M; F)`.
  refine ((isCompactOperator_sectionChartSobolevToLpSection he' φ t' χ hχ b' hμ hφ hχφ
    hm).isCompact_closure_image_closedBall (|C| * D)).of_isClosed_subset isClosed_closure
    (closure_mono ?_)
  rintro u ⟨h₁, h₀, hu, h₁u, h₀u⟩
  obtain ⟨x, rfl⟩ := (hΔ.adjoint_domain_inf_adjoint_adjoint_domain_eq_range hμ hψ hρψ hφ hχφ hϑ hσϑ
    hE hG hP hP' hQ hQ' hPP' hQQ' hm.le).le ⟨h₁, h₀⟩
  refine ⟨x, mem_closedBall_zero_iff.2 ?_, rfl⟩
  -- On `H^m(M; F)`, `d₀†` and `d₁` are the realizations of `P'` and `Q`.
  have hdP' := sectionChartSobolevRealization_le_adjoint_adjoint (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm.le
  have hdQ := sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq (t := t') (ρ := χ)
    (hρ := hχ) (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ'
    hm.le
  rw [← hdP'.2 (x := ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization
      hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm.le x⟩) rfl,
    sectionChartSobolevRealization_apply hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm.le
      rfl] at h₀u
  rw [← hdQ.2 (x := ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization
      hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q hm.le x⟩) rfl,
    sectionChartSobolevRealization_apply hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q
      hm.le rfl] at h₁u
  rw [ContinuousLinearMap.coe_coe, sectionChartSobolevToLpSection_apply] at hu
  refine (hC x).trans <| (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
  gcongr
  refine add_le_add (add_le_add ?_ ?_) ?_
  -- Each norm is bounded through `H⁰ ≃ L²` by the corresponding `L²` norm, at most `1`.
  · simpa [J₀] using J₀.symm.toContinuousLinearMap.le_opNorm_of_le h₀u
  · simpa [J₂] using J₂.symm.toContinuousLinearMap.le_opNorm_of_le h₁u
  · simpa [J₁] using J₁.symm.toContinuousLinearMap.le_opNorm_of_le hu

/-! ### Hodge theory of an elliptic complex -/

/-- The data of the Hilbert complex `d₀ = (P')†`, `d₁ = (Q')†` used by its Hodge theory: `d₀` and
`d₁` are closed and densely defined, and `range d₀ ≤ ker d₁`. -/
private theorem hilbertComplex_data
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P'
        hm)†.IsClosed ∧
      Dense ((sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P'
        hm)†.domain : Set (LpSection ℂ V E 2 μ)) ∧
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†.IsClosed ∧
      Dense ((sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ
        Q' hm)†.domain : Set (LpSection ℂ W F 2 μ)) ∧
      LinearMap.range (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ
          hρψ P' hm)†.toFun ≤
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†.ker :=
  ⟨LinearPMap.adjoint_isClosed (dense_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ
      hχφ he ψ t ρ hρ b hψ hρψ P' hm),
    dense_adjoint_domain_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hP hP' hPP' hm,
    LinearPMap.adjoint_isClosed (dense_domain_sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b''
      hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q' hm),
    dense_adjoint_domain_sectionChartSobolevRealization (t := t') (ρ := χ) (hρ := hχ) (b := b')
      (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ' hm,
    range_adjoint_sectionChartSobolevRealization_le_ker hμ hψ hρψ hφ hχφ hϑ hσϑ hP' hQ' hPP' hQQ'
      hQP hm⟩

/-- **The cohomology of an elliptic complex is finite dimensional.** On a compact manifold modelled
on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be
bundles with Hermitian fibres, those of `E` and `G` smooth, and
`Γ(E) --P--> Γ(F) --Q--> Γ(G)` classical pseudodifferential operators of order `m > 0` with
`Q ∘ P = 0`, with formal adjoints `P'` and `Q'` of order `m`, such that the Laplacian
`P P' + Q' Q` is elliptic of order `2m`. Then the `L²` cohomology `ker d₁ ⧸ range d₀` of the weak
realizations `d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q` is finite dimensional. It is represented
by the harmonic sections (`LinearPMap.harmonicSpaceEquivCohomology`). -/
theorem IsSectionClassicalElliptic.finiteDimensional_cohomology
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    FiniteDimensional ℂ
      ((sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm.le)†.ker ⧸
        (LinearMap.range (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b
          hψ hρψ P' hm.le)†.toFun).comap
          (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
            hm.le)†.ker.subtype) := by
  obtain ⟨hc₀, hd₀, hc₁, -, hcomplex⟩ := hilbertComplex_data (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ
    hP hP' hQ hQ' hPP' hQQ' hQP hm.le
  exact (hΔ.compactProperty_adjoint_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hϑ hσϑ hE hG hP
    hP' hQ hQ' hPP' hQQ' hm).finiteDimensional_cohomology hc₀ hd₀ hc₁ hcomplex

/-- **The Hodge decomposition of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_cohomology`, `L²(F, μ)` is the sum of the
range of the weak realization `d₀ = (P')†` of `P`, the harmonic sections `ker d₁ ∩ ker d₀†` and the
range of `d₁†`, where `d₁ = (Q')†` is the weak realization of `Q`. The proof uses that the ranges of
`d₀` and `d₁` are closed, which `LinearPMap.CompactProperty.isClosed_range_left` and
`LinearPMap.CompactProperty.isClosed_range_right` derive from the compactness property
`TauCeti.IsSectionClassicalElliptic.compactProperty_adjoint_sectionChartSobolevRealization`. The
three summands are pairwise orthogonal (`LinearPMap.isOrtho_topologicalClosure_range_harmonicSpace`,
`LinearPMap.isOrtho_harmonicSpace_topologicalClosure_range_adjoint`,
`LinearPMap.isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint`). -/
theorem IsSectionClassicalElliptic.range_sup_harmonicSpace_sup_range_adjoint
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    LinearMap.range (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
        P' hm.le)†.toFun ⊔
      LinearPMap.harmonicSpace
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm.le)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm.le)† ⊔
      LinearMap.range (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b'
        hφ hχφ Q' hm.le)††.toFun = ⊤ := by
  obtain ⟨hc₀, hd₀, hc₁, hd₁, hcomplex⟩ := hilbertComplex_data (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ
    hP hP' hQ hQ' hPP' hQQ' hQP hm.le
  have h := hΔ.compactProperty_adjoint_sectionChartSobolevRealization (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ
    hE hG hP hP' hQ hQ' hPP' hQQ' hm
  exact LinearPMap.range_sup_harmonicSpace_sup_range_adjoint_of_isClosed hd₀ hc₁ hd₁ hcomplex
    (h.isClosed_range_left hc₀ hd₀ hc₁ hcomplex) (h.isClosed_range_right hd₀ hc₁ hcomplex)

/-- **The Laplacian of an elliptic complex has compact resolvent.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_cohomology`, the Laplacian
`d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q`, a
self-adjoint operator on `L²(F, μ)` (`LinearPMap.isSelfAdjoint_hodgeLaplacian`), has compact
resolvent. So its Green operator `LinearPMap.greenOperator` inverts it on the orthogonal complement
of the harmonic sections. -/
theorem IsSectionClassicalElliptic.hasCompactResolvent_hodgeLaplacian
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm.le)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm.le)†).HasCompactResolvent := by
  obtain ⟨hc₀, hd₀, hc₁, hd₁, hcomplex⟩ := hilbertComplex_data (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ
    hP hP' hQ hQ' hPP' hQQ' hQP hm.le
  exact (hΔ.compactProperty_adjoint_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hϑ hσϑ hE hG hP
    hP' hQ hQ' hPP' hQQ' hm).hasCompactResolvent_hodgeLaplacian hd₀ hc₀.isClosable hc₁ hd₁
    hcomplex

/-! ### Smooth sections and the Laplacian of the complex -/

/-- If `P'` is a formal adjoint of `P`, the weak realization `(P')†` of `P` sends the class of a
smooth section `u` of `E` to that of `P u`. -/
private theorem exists_adjoint_sectionChartSobolevRealization_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ u ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
        he ψ t ρ hρ b hψ hρψ P' hm)†.domain,
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        ⟨_, h⟩ = ContMDiffSection.toLp 2 μ (P u) := by
  have hle := sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  have hu := toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
    b' hφ hχφ P hm u
  exact ⟨hle.1 hu, (LinearPMap.apply_comp_inclusion hle ⟨_, hu⟩).symm.trans
    (sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hP u)⟩

/-- If `P'` is a formal adjoint of `P`, the double adjoint `(P')††` of the realization of `P'` sends
the class of a smooth section `v` of `F` to that of `P' v`. -/
private theorem exists_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ v ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
        he ψ t ρ hρ b hψ hρψ P' hm)††.domain,
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)††
        ⟨_, h⟩ = ContMDiffSection.toLp 2 μ (P' v) := by
  have hle := sectionChartSobolevRealization_le_adjoint_adjoint (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  have hv := toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ
    b hψ hρψ P' hm v
  exact ⟨hle.1 hv, (LinearPMap.apply_comp_inclusion hle ⟨_, hv⟩).symm.trans
    (sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm hP'
      v)⟩

/-- If `P'` is a formal adjoint of `P`, the triple adjoint `(P')†††` of the realization of `P'`, the
double adjoint of the weak realization `(P')†` of `P`, sends the class of a smooth section `u` of
`E` to that of `P u`. -/
private theorem exists_adjoint_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ u ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
        he ψ t ρ hρ b hψ hρψ P' hm)†††.domain,
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†††
        ⟨_, h⟩ = ContMDiffSection.toLp 2 μ (P u) := by
  set A := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm
  have hd := dense_adjoint_domain_sectionChartSobolevRealization (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  -- `A† ≤ A†††`, since `A†` and its adjoint `A††` are densely defined.
  have hle : A† ≤ A††† := LinearPMap.IsFormalAdjoint.le_adjoint
    ((dense_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
      P' hm).mono (sectionChartSobolevRealization_le_adjoint_adjoint hμ hψ hρψ hφ hχφ hP hP' hPP'
        hm).1)
    (LinearPMap.adjoint_isFormalAdjoint hd)
  obtain ⟨hu, hAu⟩ := exists_adjoint_sectionChartSobolevRealization_toLp_eq (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm u
  exact ⟨hle.1 hu, (LinearPMap.apply_comp_inclusion hle ⟨_, hu⟩).symm.trans hAu⟩

/-- The Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` and `d₁ = (Q')†` contains
the class of every smooth section `v` of `F` in its domain, and sends it to the class of
`(P P' + Q' Q) v`. -/
private theorem exists_hodgeLaplacian_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ v ∈ (LinearPMap.hodgeLaplacian
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†).domain,
      LinearPMap.hodgeLaplacian
          (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
          (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
            hm)† ⟨_, h⟩ =
        ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) v) := by
  set A := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm
  set B := sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
    hm
  -- `d₀† = A††` and `d₀†† = A†††` act by `P'` and `P`; `d₁ = B†` and `d₁† = B††` by `Q` and `Q'`.
  obtain ⟨h₀, hA₀⟩ := exists_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm v
  obtain ⟨h₀', hA₀'⟩ := exists_adjoint_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq
    (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
    (P' v)
  obtain ⟨h₁, hB₁⟩ := exists_adjoint_sectionChartSobolevRealization_toLp_eq (t := t') (ρ := χ)
    (hρ := hχ) (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ'
    hm v
  obtain ⟨h₁', hB₁'⟩ := exists_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq (t := t')
    (ρ := χ) (hρ := hχ) (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ
    hQ' hQQ' hm (Q v)
  have hmem₀ : A†† ⟨_, h₀⟩ ∈ A†††.domain := by rw [hA₀]; exact h₀'
  have hmem₁ : B† ⟨_, h₁⟩ ∈ B††.domain := by rw [hB₁]; exact h₁'
  refine ⟨LinearPMap.mem_hodgeLaplacian_domain.2 ⟨⟨h₀, hmem₀⟩, ⟨h₁, hmem₁⟩⟩, ?_⟩
  rw [LinearPMap.hodgeLaplacian_apply, LinearPMap.adjointComp_apply,
    LinearPMap.adjointComp_apply]
  calc A††† ⟨A†† ⟨_, h₀⟩, hmem₀⟩ + B†† ⟨B† ⟨_, h₁⟩, hmem₁⟩
      = A††† ⟨_, h₀'⟩ + B†† ⟨_, h₁'⟩ := by
        congr 1
        · exact congrArg A††† (Subtype.ext hA₀)
        · exact congrArg B†† (Subtype.ext hB₁)
    _ = ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) v) := by
        rw [hA₀', hB₁', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add]

/-- **Smooth sections lie in the domain of the Laplacian of the complex.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(G)` be classical pseudodifferential operators of order `m ≥ 0` with formal adjoints
`P'` and `Q'` of order `m`. The class of every smooth section of `F` lies in the domain of the
Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q`. -/
theorem toLp_mem_domain_hodgeLaplacian
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ContMDiffSection.toLp 2 μ v ∈ (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).domain :=
  (exists_hodgeLaplacian_toLp_eq hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v).1

/-- **On smooth sections the Laplacian of the complex is `P P' + Q' Q`.** Under the hypotheses of
`TauCeti.toLp_mem_domain_hodgeLaplacian`, the Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations
`d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q` sends the class of a smooth section `v` of `F` to the
class of `(P P' + Q' Q) v`. -/
theorem hodgeLaplacian_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    LinearPMap.hodgeLaplacian
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†
        ⟨_, toLp_mem_domain_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v⟩ =
      ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) v) :=
  (exists_hodgeLaplacian_toLp_eq hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v).2

/-! ### The Laplacian of an elliptic complex and its harmonic sections -/

/-- **The Laplacian of an elliptic complex is the realization of `P P' + Q' Q`.** On a compact
manifold modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E`,
`F`, `G` be bundles with Hermitian fibres, that of `F` smooth, and
`Γ(E) --P--> Γ(F) --Q--> Γ(G)` classical pseudodifferential operators of order `m ≥ 0` with
`Q ∘ P = 0`, with formal adjoints `P'` and `Q'` of order `m`, such that `P P' + Q' Q` is elliptic
of order `2m`. Then the Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` of `P`
and `d₁ = (Q')†` of `Q`, on its maximal domain, is the realization of `P P' + Q' Q` in `L²(F, μ)`
with domain `H^{2m}(M; F)`. -/
theorem IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    LinearPMap.hodgeLaplacian
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)† =
      sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ
        (P ∘ₗ P' + Q' ∘ₗ Q) (mul_nonneg zero_le_two hm) := by
  obtain ⟨hc₀, hd₀, hc₁, hd₁, hcomplex⟩ := hilbertComplex_data (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ
    hP hP' hQ hQ' hPP' hQQ' hQP hm
  have hL := LinearPMap.isSelfAdjoint_hodgeLaplacian hd₀ hc₀.isClosable hc₁ hd₁ hcomplex
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hDD := ContMDiffSection.integral_inner_comp_add_comp_eq hPP' hQQ'
  have h2m := mul_nonneg zero_le_two hm
  have hR := isFormalAdjoint_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ
    hχ b' hφ hχφ h2m hD hD hDD
  -- Every `g` in the domain of the Laplacian `Δ` is a weak solution of `(P P' + Q' Q) g = Δ g`,
  -- since `Δ` is symmetric and acts on smooth sections by `P P' + Q' Q`.
  have hweak (g : (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).domain) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      ⟪(g : LpSection ℂ W F 2 μ), ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) u)⟫_ℂ =
        ⟪LinearPMap.hodgeLaplacian
          (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
          (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
            hm)† g, ContMDiffSection.toLp 2 μ u⟫_ℂ := by
    rw [← hodgeLaplacian_toLp (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b')
      (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm u]
    exact (hL.isFormalAdjoint g ⟨_, toLp_mem_domain_hodgeLaplacian (t := t) (hρ := hρ) (b := b)
      (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ
      hσϑ hP hP' hQ hQ' hPP' hQQ' hm u⟩).symm
  refine LinearPMap.eq_of_le_of_isFormalAdjoint hL hR ⟨fun g hg ↦ ?_, fun g g' hgg' ↦ ?_⟩
  · -- Elliptic regularity for weak solutions puts `g` in `H^{2m}(M; F)`.
    obtain ⟨x, hx⟩ := hΔ.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq hμ he' φ t' χ
      hχ b' hφ hχφ h2m hF hD hDD (hweak ⟨g, hg⟩)
    exact (mem_domain_sectionChartSobolevRealization_iff hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ
      b' hφ hχφ _ h2m).2 ⟨x, hx⟩
  · -- Both values have the same inner products with the classes of smooth sections.
    refine (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
      ENNReal.ofNat_ne_top).eq_of_inner_left ℂ fun u ↦ ?_
    have hu := hR g' ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
      he' φ t' χ hχ b' hφ hχφ _ h2m u⟩
    rw [sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ _
      h2m hD u] at hu
    rw [hu, ← hgg', hweak]

/-- **The kernel of the realization of the Laplacian.** On a compact manifold modelled on `ℝⁿ`,
with a finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles with
Hermitian fibres, that of `F` smooth, and `P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` classical
pseudodifferential operators of order `m ≥ 0` with formal adjoints `P'` and `Q'` of order `m`,
such that `P P' + Q' Q` is elliptic of order `2m`. The kernel of the realization of `P P' + Q' Q`
in `L²(F, μ)` with domain `H^{2m}(M; F)` consists of the classes of the smooth sections `h` of `F`
with `P' h = 0` and `Q h = 0`. -/
theorem IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ
        (P ∘ₗ P' + Q' ∘ₗ Q) (mul_nonneg zero_le_two hm)).ker =
      (LinearMap.ker P' ⊓ LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have h2m := mul_nonneg zero_le_two hm
  rw [← ContMDiffSection.ker_comp_add_comp_eq_inf_ker hPP' hQQ']
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · -- By elliptic regularity `f` lies in every `H^s(M; F)`, so it is a smooth section.
    obtain ⟨u, rfl⟩ := (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he' φ t'
      χ hχ b' hμ hφ hχφ f).2 fun s hs ↦
        hΔ.ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection hμ he' φ
          t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ h2m hD hs hf
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.1 hf
    refine ⟨u, ContMDiffSection.toLp_injective 2 μ ?_, rfl⟩
    rw [map_zero, ← sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b'
      hφ hχφ _ h2m hD u, ← hy0]
    exact congrArg _ (Subtype.ext hy)
  · rintro _ ⟨u, hu, rfl⟩
    exact LinearPMap.mem_ker_iff.2 ⟨_, rfl, by
      rw [sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ _
        h2m hD u, LinearMap.mem_ker.1 hu, map_zero]⟩

/-- **Harmonic sections of an elliptic complex are smooth.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization`, the `L²`
harmonic sections `ker d₁ ∩ ker d₀†` of the weak realizations `d₀ = (P')†` of `P` and
`d₁ = (Q')†` of `Q` are exactly the classes of the smooth sections `h` of `F` with `P' h = 0` and
`Q h = 0`, the kernel of the realization of `P P' + Q' Q`. -/
theorem IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    LinearPMap.harmonicSpace
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)† =
      (LinearMap.ker P' ⊓ LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ) := by
  obtain ⟨hc₀, -, -, hd₁, -⟩ := hilbertComplex_data (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ'
    hPP' hQQ' hQP hm
  rw [← LinearPMap.ker_hodgeLaplacian hc₀.isClosable hd₁,
    hΔ.hodgeLaplacian_eq_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hϑ hσϑ hF hP hP' hQ hQ'
      hPP' hQQ' hQP hm,
    hΔ.ker_sectionChartSobolevRealization_comp_add_comp hμ hφ hχφ hP hP' hQ hQ' hPP' hQQ' hm]

/-- Under the hypotheses of `TauCeti.IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp`, the
`L²` harmonic sections of the weak realizations of an elliptic complex have the dimension of the
space of smooth sections `h` of `F` with `P' h = 0` and `Q h = 0`. -/
theorem IsSectionClassicalElliptic.finrank_harmonicSpace
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    Module.finrank ℂ (LinearPMap.harmonicSpace
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†) =
      Module.finrank ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [hΔ.harmonicSpace_eq_map_toLp hμ hψ hρψ hφ hχφ hϑ hσϑ hF hP hP' hQ hQ' hPP' hQQ' hQP hm]
  exact (Submodule.equivMapOfInjective _ (ContMDiffSection.toLp_injective 2 μ) _).finrank_eq.symm

include hμ in
/-- Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp`, with the
Hermitian metric of `F` smooth and `m > 0`, the smooth sections `h` of `F` with `P' h = 0` and
`Q h = 0` form a finite-dimensional space: their
classes are the kernel of the realization of `P P' + Q' Q`, which has compact resolvent. For fibre
inner products over `ℝ` this is `TauCeti.finiteDimensional_ker_inf_ker_of_exact`. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Chart and frame data of `F` whose chart cutoffs add up to `1`.
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b' := Module.finBasis ℂ W
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hfin := (hΔ.hasCompactResolvent_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ hF
    hD (by positivity)
    (ContMDiffSection.integral_inner_comp_add_comp_eq hPP' hQQ')).finiteDimensional_ker
  rw [hΔ.ker_sectionChartSobolevRealization_comp_add_comp (t' := t') (hχ := hχ) (b' := b') hμ hφ
    hχφ hP hP' hQ hQ' hPP' hQQ' hm.le] at hfin
  exact
    (Submodule.equivMapOfInjective _ (ContMDiffSection.toLp_injective 2 μ) _).symm.finiteDimensional

/-! ### The smooth Hodge decomposition -/

include hμ in
/-- **The smooth Hodge decomposition of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp`, with the
Hermitian metric of `F` smooth and `m > 0`, every smooth section `f` of `F` is
`(P P' + Q' Q) w + h` for smooth sections `w` and `h` of `F` with `P' h = 0` and `Q h = 0`. Here
`h` is the orthogonal projection of `f` onto the harmonic sections, and `w` solves
`(P P' + Q' Q) w = f - h`. -/
theorem IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ w, f - (P ∘ₗ P' + Q' ∘ₗ Q) w ∈ LinearMap.ker P' ⊓ LinearMap.ker Q := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Chart and frame data of `F` whose chart cutoffs add up to `1`.
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b' := Module.finBasis ℂ W
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hDD := ContMDiffSection.integral_inner_comp_add_comp_eq hPP' hQQ'
  have h2m : 0 < 2 * m := by positivity
  set R := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ
    (P ∘ₗ P' + Q' ∘ₗ Q) h2m.le
  have hRs := hΔ.isSelfAdjoint_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ h2m.le hF
    hD hDD
  have hRc := hΔ.hasCompactResolvent_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ hF
    hD h2m hDD
  have := hRc.hasOrthogonalProjection_ker
  have hker := hΔ.ker_sectionChartSobolevRealization_comp_add_comp (t' := t') (hχ := hχ) (b' := b')
    hμ hφ hχφ hP hP' hQ hQ' hPP' hQQ' hm.le
  -- `h` is the projection of `f` onto the kernel, and `R g = f - h` since `f - h ⊥ ker R`.
  obtain ⟨h, hh, hπ⟩ := hker.le (R.ker.starProjection_apply_mem (ContMDiffSection.toLp 2 μ f))
  obtain ⟨g, hg⟩ := (hRs.exists_apply_eq_iff_mem_orthogonal_ker hRc).2
    (R.ker.sub_starProjection_mem_orthogonal (ContMDiffSection.toLp 2 μ f))
  rw [← hπ, ← map_sub] at hg
  -- Elliptic regularity: `R g` is smooth, so `g` lies in every `H^s(M; F)` and is smooth.
  obtain ⟨w, hw⟩ := (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he' φ t' χ
    hχ b' hμ hφ hχφ g).2 fun s hs ↦
      range_sectionChartSobolevToLpSection_subset he' φ t' χ hχ b' hμ hφ hχφ hs
        (le_add_of_nonneg_right h2m.le) <|
        (hΔ.sectionChartSobolevRealization_apply_mem_range_iff hμ he' φ t' χ hχ b' hφ hχφ he' φ t'
          χ hχ b' hφ hχφ h2m.le hD hs g).1
          ⟨toSectionChartSobolevSpace he' φ t' χ hχ b' s (f - h), by
            rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hg]⟩
  refine ⟨w, ?_⟩
  have hDw : (P ∘ₗ P' + Q' ∘ₗ Q) w = f - h := ContMDiffSection.toLp_injective 2 μ <| by
    rw [← sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ _
      h2m.le hD w, ← hg]
    exact congrArg R (Subtype.ext hw)
  rwa [hDw, sub_sub_cancel]

include hμ in
/-- **The smooth Hodge splitting of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`, the smooth sections of `F` are
the sums of an element of the range of `P`, a smooth harmonic section, killed by `P'` and `Q`, and
an element of the range of `Q'`. -/
theorem IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m) :
    LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ⊔ LinearMap.range Q' = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨w, hw⟩ := hΔ.exists_sub_mem_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm f
  have hf : f = P (P' w) + (f - (P ∘ₗ P' + Q' ∘ₗ Q) w) + Q' (Q w) := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    abel
  rw [hf]
  exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, rfl⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right hw))) (Submodule.mem_sup_right ⟨_, rfl⟩)

/-! ### The smooth cohomology of an elliptic complex -/

include hμ in
/-- **Closed smooth sections are exact up to harmonic ones.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`, if `Q ∘ P = 0`, a smooth section
`f` of `F` with `Q f = 0` is the sum of an element of the range of `P` and a smooth harmonic
section, killed by `P'` and `Q`. -/
theorem IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right)
  obtain ⟨w, hw⟩ := hΔ.exists_sub_mem_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm f
  -- `Q' (Q w)` lies in the range of `Q'` and, since `Q f = 0`, in the kernel of `Q`, so it is `0`.
  have hQw : Q' (Q w) = 0 := by
    refine Submodule.disjoint_def.1 (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')) _ ⟨_, rfl⟩ ?_
    have h := LinearMap.mem_ker.1 hw.2
    have hQPw : Q (P (P' w)) = 0 := by simpa using LinearMap.congr_fun hQP (P' w)
    rw [LinearMap.mem_ker]
    simpa [LinearMap.mem_ker.1 hf, hQPw] using h
  have hf' : f = P (P' w) + (f - (P ∘ₗ P' + Q' ∘ₗ Q) w) := by simp [hQw]
  rw [hf']
  exact Submodule.add_mem_sup ⟨_, rfl⟩ hw

include hμ in
/-- Under the hypotheses of `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`,
inside `ker Q` the range of `P` and the smooth harmonic sections are complementary. -/
private theorem IsSectionClassicalElliptic.isCompl_comap_range_comap_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    IsCompl ((LinearMap.range P).comap (LinearMap.ker Q).subtype)
      ((LinearMap.ker P' ⊓ LinearMap.ker Q).comap (LinearMap.ker Q).subtype) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hker := hΔ.ker_eq_range_sup_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' ↦ Subtype.ext ?_, codisjoint_iff.2 ?_⟩
  · exact Submodule.disjoint_def.1
      (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq hPP') _ hx hx'.1
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : (x : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
        LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := hker ▸ x.property
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    exact Submodule.mem_sup.2 ⟨⟨y, LinearMap.range_le_ker_iff.2 hQP hy⟩, hy, ⟨z, hz.2⟩, hz,
      Subtype.ext hyz⟩

include hμ in
/-- **The smooth cohomology of an elliptic complex is represented by harmonic sections.** Under the
hypotheses of `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology
`ker Q ⧸ range P` of the complex of smooth sections at `F` is isomorphic to the space of smooth
harmonic sections, killed by `P'` and `Q`. The inverse sends a harmonic section to its class
(`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv_symm_apply`). -/
noncomputable def IsSectionClassicalElliptic.kerQuotientRangeEquiv
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) ≃ₗ[ℂ]
      ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (hΔ.isCompl_comap_range_comap_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm)).trans
    (Submodule.comapSubtypeEquivOfLe inf_le_right)

/-- The isomorphism `TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv` sends the class of
a smooth harmonic section to itself: its inverse sends a smooth section `h` of `F` with `P' h = 0`
and `Q h = 0` to the class of `h` in `ker Q ⧸ range P`. -/
@[simp]
theorem IsSectionClassicalElliptic.kerQuotientRangeEquiv_symm_apply
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) (h : ↥(LinearMap.ker P' ⊓ LinearMap.ker Q)) :
    (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ := by
  rw [kerQuotientRangeEquiv, LinearEquiv.symm_trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.comapSubtypeEquivOfLe_symm_apply]

include hμ in
/-- **The smooth cohomology of an elliptic complex is finite dimensional.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology `ker Q ⧸ range P`
of the complex of smooth sections `Γ(E) --P--> Γ(F) --Q--> Γ(G)` at `F` is finite dimensional. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    FiniteDimensional ℂ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) :=
  have := hΔ.finiteDimensional_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm
  (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).symm.finiteDimensional

include hμ in
/-- **Hodge theorem for the smooth cohomology of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology `ker Q ⧸ range P`
of the complex of smooth sections at `F` has the dimension of the space of smooth harmonic sections,
killed by `P'` and `Q`. -/
theorem IsSectionClassicalElliptic.finrank_ker_quotient_range
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    Module.finrank ℂ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) =
      Module.finrank ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).finrank_eq

end HilbertComplex

end TauCeti
