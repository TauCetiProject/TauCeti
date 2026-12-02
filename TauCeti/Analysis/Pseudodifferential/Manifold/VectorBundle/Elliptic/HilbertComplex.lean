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
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# The `L²` Hilbert complex of an elliptic complex on a compact manifold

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

The smooth Hodge theory of the complex, for a smooth Hermitian metric on `F`, is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge`.

**Weak solutions and other closed extensions.** The same analysis applies to sections that solve
the equations only against smooth sections, and needs a smooth fibre metric on `F` alone. A section
`f ∈ L²(F, μ)` with `P' f = g ∈ L²(E, μ)` and `Q f = h ∈ L²(G, μ)` weakly, that is with
`⟪f, P u⟫ = ⟪g, u⟫` and `⟪f, Q' w⟫ = ⟪h, w⟫` for all smooth sections `u` of `E` and `w` of `G`,
lies in `H^m(M; F)`, with the **Gaffney estimate**

`‖f‖_{H^m} ≤ C (‖f‖ + ‖g‖ + ‖h‖)`

(`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_and_norm_le`).
Pairing with a smooth section `v` of `F`, the extension of the formally self-adjoint `Δ`
(`TauCeti.forall_integral_inner_comp_add_comp_eq`) maps `f` to the element with pairings
`⟪Δ v, f⟫ = ⟪P' v, g⟫ + ⟪Q v, h⟫`
(`TauCeti.sectionChartSobolevPairing_comp_sectionChartSobolevExtension`), those of
`P g + Q' h ∈ H^{-m}(M; F)`; the pairings determine it
(`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`), and elliptic regularity and the elliptic
estimate for `Δ` conclude. Consequently, for `m > 0`, any `d₀ : L²(E, μ) → L²(F, μ)` extending `P`
on smooth sections and any `d₁ : L²(F, μ) → L²(G, μ)` contained in the weak realization of `Q`, such
as the closures of `P` and `Q` on smooth sections, have the compactness property
(`TauCeti.IsSectionClassicalElliptic.compactProperty`): `d₀†` is contained in the weak realization
of `P'`, so the bounded vectors of `dom d₁ ∩ dom d₀†` are bounded in `H^m(M; F)`. For a Hilbert
complex, this makes the harmonic space and the cohomology finite dimensional
(`LinearPMap.CompactProperty.finiteDimensional_harmonicSpace`,
`LinearPMap.CompactProperty.finiteDimensional_cohomology`).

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
* `TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_and_norm_le`: the
  Gaffney estimate for weak solutions.
* `TauCeti.IsSectionClassicalElliptic.compactProperty`: the compactness property of any `d₀`
  extending `P` on smooth sections and `d₁` inside the weak realization of `Q`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §§2–3 (Hilbert complexes,
  the compactness property, and elliptic complexes on closed manifolds).
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus: from Hodge theory to
  numerical stability*, Bull. Amer. Math. Soc. 47 (2010), §3.1.3 (the compactness property).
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
theorem sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq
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
theorem sectionChartSobolevRealization_le_adjoint_adjoint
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
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- `P' ∘ Q' = 0`, being formally adjoint to `Q ∘ P = 0`.
  have hPQ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯) :
      ContMDiffSection.toLp 2 μ (P' (Q' w)) = 0 := by
    rw [← LinearMap.comp_apply P' Q',
      ContMDiffSection.comp_eq_zero_of_forall_integral_inner_eq hPP' hQQ' hQP,
      LinearMap.zero_apply, map_zero]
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

end HilbertComplex

/-! ### Weak solutions and the compactness property of other closed extensions -/

section WeakSolution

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
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm U G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

/-! ### The Laplacian in the weak sense -/

section Weak

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ W)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁]
  {e₁ : ι₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ))
  (t₁ : ι₁ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₁ i)]
  (ρ₁ : ι₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet)
  (b₁ : Module.Basis κ₁ ℂ V)
  (hψ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (ψ₁ i) 1 x = 1)
  (hρψ₁ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), ρ₁ i ((e₁ i).symm y) = 1)
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
  (t₂ : ι₂ → Trivialization U (π U G)) [∀ i, MemTrivializationAtlas (t₂ i)]
  (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
  (b₂ : Module.Basis κ₂ ℂ U)
  (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
  (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)

include hμ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ in
/-- **The Laplacian of a weak solution.** If `f ∈ L²(F, μ)` satisfies `P' f = g` and `Q f = h`
weakly, for `g ∈ L²(E, μ)` and `h ∈ L²(G, μ)`, then the extension
`H⁰(M; F) → H^{-2m}(M; F)` of the Laplacian `P P' + Q' Q` maps `f` to `P g + Q' h ∈ H^{-m}(M; F)`,
read through `H⁰ = L²`. -/
private theorem sectionChartSobolevExtension_comp_add_comp_eq
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators (2 * m))
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    {f : LpSection ℂ W F 2 μ} {g : LpSection ℂ V E 2 μ} {h : LpSection ℂ U G 2 μ}
    (hg : ∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ)
    (hh : ∀ w, ⟪f, ContMDiffSection.toLp 2 μ (Q' w)⟫_ℂ = ⟪h, ContMDiffSection.toLp 2 μ w⟫_ℂ) :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ∘ₗ P' + Q' ∘ₗ Q) 0 (0 - 2 * m)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f) =
      sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : 0 - 2 * m ≤ 0 - m)
        (sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b P 0 (0 - m)
            ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hμ hψ₁ hρψ₁).symm
              g) +
          sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b Q' 0 (0 - m)
            ((sectionChartSobolevSpaceZeroEquivLpSection μ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ₂ hρψ₂).symm
              h)) := by
  have hP'P := ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP'
  have hΔΔ := forall_integral_inner_comp_add_comp_eq hPP' hQQ'
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hF` can be used as an instance, and
  -- compare the pairings of both sides with a smooth section `v` of `F`.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  refine eq_of_forall_sectionChartSobolevPairing_eq (he := he) (ψ := ψ) (t := t) (hρ := hρ)
    (b := b) hμ hψ hρψ fun v ↦ ?_
  have hΔv := DFunLike.congr_fun (sectionChartSobolevPairing_comp_sectionChartSobolevExtension hμ
    he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hF (m := 2 * m) hΔ hΔΔ v)
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f)
  have hPv := DFunLike.congr_fun (sectionChartSobolevPairing_comp_sectionChartSobolevExtension hμ
    he ψ t ρ hρ b hψ hρψ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hψ₁ hρψ₁ hF hP hP'P v)
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hμ hψ₁ hρψ₁).symm g)
  have hQ'v := DFunLike.congr_fun (sectionChartSobolevPairing_comp_sectionChartSobolevExtension hμ
    he ψ t ρ hρ b hψ hρψ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ hF hQ' hQQ' v)
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ₂ hρψ₂).symm h)
  have hv := DFunLike.congr_fun (sectionChartSobolevPairing_comp_sectionChartSobolevInclusion
    (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) hμ hψ hρψ v
    (by linarith : 0 - 2 * m ≤ 0 - m))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply] at hΔv hPv hQ'v hv
  rw [hΔv, hv, map_add, hPv, hQ'v]
  -- `⟪Δ v, f⟫ = ⟪P P' v, f⟫ + ⟪Q' Q v, f⟫ = ⟪P' v, g⟫ + ⟪Q v, h⟫` by the weak equations.
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add, inner_add_left,
    ← inner_conj_symm _ f, hg, inner_conj_symm, ← inner_conj_symm _ f, hh, inner_conj_symm]

include hμ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ in
/-- **Regularity of a weak solution.** In the setting of
`TauCeti.sectionChartSobolevExtension_comp_add_comp_eq`, if the Laplacian `P P' + Q' Q` is elliptic
of order `2m`, then `f` lies in `H^m(M; F)`, and the extension `H^m(M; F) → H^{-m}(M; F)` of the
Laplacian maps it to `P g + Q' h`. -/
private theorem exists_sectionChartSobolevInclusion_eq_and_sectionChartSobolevExtension_eq
    (hΔe : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators (2 * m))
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    {f : LpSection ℂ W F 2 μ} {g : LpSection ℂ V E 2 μ} {h : LpSection ℂ U G 2 μ}
    (hg : ∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ)
    (hh : ∀ w, ⟪f, ContMDiffSection.toLp 2 μ (Q' w)⟫_ℂ = ⟪h, ContMDiffSection.toLp 2 μ w⟫_ℂ) :
    ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
      sectionChartSobolevInclusion he ψ t ρ hρ b hm x =
          (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f ∧
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ∘ₗ P' + Q' ∘ₗ Q) m
            (m - 2 * m) x =
          sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m - 2 * m ≤ 0 - m)
            (sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b P 0 (0 - m)
                ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hμ hψ₁
                  hρψ₁).symm g) +
              sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b Q' 0 (0 - m)
                ((sectionChartSobolevSpaceZeroEquivLpSection μ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ₂
                  hρψ₂).symm h)) := by
  -- `Δ f = P g + Q' h` in `H^{-m}(M; F)`, so `f ∈ H^m(M; F)` by elliptic regularity.
  have hkey := sectionChartSobolevExtension_comp_add_comp_eq hμ he ψ t ρ hρ b hψ hρψ he₁ ψ₁ t₁ ρ₁
    hρ₁ b₁ hψ₁ hρψ₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ hF hP hQ' hΔ hPP' hQQ' hm hg hh
  obtain ⟨x, hx⟩ := hΔe.exists_sectionChartSobolevInclusion_eq hΔ hψ hρψ hψ hρψ hm
    (x := (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f)
    (y := sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m - 2 * m ≤ 0 - m) _) (by
      rw [hkey, ← ContinuousLinearMap.comp_apply,
        sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion])
  -- Included into `H^{-2m}(M; F)`, both sides are `Δ f`, and the inclusion is injective.
  refine ⟨x, hx, sectionChartSobolevInclusion_injective he ψ t ρ hρ b
    (by linarith : 0 - 2 * m ≤ m - 2 * m) ?_⟩
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (t := t) (hρ := hρ)
      (b := b) (t' := t) (hχ := hρ) (b' := b) hΔ hψ hρψ hm (by linarith : 0 - 2 * m ≤ m - 2 * m)
      (by linarith) le_rfl, sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion,
    ContinuousLinearMap.comp_apply, hx, hkey]

end Weak

/-! ### The Gaffney estimate -/

section Gaffney

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ W)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hμ hψ hρψ in
/-- **The Laplacian of a weak solution.** There is `D ≥ 0` such that, if `f ∈ L²(F, μ)` satisfies
`P' f = g` and `Q f = h` weakly, then `f` lies in `H^m(M; F)` and the extension
`H^m(M; F) → H^{-m}(M; F)` of the elliptic Laplacian maps it to an element of norm at most
`D (‖g‖ + ‖h‖)`. -/
private theorem exists_norm_sectionChartSobolevExtension_comp_add_comp_le
    (hΔe : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators (2 * m))
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    ∃ D ≥ 0, ∀ (f : LpSection ℂ W F 2 μ) (g : LpSection ℂ V E 2 μ) (h : LpSection ℂ U G 2 μ),
      (∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ) →
      (∀ w, ⟪f, ContMDiffSection.toLp 2 μ (Q' w)⟫_ℂ = ⟪h, ContMDiffSection.toLp 2 μ w⟫_ℂ) →
      ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
        sectionChartSobolevInclusion he ψ t ρ hρ b hm x =
            (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f ∧
          ‖sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ∘ₗ P' + Q' ∘ₗ Q) m
            (m - 2 * m) x‖ ≤ D * (‖g‖ + ‖h‖) := by
  -- Chart and frame data of `E` and `G`, to extend `P` and `Q'`.
  obtain ⟨N₁, c₁, ψ₁, ρ₁, hψ₁, hρ₁, hρψ₁⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N₂, c₂, ψ₂, ρ₂, hψ₂, hρ₂, hρψ₂⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := U) (V := G)
  set t₁ : Fin N₁ → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c₁ i)
  set t₂ : Fin N₂ → Trivialization U (π U G) := fun i ↦ trivializationAt U G (c₂ i)
  set b₁ := Module.finBasis ℂ V
  set b₂ := Module.finBasis ℂ U
  have he₁ (i : Fin N₁) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c₁ i)
  have he₂ (i : Fin N₂) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c₂ i)
  -- The extensions of `P` and `Q'` from `L²(E, μ)` and `L²(G, μ)` to `H^{-m}(M; F)`.
  set T₁ := sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m - 2 * m ≤ 0 - m) ∘L
    sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b P 0 (0 - m) ∘L
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hμ hψ₁ hρψ₁).symm :
        LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ 0)
  set T₂ := sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m - 2 * m ≤ 0 - m) ∘L
    sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b Q' 0 (0 - m) ∘L
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ₂ hρψ₂).symm :
        LpSection ℂ U G 2 μ →L[ℂ] sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0)
  refine ⟨max ‖T₁‖ ‖T₂‖, by positivity, fun f g h hg hh ↦ ?_⟩
  obtain ⟨x, hx, hΔx⟩ :=
    exists_sectionChartSobolevInclusion_eq_and_sectionChartSobolevExtension_eq hμ he ψ t ρ hρ b hψ
      hρψ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hψ₁ hρψ₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ hΔe hF hP hQ' hΔ hPP' hQQ' hm
      hg hh
  refine ⟨x, hx, ?_⟩
  -- `Δ x = T₁ g + T₂ h`, up to unfolding the composites `T₁` and `T₂`.
  calc _ = ‖T₁ g + T₂ h‖ := by
        rw [hΔx, map_add]
        simp only [T₁, T₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    _ ≤ ‖T₁‖ * ‖g‖ + ‖T₂‖ * ‖h‖ :=
        (norm_add_le _ _).trans (add_le_add (T₁.le_opNorm g) (T₂.le_opNorm h))
    _ ≤ max ‖T₁‖ ‖T₂‖ * (‖g‖ + ‖h‖) := by
        rw [mul_add]
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]

include hμ hψ hρψ in
/-- **The Gaffney estimate for elliptic complexes.** On a compact manifold modelled on `ℝⁿ`, with a
finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles with Hermitian
fibres, that of `F` smooth, and `P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` classical pseudodifferential
operators of order `m ≥ 0` with formal adjoints `P'` and `Q'` of order `m`, such that the
Laplacian `P P' + Q' Q` is elliptic of order `2m`. There is a constant `C` such that every
`f ∈ L²(F, μ)` with `P' f = g ∈ L²(E, μ)` and `Q f = h ∈ L²(G, μ)` weakly, that is with
`⟪f, P u⟫ = ⟪g, u⟫` and `⟪f, Q' w⟫ = ⟪h, w⟫` for all smooth sections `u` of `E` and `w` of `G`,
lies in the Sobolev space `H^m(M; F)`, with `‖f‖_{H^m} ≤ C (‖f‖ + ‖g‖ + ‖h‖)`. -/
theorem IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_and_norm_le
    (hΔe : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    ∃ C, ∀ (f : LpSection ℂ W F 2 μ) (g : LpSection ℂ V E 2 μ) (h : LpSection ℂ U G 2 μ),
      (∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ) →
      (∀ w, ⟪f, ContMDiffSection.toLp 2 μ (Q' w)⟫_ℂ = ⟪h, ContMDiffSection.toLp 2 μ w⟫_ℂ) →
      ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
        sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x = f ∧
          ‖x‖ ≤ C * (‖f‖ + ‖g‖ + ‖h‖) := by
  -- The Laplacian has order `2m`; the order lemma is stated with the real fibre metrics.
  have hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators (2 * m) := by
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
    exact comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  obtain ⟨D, hD, hΔD⟩ := exists_norm_sectionChartSobolevExtension_comp_add_comp_le hμ he ψ t ρ hρ b
    hψ hρψ hΔe hF hP hQ' hΔ hPP' hQQ' hm
  -- The elliptic estimate `‖x‖_{H^m} ≤ C (‖Δ x‖_{H^{-m}} + ‖x‖_{H⁰})`.
  obtain ⟨C, hC⟩ := hΔe.exists_norm_le_mul_norm_sectionChartSobolevExtension_add (t := t) (hρ := hρ)
    (b := b) (t' := t) (hχ := hρ) (b' := b) hΔ hψ hρψ hψ hρψ (s := m) (r := 0) hm
  set K := ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
    LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0)
  refine ⟨|C| * (‖K‖ + D), fun f g h hg hh ↦ ?_⟩
  obtain ⟨x, hx, hΔx⟩ := hΔD f g h hg hh
  refine ⟨x, ?_, ?_⟩
  · rw [sectionChartSobolevToLpSection_apply, hx, ContinuousLinearEquiv.apply_symm_apply]
  have hx₀ : ‖sectionChartSobolevInclusion he ψ t ρ hρ b hm x‖ ≤ ‖K‖ * ‖f‖ := hx ▸ K.le_opNorm f
  calc ‖x‖ ≤ C * (‖sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ∘ₗ P' + Q' ∘ₗ Q) m
        (m - 2 * m) x‖ + ‖sectionChartSobolevInclusion he ψ t ρ hρ b hm x‖) := hC x
    _ ≤ |C| * (D * (‖g‖ + ‖h‖) + ‖K‖ * ‖f‖) :=
        mul_le_mul (le_abs_self C) (add_le_add hΔx hx₀) (by positivity) (abs_nonneg C)
    _ ≤ |C| * ((‖K‖ + D) * (‖f‖ + ‖g‖ + ‖h‖)) := by
        gcongr
        nlinarith [mul_nonneg (norm_nonneg K) (norm_nonneg g),
          mul_nonneg (norm_nonneg K) (norm_nonneg h), mul_nonneg hD (norm_nonneg f)]
    _ = |C| * (‖K‖ + D) * (‖f‖ + ‖g‖ + ‖h‖) := (mul_assoc _ _ _).symm

end Gaffney

/-! ### The compactness property -/

include hμ in
/-- **The compactness property of an elliptic complex.** On a compact manifold modelled on `ℝⁿ`,
with a finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles with
Hermitian fibres, that of `F` smooth, and `P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` classical
pseudodifferential operators of order `m > 0` with formal adjoints `P'` and `Q'` of order `m`, such
that the Laplacian `P P' + Q' Q` is elliptic of order `2m`. Let `d₀ : L²(E, μ) → L²(F, μ)` extend
`P` on smooth sections, and let `d₁ : L²(F, μ) → L²(G, μ)` be contained in the weak realization of
`Q`: `⟪f, Q' w⟫ = ⟪d₁ f, w⟫` for `f` in its domain and every smooth section `w` of `G`. The
closures of `P` and `Q` on smooth sections are such operators. Then the pair `d₀`, `d₁` has the
compactness property: the vectors `f ∈ dom d₁ ∩ dom d₀†` with `‖f‖`, `‖d₁ f‖` and `‖d₀† f‖` at most
`1` form a relatively compact subset of `L²(F, μ)`. -/
theorem IsSectionClassicalElliptic.compactProperty
    (hΔe : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m)
    {d₀ : LpSection ℂ V E 2 μ →ₗ.[ℂ] LpSection ℂ W F 2 μ}
    {d₁ : LpSection ℂ W F 2 μ →ₗ.[ℂ] LpSection ℂ U G 2 μ}
    (hd₀ : ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ d₀.domain,
      d₀ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (P u))
    (hd₁ : ∀ (f : d₁.domain) w, ⟪(f : LpSection ℂ W F 2 μ), ContMDiffSection.toLp 2 μ (Q' w)⟫_ℂ =
      ⟪d₁ f, ContMDiffSection.toLp 2 μ w⟫_ℂ) :
    LinearPMap.CompactProperty d₀ d₁ (ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)) := by
  -- Chart and frame data of `F`, to read its Sobolev space `H^m(M; F)`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  set t : Fin N → Trivialization W (π W F) := fun i ↦ trivializationAt W F (c i)
  set b := Module.finBasis ℂ W
  obtain ⟨C, hC⟩ := hΔe.exists_sectionChartSobolevToLpSection_eq_and_norm_le hμ he ψ t ρ hρ b hψ
    hρψ hF hP hP' hQ hQ' hPP' hQQ' hm.le
  have hdense : Dense (d₀.domain : Set (LpSection ℂ V E 2 μ)) :=
    (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
      ENNReal.ofNat_ne_top).mono <| by
      rintro _ ⟨u, rfl⟩
      exact (hd₀ u).1
  -- The bounded vectors of `dom d₁ ∩ dom d₀†` form a bounded subset of `H^m(M; F)`, which embeds
  -- compactly in `L²(F, μ)`.
  rw [LinearPMap.compactProperty_id_iff]
  refine ((isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ
    hm).isCompact_closure_image_closedBall (|C| * 3)).of_isClosed_subset isClosed_closure
    (closure_mono ?_)
  rintro f ⟨h₁, h₀, hf, hd₁f, hd₀f⟩
  -- `f` is a weak solution of `P' f = d₀† f` and of `Q f = d₁ f`.
  obtain ⟨x, hx, hxn⟩ := hC f (d₀.adjoint ⟨f, h₀⟩) (d₁ ⟨f, h₁⟩) (fun u ↦ by
      obtain ⟨hu, hPu⟩ := hd₀ u
      rw [← hPu]
      exact (LinearPMap.adjoint_isFormalAdjoint hdense ⟨f, h₀⟩ ⟨_, hu⟩).symm)
    (hd₁ ⟨f, h₁⟩)
  refine ⟨x, mem_closedBall_zero_iff.2 ?_, hx⟩
  calc ‖x‖ ≤ C * (‖f‖ + ‖d₀.adjoint ⟨f, h₀⟩‖ + ‖d₁ ⟨f, h₁⟩‖) := hxn
    _ ≤ |C| * (‖f‖ + ‖d₀.adjoint ⟨f, h₀⟩‖ + ‖d₁ ⟨f, h₁⟩‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * 3 := by gcongr; linarith

end WeakSolution

end TauCeti
