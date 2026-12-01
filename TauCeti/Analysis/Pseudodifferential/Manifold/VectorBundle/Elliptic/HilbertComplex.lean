/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# The compactness property of elliptic complexes between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F`, `G` smooth complex vector bundles with Hermitian fibres, that of `F`
smooth. Consider classical pseudodifferential operators of order `m`

`Γ(E) --P--> Γ(F) --Q--> Γ(G)`

with formal adjoints `P' : Γ(F) → Γ(E)` and `Q' : Γ(G) → Γ(F)` for `μ`, and suppose that the
Laplacian `Δ = P P' + Q' Q : Γ(F) → Γ(F)` is elliptic of order `2m`. When the principal symbols
form a complex, for instance when `Q ∘ P = 0`, this is the ellipticity of the complex: exactness of
the symbol sequence at every nonzero covector
(`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`).

**The Gaffney estimate.** A section `f ∈ L²(F, μ)` with `P' f ∈ L²(E, μ)` and `Q f ∈ L²(G, μ)`
weakly lies in the Sobolev space `H^m(M; F)`, with

`‖f‖_{H^m} ≤ C (‖f‖ + ‖P' f‖ + ‖Q f‖)`

(`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_and_norm_le`).
Here `P' f = g` weakly means `⟪f, P u⟫ = ⟪g, u⟫` for every smooth section `u` of `E`, and `Q f = h`
weakly means `⟪f, Q' w⟫ = ⟪h, w⟫` for every smooth section `w` of `G`. Neither `P'` nor `Q` needs
to be elliptic; only the Laplacian is.

**The compactness property.** Let `d₀ : L²(E, μ) → L²(F, μ)` and `d₁ : L²(F, μ) → L²(G, μ)` be
partial operators with `d₀` extending `P` on smooth sections and `d₁` contained in the weak
realization of `Q`, such as the closures of `P` and `Q` on smooth sections. For `m > 0`, the pair
has the compactness property of Hilbert complexes (`LinearPMap.CompactProperty`): the vectors of
`dom d₁ ∩ dom d₀†` bounded in the graph norm form a relatively compact subset of `L²(F, μ)`
(`TauCeti.IsSectionClassicalElliptic.compactProperty`). Indeed `d₀†` is contained in the weak
realization of `P'`, so by the Gaffney estimate these vectors form a bounded subset of `H^m(M; F)`,
which embeds compactly in `L²(F, μ)` by Rellich's theorem.

For a Hilbert complex, the compactness property closes the ranges of `d₁` and `d₀†`, and that of
`d₀` when `d₀` is closed, and makes the harmonic space `ker d₁ ⊓ ker d₀†` finite-dimensional
(`LinearPMap.CompactProperty.finiteDimensional_harmonicSpace`), so that it represents the
finite-dimensional cohomology `ker d₁ ⧸ range d₀`
(`LinearPMap.CompactProperty.finiteDimensional_cohomology`,
`LinearPMap.harmonicSpaceEquivCohomology`).

## The argument

Let `f`, `g = P' f` and `h = Q f` be as above. Read `f` in `H⁰(M; F) ≃ L²(F, μ)`, and `g`, `h` in
`H⁰(M; E)` and `H⁰(M; G)`. Pairing with a smooth section `v` of `F`, the extension of the formally
self-adjoint `Δ` (`TauCeti.forall_integral_inner_comp_add_comp_eq`) maps `f` to the element of
`H^{-2m}(M; F)` with pairings
`⟪Δ v, f⟫ = ⟪P P' v, f⟫ + ⟪Q' Q v, f⟫ = ⟪P' v, g⟫ + ⟪Q v, h⟫`
(`TauCeti.sectionChartSobolevPairing_comp_sectionChartSobolevExtension`), those of the element
`P g + Q' h` of `H^{-m}(M; F)`. The pairings determine the elements of the Sobolev spaces
(`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`), so `Δ f = P g + Q' h ∈ H^{-m}(M; F)`, and
elliptic regularity (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`)
puts `f` in `H^m(M; F)`. The elliptic estimate
`‖f‖_{H^m} ≤ C (‖Δ f‖_{H^{-m}} + ‖f‖_{H⁰})`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add`)
and the boundedness of the extensions of `P` and `Q'` give the Gaffney estimate.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and their Laplacians).
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §2 (Hilbert complexes
  with compact domain embeddings and their finite-dimensional cohomology).
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus: from Hodge theory to
  numerical stability*, Bull. Amer. Math. Soc. 47 (2010), §3.1.3 (the compactness property).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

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

/-! ### Formal adjoints -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [BorelSpace M] [IsFiniteMeasure μ] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
/-- **Formal adjoints are symmetric.** If `P'` is a formal adjoint of `P` for `μ`, that is
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P' v⟫ dμ` for all smooth sections `u` and `v`, then `P` is a formal adjoint
of `P'`: conjugating the identity swaps the two factors of each inner product, since conjugation
commutes with the integral (`integral_conj`). This is the bundle version of
`TauCeti.integral_inner_symm_of_forall_integral_inner_eq`. -/
theorem forall_integral_inner_eq_symm
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪P' u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ := fun u v ↦ by
  simpa only [← integral_conj, inner_conj_symm] using congrArg (starRingEnd ℂ) (hPP' v u).symm

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ U] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm U G] in
/-- **The Laplacian is formally self-adjoint.** If `P'` and `Q'` are formal adjoints of `P` and `Q`
for `μ`, then the Laplacian `P P' + Q' Q` is its own formal adjoint. -/
theorem forall_integral_inner_comp_add_comp_eq
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪(P ∘ₗ P' + Q' ∘ₗ Q) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (P ∘ₗ P' + Q' ∘ₗ Q) v x⟫_ℂ ∂μ := by
  intro u v
  -- Expand in `L²`, then move `P`, `Q'` across with `hPP'`, `hQQ'` and their symmetric forms.
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ← ContMDiffSection.inner_toLp, map_add,
    inner_add_left, inner_add_right]
  simp only [ContMDiffSection.inner_toLp]
  rw [hPP', ← forall_integral_inner_eq_symm hPP', forall_integral_inner_eq_symm hQQ', ← hQQ']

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
  have hP'P := forall_integral_inner_eq_symm hPP'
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

end TauCeti
