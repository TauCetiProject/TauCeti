/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.GraphSpace
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Family
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GraphSpace
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ContinuousQuantization

/-!
# The equivariant index of an equivariant elliptic operator between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with Hermitian fibres. Let a group `G` act on
`M`, preserving `μ`, and on `E` and `F` by fibrewise linear isometries covering this action
(`TauCeti.IsometricBundleAction`), so that `G` acts on `L²(E, μ)` and `L²(F, μ)` by unitary
representations (`TauCeti.IsometricBundleAction.lpSectionRepresentation`). Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` which
commutes with the actions: the action of `G` maps smooth sections of `E` to smooth sections, and
`P (g • u) = g • P u`.

* **Smooth sections are a core.** The realization of `P` in `L²`, with domain the Sobolev space
  `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is the closure of its restriction to
  smooth sections
  (`TauCeti.IsSectionClassicalElliptic.hasCore_range_toLp_sectionChartSobolevRealization`):
  smooth sections are dense in `H^m(M; E)`, and the realization is closed by the elliptic
  estimate.
* **Equivariance.** Hence the realization commutes with the actions of `G` on `L²(E, μ)` and
  `L²(F, μ)`
  (`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`): its
  restriction to smooth sections does, and so does the closure of an equivariant operator
  (`LinearPMap.IsEquivariant.of_hasCore`). In particular `H^m(M; E)` is invariant.
* **Fredholm property.** The graph norm of the realization is equivalent to the norm of
  `H^m(M; E)`, so the realization, as a bounded operator on its graph space, is Fredholm
  (`TauCeti.IsSectionClassicalElliptic.isFredholm_graphSnd_sectionChartSobolevRealization`),
  with the index of the extension `H^m(M; E) → H⁰(M; F)` of `P`
  (`TauCeti.IsSectionClassicalElliptic.index_graphSnd_sectionChartSobolevRealization`).
* **The equivariant index.** For a topological group `G` whose actions on `L²(E, μ)` and
  `L²(F, μ)` are strongly continuous (as they are for continuous actions on smooth bundles,
  `TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`), the kernel and
  cokernel of `P` are finite-dimensional continuous representations of `G`, and the
  **equivariant index** of `P` is the virtual representation
  `ind_G P = [ker P] - [coker P]` in the representation ring of `G`
  (`TauCeti.sectionChartSobolevEquivariantIndex`). It refines the index of `P`: its character at
  the identity is the index of the extension `H^m(M; E) → H⁰(M; F)`
  (`TauCeti.repRingCharacter_sectionChartSobolevEquivariantIndex_one`).

* **Invariance.** For a compact group `G`, the representations on `L²(E, μ)` and `L²(F, μ)` are
  unitary, and all the realizations have the same domain `H^m(M; E)`, with graph spaces
  equivalent as representations
  (`ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv`). So the homotopy invariance
  of the equivariant index on fixed Hilbert spaces applies. Operators of lower order do not change
  the equivariant index (`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`): their
  extensions `H^m(M; E) → H⁰(M; F)` are compact. Hence the equivariant index only depends on the
  principal symbol
  (`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionClassicalPrincipalSymbol_eq`). It is
  locally constant along families of equivariant elliptic operators whose extensions
  `H^m(M; E) → H⁰(M; F)` are continuous in operator norm
  (`TauCeti.isLocallyConstant_sectionChartSobolevEquivariantIndex`), and two operators whose
  principal symbols are joined by a straight-line homotopy of elliptic symbols have the same
  equivariant index (`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_segment`), which is the
  equivariant form of (6.2) of Atiyah and Singer for straight-line homotopies.
* **Homotopy invariance.** More generally the equivariant index is locally constant along every
  family of equivariant elliptic operators whose principal symbols depend continuously on the
  parameter, with no continuity of the operators themselves assumed
  (`isLocallyConstant_sectionChartSobolevEquivariantIndex_of_sectionClassicalPrincipalSymbol_eq`
  in `TauCeti`): near each parameter the straight-line homotopy between the principal symbols stays
  elliptic (`TauCeti.eventually_forall_bijective_smul_add_smul_of_isCompact`), so the segment case
  applies. Unlike the case without group action
  (`isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti`), the operators cannot be replaced by a continuous quantization of their symbols, which
  need not be equivariant; the segment argument only compares the given equivariant operators.

## Main definitions

* `TauCeti.sectionChartSobolevEquivariantIndex`: the equivariant index `[ker P] - [coker P]` of an
  equivariant elliptic operator between bundles.

## Main results

* `TauCeti.IsSectionClassicalElliptic.hasCore_range_toLp_sectionChartSobolevRealization`: smooth
  sections are a core of the realization of an elliptic operator.
* `TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`: the
  realization of an equivariant elliptic operator is equivariant.
* `TauCeti.IsSectionClassicalElliptic.isFredholm_graphSnd_sectionChartSobolevRealization`,
  `TauCeti.IsSectionClassicalElliptic.index_graphSnd_sectionChartSobolevRealization`: the
  realization is Fredholm on its graph space, with the index of the Sobolev extension.
* `TauCeti.repRingCharacter_sectionChartSobolevEquivariantIndex_one`: the character of the
  equivariant index at the identity is the index.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`,
  `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionClassicalPrincipalSymbol_eq`:
  perturbations of lower order keep the equivariant index, which therefore only depends on the
  principal symbol.
* `TauCeti.isLocallyConstant_sectionChartSobolevEquivariantIndex`,
  `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_segment`: the equivariant index is locally
  constant along continuous families, in particular along straight-line homotopies of elliptic
  principal symbols.
* `isLocallyConstant_sectionChartSobolevEquivariantIndex_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti`: the equivariant index is locally constant along families of equivariant elliptic
  operators with continuously varying principal symbols.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_contDiffOn_homotopy`: in particular it is
  invariant along families of equivariant elliptic operators whose principal symbols form a jointly
  smooth homotopy.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index of a `G`-invariant elliptic operator with values in `R(G)`).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as closed operators in `L²`).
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
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ} (hm : 0 ≤ m)

/-! ### Smooth sections are a core -/

/-- **Smooth sections are a core of the realization of an elliptic operator.** For an elliptic
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0` on a compact manifold,
the realization of `P` in `L²` with domain `H^m(M; E)` is the closure of its restriction to the
classes of smooth sections. -/
theorem IsSectionClassicalElliptic.hasCore_range_toLp_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).HasCore
      (LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E) 2
        μ)) := by
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  rw [sectionChartSobolevRealization_def] at hcl ⊢
  -- The classes of smooth sections are the image of the dense subspace of smooth sections of
  -- `H^m(M; E)` under the inclusion into `L²(E, μ)`.
  have hrange : (LinearMap.range (toSectionChartSobolevSpace he ψ t ρ hρ b m)).map
      (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap =
      LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E) 2
        μ) := by
    rw [← LinearMap.range_comp]
    congr 1
    ext u
    simp
  rw [← hrange]
  exact ContinuousLinearMap.hasCore_domainOperator_map hcl
    (LinearMap.denseRange_toRangeClosure _)

/-! ### Equivariance -/

variable {G : Type*} [Group G] [MulAction G M] (Φ : IsometricBundleAction ℂ V E G)
  (Ψ : IsometricBundleAction ℂ W F G) (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

/-- **The realization of an equivariant elliptic operator is equivariant.** Let a group `G` act on
a compact manifold, preserving the measure `μ`, and on the bundles `E` and `F` by fibrewise linear
isometries `Φ` and `Ψ`. Suppose that the action maps smooth sections of `E` to smooth sections, and
that the elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`
commutes with it: if `v y = Φ g y (u (g⁻¹ • y))` for smooth sections `u` and `v` of `E`, then
`P v y = Ψ g y (P u (g⁻¹ • y))`. Then the realization of `P` in `L²`, with domain `H^m(M; E)`,
commutes with the representations of `G` on `L²(E, μ)` and `L²(F, μ)`. -/
theorem IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y))) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2) := by
  set R := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
  set D := LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
    2 μ)
  have hdom (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ContMDiffSection.toLp 2 μ u ∈ D ⊓ R.domain :=
    Submodule.mem_inf.2 ⟨LinearMap.mem_range_self _ u,
      toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
        hφ hχφ P hm u⟩
  -- On the class of a smooth section `u`, the restriction of the realization is `P u`.
  have happ {x : (R.domRestrict D).domain}
      {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hu : ContMDiffSection.toLp 2 μ u = x) :
      R.domRestrict _ x = ContMDiffSection.toLp 2 μ (P u) :=
    (LinearPMap.domRestrict_apply (y := ⟨_, (Submodule.mem_inf.1 (hdom u)).2⟩) hu.symm).trans
      (sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
        hP u)
  refine .of_hasCore (hPe.hasCore_range_toLp_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hm hP) (.of_map_apply (fun g x ↦ ?_) fun g x ↦ ?_)
  · obtain ⟨u, hu⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 x.property).1
    obtain ⟨v, hv⟩ := hΦ g u
    rw [← hu, Φ.lpSectionRepresentation_apply_toLp hμG hv]
    exact hdom v
  · obtain ⟨u, hu⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 x.property).1
    obtain ⟨v, hv⟩ := hΦ g u
    rw [happ (u := v) (by rw [← Φ.lpSectionRepresentation_apply_toLp hμG hv, hu]), happ hu,
      Ψ.lpSectionRepresentation_apply_toLp hμG (hPG g u v hv)]

/-! ### The Fredholm property on the graph space -/

/-- **The realization of an elliptic operator is Fredholm on its graph space.** For an elliptic
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0` on a compact manifold,
the realization of `P` in `L²` with domain `H^m(M; E)`, as a bounded operator from its graph space
to `L²(F, μ)`, is Fredholm: its graph space is isomorphic to `H^m(M; E)`, through which it is the
extension `H^m(M; E) → H⁰(M; F)` of `P`. -/
theorem IsSectionClassicalElliptic.isFredholm_graphSnd_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).graphSnd.IsFredholm := by
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hext := hPe.isFredholm_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ m
  rw [sub_self] at hext
  rw [sectionChartSobolevRealization_def] at hcl ⊢
  exact (ContinuousLinearMap.isFredholm_graphSnd_domainOperator_iff hcl).2 (hext.equiv_comp _)

/-- **The index of the realization.** For an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m ≥ 0` on a compact manifold, the index of the realization of `P`,
as a bounded operator from its graph space to `L²(F, μ)`, is the index of the extension
`H^m(M; E) → H⁰(M; F)` of `P`. -/
theorem IsSectionClassicalElliptic.index_graphSnd_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).graphSnd.index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).index := by
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  rw [sectionChartSobolevRealization_def] at hcl ⊢
  rw [ContinuousLinearMap.index_graphSnd_domainOperator hcl,
    ContinuousLinearMap.index_equiv_comp]

/-! ### The equivariant index -/

variable [TopologicalSpace G]

/-- **The equivariant index of an equivariant elliptic operator between bundles.** Let a
topological group `G` act on a compact manifold, preserving `μ`, and on the bundles `E` and `F` by
fibrewise linear isometries, with strongly continuous representations on `L²(E, μ)` and
`L²(F, μ)`. For an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m ≥ 0` commuting with the actions, as in
`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`, its kernel and
cokernel are finite-dimensional continuous representations of `G`, and its equivariant index is
the virtual representation `[ker P] - [coker P]` in the representation ring of `G`
(`ContIntertwiningMap.equivariantIndex`), for the realization of `P` as an intertwining map from
its graph space to `L²(F, μ)`. -/
def sectionChartSobolevEquivariantIndex (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) : contRepRing ℂ G :=
  (LinearPMap.graphSndIntertwiningMap (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t
      ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG)).equivariantIndex
    (by
      rw [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
      exact hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t'
        χ hχ b' hφ hχφ hm hP)
    (LinearPMap.continuous_graphSpaceRepresentation_apply _ hcE hcF) hcF

/-- The equivariant index of `P` is the equivariant index of its realization, as an intertwining
map from its graph space to `L²(F, μ)`. -/
theorem sectionChartSobolevEquivariantIndex_def
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (hR : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2))
    (hT : (LinearPMap.graphSndIntertwiningMap hR).toContinuousLinearMap.IsFredholm) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      (LinearPMap.graphSndIntertwiningMap hR).equivariantIndex hT
        (LinearPMap.continuous_graphSpaceRepresentation_apply hR hcE hcF) hcF :=
  (rfl)

/-- **The equivariant index refines the index.** The character of the equivariant index of an
equivariant elliptic operator `P : Γ(E) → Γ(F)` of order `m ≥ 0` at the identity is the index of
the extension `H^m(M; E) → H⁰(M; F)` of `P`: the dimension of the kernel of `P` minus that of its
cokernel. -/
theorem repRingCharacter_sectionChartSobolevEquivariantIndex_one
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    repRingCharacter ℂ G (contRepRingToRepRing ℂ G
        (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
          Ψ hμG hP hPe hΦ hPG hcE hcF)) 1 =
      ((sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).index : ℂ) := by
  rw [sectionChartSobolevEquivariantIndex,
    ContIntertwiningMap.repRingCharacter_equivariantIndex_one,
    LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap,
    hPe.index_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
      hχφ hm hP]

/-! ### Invariance of the equivariant index -/

section Invariance

/-- **The equivariant index of `P` on the common domain `H^m(M; E)`.** Let `A` be the extension
`H^m(M; E) → H⁰(M; F) = L²(F, μ)` of an elliptic equivariant classical operator `P` of order `m`,
and consider the partial operator `[x] ↦ A x` in `L²`, whose domain is the image of `H^m(M; E)`
under the embedding `sectionChartSobolevToLpSection` into `L²(E, μ)`. This partial operator is
closed, commutes with the actions of `G` on `L²(E, μ)` and `L²(F, μ)`, and is Fredholm on its
graph space, and its equivariant index there is the equivariant index of `P`
(`TauCeti.sectionChartSobolevEquivariantIndex`). This is the form in which the results of
`TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GraphSpace` apply. -/
theorem isClosed_and_exists_sectionChartSobolevEquivariantIndex_eq_equivariantIndex
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap.domainOperator
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).toLinearMap
        (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm)).IsClosed ∧
    ∃ (hf : LinearPMap.IsEquivariant
        ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap.domainOperator
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
              sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
            sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).toLinearMap
          (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm))
        (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2))
      (hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm),
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF =
        (LinearPMap.graphSndIntertwiningMap hf).equivariantIndex hF
          (LinearPMap.continuous_graphSpaceRepresentation_apply hf hcE hcF) hcF := by
  have hdef := sectionChartSobolevRealization_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
    P hm
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hF := hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ
    t' χ hχ b' hφ hχφ hm hP
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hF' : (LinearPMap.graphSndIntertwiningMap hR).toContinuousLinearMap.IsFredholm := by
    rwa [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
  -- The realization is the domain operator, so the two equivariant indices agree.
  rw [sectionChartSobolevEquivariantIndex_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
    Ψ hμG hP hPe hΦ hPG hcE hcF hR hF', ← hdef]
  exact ⟨hcl, hR, hF', rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Perturbations of lower order keep the equivariant index.** Let a compact group `G` act on a
compact manifold, preserving `μ`, and on the bundles `E` and `F` by fibrewise linear isometries,
with strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. If `P, P' : Γ(E) → Γ(F)` are
equivariant elliptic classical pseudodifferential operators of order `m ≥ 0` whose difference
`P' - P` has order `m' < m`, then `P` and `P'` have the same equivariant index: the extension of
`P' - P` to `H^m(M; E) → H⁰(M; F)` gains `m - m' > 0` orders, so it is compact by Rellich's
theorem, and compact equivariant perturbations keep the equivariant index. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_sub_mem
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hP'G : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P' v y = Ψ g y (P' u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (hPP' : P' - P ∈ sectionClassicalPseudodifferentialOperators m') (hm' : m' < m) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP' hP'e hΦ hP'G hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hP hPe hΦ hPG hcE hcF := by
  obtain ⟨hcl, hf, hF, h⟩ :=
    isClosed_and_exists_sectionChartSobolevEquivariantIndex_eq_equivariantIndex hμ he ψ t ρ
      hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hP hPe hΦ hPG hcE hcF
  obtain ⟨hcl', hf', hF', h'⟩ :=
    isClosed_and_exists_sectionChartSobolevEquivariantIndex_eq_equivariantIndex hμ he ψ t ρ
      hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hP' hP'e hΦ hP'G hcE hcF
  rw [h, h']
  refine ContinuousLinearMap.equivariantIndex_graphSndIntertwiningMap_eq_of_isCompactOperator_sub
    hcE hcF (Φ.isUnitary_lpSectionRepresentation hμG) (Ψ.isUnitary_lpSectionRepresentation hμG)
    hcl hcl' hf hf' hF hF' ?_
  rw [← ContinuousLinearMap.comp_sub,
    ← sectionChartSobolevExtension_sub_of_mem (s := m) (q := 0) hP' hP hψ hρψ (sub_self m).ge
      (sub_self m).ge]
  exact (isCompactOperator_sectionChartSobolevExtension_of_mem (s := m) (q := 0) hPP' hψ hρψ
    (by linarith)).clm_comp _

/-- **The equivariant index depends only on the principal symbol.** Let a compact group act as in
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`. Equivariant elliptic classical
pseudodifferential operators `P, P' : Γ(E) → Γ(F)` of order `m ≥ 0` with the same principal symbol
have the same equivariant index: `P' - P` has order `m - 1`. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_sectionClassicalPrincipalSymbol_eq
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hP'G : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P' v y = Ψ g y (P' u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (h : ∀ x ξ,
      sectionClassicalPrincipalSymbol m P' x ξ = sectionClassicalPrincipalSymbol m P x ξ) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP' hP'e hΦ hP'G hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hP hPe hΦ hPG hcE hcF :=
  sectionChartSobolevEquivariantIndex_eq_of_sub_mem hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
    hm Φ Ψ hμG hP hPe hP' hP'e hΦ hPG hP'G hcE hcF
    (sub_mem_sectionClassicalPseudodifferentialOperators_of_sectionClassicalPrincipalSymbol_eq hP'
      hP h) (sub_one_lt m)

/-- **The equivariant index is locally constant in continuous families.** Let a compact group act as
in `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`, and let `x ↦ A x` be a family of
equivariant elliptic classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m ≥ 0` whose
extensions `H^m(M; E) → H⁰(M; F)` depend continuously on `x` in operator norm. Then the
equivariant index of `A x` is a locally constant function of `x`. -/
theorem isLocallyConstant_sectionChartSobolevEquivariantIndex {X : Type*} [TopologicalSpace X]
    {A : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ x, A x ∈ sectionClassicalPseudodifferentialOperators m)
    (hAe : ∀ x, IsSectionClassicalElliptic m (A x))
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hAG : ∀ x (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, A x v y = Ψ g y (A x u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (hcont : Continuous fun x ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A x) m 0) :
    IsLocallyConstant fun x ↦
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG (hA x) (hAe x) hΦ (hAG x) hcE hcF := by
  choose hcl hf hF h using fun x ↦
    isClosed_and_exists_sectionChartSobolevEquivariantIndex_eq_equivariantIndex hμ he ψ t
      ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG (P := A x) (hA x) (hAe x) hΦ (hAG x) hcE hcF
  simp only [h]
  exact ContinuousLinearMap.isLocallyConstant_equivariantIndex_graphSndIntertwiningMap
    hcE hcF (Φ.isUnitary_lpSectionRepresentation hμG) (Ψ.isUnitary_lpSectionRepresentation hμG)
    (continuous_const.clm_comp hcont) hcl hf hF

/-- **Homotopy invariance of the equivariant index along a segment.** Let a compact group act as in
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`, and let `P, R : Γ(E) → Γ(F)` be
equivariant elliptic classical pseudodifferential operators of order `m ≥ 0` whose principal
symbols are joined by a straight-line homotopy of elliptic symbols:
`(1 - τ) σ_m(P)(x, ξ) + τ σ_m(R)(x, ξ)` is bijective for every `τ ∈ [0, 1]` and every nonzero
covector `ξ`. Then `P` and `R` have the same equivariant index. (The ellipticity of `P` and `R`
is the case `τ = 0, 1` of this hypothesis; it is assumed separately because their equivariant
indices take it as an argument.) -/
theorem sectionChartSobolevEquivariantIndex_eq_of_segment
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m R)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective ((1 - τ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ +
        (τ : ℂ) • sectionClassicalPrincipalSymbol m R x ξ)) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF := by
  -- The family `τ ↦ (1 - τ) P + τ R` over the unit interval.
  let A : unitInterval →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    fun τ ↦ (1 - ((τ : ℝ) : ℂ)) • P + ((τ : ℝ) : ℂ) • R
  have hA (τ : unitInterval) : A τ ∈ sectionClassicalPseudodifferentialOperators m :=
    add_mem (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hR)
  have hAe (τ : unitInterval) : IsSectionClassicalElliptic m (A τ) :=
    (isSectionClassicalElliptic_smul_add_smul_iff hP hR _ _).2 (h τ τ.property)
  have hAG (τ : unitInterval) (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) : A τ v y = Ψ g y (A τ u (g⁻¹ • y)) := by
    simp only [A, LinearMap.add_apply, LinearMap.smul_apply, ContMDiffSection.coe_add,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.add_apply, Pi.smul_apply, hPG g u v hv y,
      hRG g u v hv y, map_add, map_smul]
  have hext (τ : unitInterval) :
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A τ) m 0 =
        (1 - ((τ : ℝ) : ℂ)) • sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 +
          ((τ : ℝ) : ℂ) • sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R m 0 := by
    rw [sectionChartSobolevExtension_add_of_mem (s := m) (q := 0) (Submodule.smul_mem _ _ hP)
      (Submodule.smul_mem _ _ hR) hψ hρψ (sub_self m).ge (sub_self m).ge,
      sectionChartSobolevExtension_smul_of_mem (s := m) (q := 0) _ hP hψ hρψ (sub_self m).ge,
      sectionChartSobolevExtension_smul_of_mem (s := m) (q := 0) _ hR hψ hρψ (sub_self m).ge]
  have hconst := (isLocallyConstant_sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he'
    φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hA hAe hΦ hAG hcE hcF
    (by simp_rw [hext]; fun_prop)).apply_eq_of_preconnectedSpace 0 1
  convert hconst using 2 <;> simp [A]

/-- **The equivariant index is locally constant along continuous families of elliptic symbols.**
Let a compact group act as in `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`, and let
`y ↦ A y` be a family of equivariant elliptic classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m ≥ 0` whose principal symbols `a y` depend continuously on `y`: their
readings in all trivializations, read in every chart of the maximal atlas and localized by every
cutoff, are continuous in `y` as homogeneous symbols. Then the equivariant index of `A y` is a
locally constant function of `y`; in particular it is constant along such a family over a
preconnected space, for instance a homotopy of elliptic principal symbols over `[0, 1]`
(`IsLocallyConstant.apply_eq_of_preconnectedSpace`). No continuity of `y ↦ A y` is assumed. This is
the equivariant form of (6.2) of Atiyah and Singer. -/
theorem isLocallyConstant_sectionChartSobolevEquivariantIndex_of_sectionClassicalPrincipalSymbol_eq
    {X : Type*} [TopologicalSpace X] {a : X → sectionHomogeneousCotangentSymbols n V E W F m}
    (ha : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
      Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
          ℓ))
    {A : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ y, A y ∈ sectionClassicalPseudodifferentialOperators m)
    (hAe : ∀ y, IsSectionClassicalElliptic m (A y))
    (hAa : ∀ y, sectionClassicalPrincipalSymbol m (A y) = a y)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hAG : ∀ y (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ x, v x = Φ g x (u (g⁻¹ • x))) → ∀ x, A y v x = Ψ g x (A y u (g⁻¹ • x)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    IsLocallyConstant fun y ↦
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG (hA y) (hAe y) hΦ (hAG y) hcE hcF := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ ?_
  -- For `y` near `y₀`, the straight-line homotopy from `σ_m(A y₀)` to `σ_m(A y)` is elliptic.
  have h₀ (x : M) (_ : x ∈ Set.univ) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hξ : ξ ≠ 0) : Function.Bijective
        ((a y₀ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
          x ξ) := by
    rw [← hAa]
    exact isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 (hAe y₀) x) ξ hξ
  filter_upwards [eventually_forall_bijective_smul_add_smul_of_isCompact ha isCompact_univ h₀]
    with y hy
  refine (sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
    b' hφ hχφ hm Φ Ψ hμG (hA y₀) (hAe y₀) (hA y) (hAe y) hΦ (hAG y₀) (hAG y) hcE hcF
    fun τ hτ x ξ hξ ↦ ?_).symm
  rw [hAa, hAa]
  exact hy τ hτ x (Set.mem_univ x) ξ hξ

/-- **Homotopy invariance of the equivariant index along jointly smooth families of symbols.** Let
a compact group act as in `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sub_mem`, and let
`p ↦ c p` be a family of smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m`,
indexed by a real normed space, whose readings `χ(x) ψ(x) ℓ(t'ₓ (c_p(x, ξ) (t⁻¹ₓ v)))` in all
trivializations, read in every chart `e₀` of the maximal atlas, are jointly smooth in the parameter
`p`, the position and the nonzero frequency. If `A p : Γ(E) → Γ(F)`, for `p` in a preconnected set
`S`, for instance a segment, are equivariant elliptic classical pseudodifferential operators of
order `m ≥ 0` with principal symbols `c p`, then `A p₀` and `A p₁` have the same equivariant index
for all `p₀, p₁ ∈ S`. No continuity of `p ↦ A p` is assumed. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_contDiffOn_homotopy {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : Y → sectionHomogeneousCotangentSymbols n V E W F m}
    (hc : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContDiffOn ℝ ∞ (fun q : Y × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          ((c q.1 : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
            x ξ (t₀.symm x v)))) e₀ q.2)
        (Set.univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    {S : Set Y} (hS : IsPreconnected S)
    {A : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ p ∈ S, A p ∈ sectionClassicalPseudodifferentialOperators m)
    (hAe : ∀ p ∈ S, IsSectionClassicalElliptic m (A p))
    (hAc : ∀ p ∈ S, sectionClassicalPrincipalSymbol m (A p) = c p)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hAG : ∀ p ∈ S, ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ x, v x = Φ g x (u (g⁻¹ • x))) → ∀ x, A p v x = Ψ g x (A p u (g⁻¹ • x)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) {p₀ p₁ : Y}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG (hA p₀ hp₀) (hAe p₀ hp₀) hΦ (hAG p₀ hp₀) hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG (hA p₁ hp₁) (hAe p₁ hp₁) hΦ (hAG p₁ hp₁) hcE hcF := by
  -- Restricted to `S`, the family is continuous in every localized chart reading.
  have := isPreconnected_iff_preconnectedSpace.1 hS
  exact (isLocallyConstant_sectionChartSobolevEquivariantIndex_of_sectionClassicalPrincipalSymbol_eq
    hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG (a := fun p : S ↦ c p)
    (fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ e₀ he₀ θ₀ ↦
      (t₀.continuous_chartHomogeneousSymbol_of_contDiffOn ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀
        (hc t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀) θ₀).comp
        continuous_subtypeVal)
    (A := fun p : S ↦ A p) (fun p ↦ hA p p.property) (fun p ↦ hAe p p.property)
    (fun p ↦ hAc p p.property) hΦ (fun p ↦ hAG p p.property) hcE
    hcF).apply_eq_of_preconnectedSpace ⟨p₀, hp₀⟩ ⟨p₁, hp₁⟩

end Invariance

end TauCeti
