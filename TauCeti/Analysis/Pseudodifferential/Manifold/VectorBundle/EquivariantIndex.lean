/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.GraphSpace
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
import TauCeti.Analysis.Fredholm.Basic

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

Every equivariant bounded operator from the graph space of the realization to `L²(F, μ)` is an
intertwining map between the same two representations. When `G` is compact and both of these
representations are unitary, the homotopy invariance of the equivariant index of intertwining maps
(`ContinuousOn.equivariantIndex_eq`) therefore applies to norm-continuous families of such
operators through the realization of `P`.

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
  have hA := hext.equiv_comp
    (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ)
  rw [← ContinuousLinearMap.graphSnd_comp_domainOperatorGraphSpaceEquiv hcl] at hA
  have h := hA.comp_equiv (ContinuousLinearMap.domainOperatorGraphSpaceEquiv hcl).symm
  rwa [ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id] at h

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
  set e := ContinuousLinearMap.domainOperatorGraphSpaceEquiv hcl
  rw [← ContinuousLinearMap.index_comp_equiv _ e,
    ContinuousLinearMap.graphSnd_comp_domainOperatorGraphSpaceEquiv,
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

end TauCeti
