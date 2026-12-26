/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support.ContMDiffMap
import TauCeti.Geometry.Diffeomorphism.Open
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling

/-!
# The Weinstein chart of the diagonal on maps near the identity

Let `M` be a compact manifold and let `φ : U ≃ V` be a chart from an open neighbourhood `U` of the
diagonal of `M × M` to an open neighbourhood `V` of the zero section of `T*M`, sending each
diagonal point `(x, x)` to the zero covector at `x`, such as the Weinstein chart of the diagonal of
a compact symplectic manifold
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`).

`TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart` reads the graphs of the maps of a
*smooth family* `k_p` through the identity as graphs of one-forms. This file does the same for all
maps `k : M → M` close to the identity in the weak Whitney (`C^∞`) topology on
`C^∞⟮I, M; I, M⟯`, with no family, and shows that the resulting chart and its inverse are
continuous.

**The chart.** For a map `k` near the identity, the graph `{(x, k x)}` lies in `U`, and
`x ↦ π(φ(x, k x))` is a diffeomorphism of `M`, with inverse `f`. The covectors
`θ_k(y) = φ(f y, k (f y))` form the graph of a one-form `θ_k`, whose image under `φ⁻¹` is the graph
of `k`:

`φ⁻¹(θ_k(y)) = (f y, k (f y))`

(`Diffeomorph.diagonalChart`, `Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph`). The
chart `k ↦ θ_k`, with values in the `C^∞` maps `M → T*M`, sends the identity to the zero section
(`Diffeomorph.diagonalChart_id`) and is continuous at every map close enough to the identity
(`Diffeomorph.eventually_continuousAt_diagonalChart`). The one-form is unique
(`Diffeomorph.eq_of_symm_section_mem_graph`), and when `k` is a diffeomorphism and `φ` pulls
`ω = -dλ` back to `pr₂^* σ - pr₁^* σ`, it is closed exactly when `k` preserves `σ`
(`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`).

**The inverse chart.** For a map `S : M → T*M` near the zero section, `S` has values in `V`, and
both components `f₁, f₂` of `φ⁻¹ ∘ S` are diffeomorphisms. So the image of `S` under `φ⁻¹` is the
graph `{(f₁ x, h (f₁ x))}` of the diffeomorphism `h = f₂ ∘ f₁⁻¹`
(`Diffeomorph.diagonalChartSymm`, `Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm`).
The inverse chart `S ↦ h`, with values in the diffeomorphisms with their weak Whitney topology,
sends the zero section to the identity (`Diffeomorph.diagonalChartSymm_zero`) and is continuous at
every map close enough to the zero section
(`Diffeomorph.eventually_continuousAt_diagonalChartSymm`). The two charts are inverse to each other
near the identity and near the zero section, among the maps lying over the identity of `M`
(`Diffeomorph.eventually_diagonalChartSymm_diagonalChart`,
`Diffeomorph.eventually_diagonalChart_diagonalChartSymm`).

Both charts are built from continuous operations of the weak Whitney topologies: graphs, pairs and
composites of maps, composition with `φ` or `φ⁻¹` on maps with values in their open domains
(`ContMDiffMap.continuousOn_compOpens_manifoldWeakWhitney`), and inversion of the diffeomorphisms
equal to the identity outside a compact set `K`
(`ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact`, with `K = M`). Maps close to a
diffeomorphism of the compact manifold `M` are diffeomorphisms
(`Diffeomorph.isOpen_range_toContMDiffMap`), so the domains of the charts are open.

**Consequences.** For every `C^∞` map `k` close to the identity, the graph of `k` is the image of
the graph of a one-form lying in any prescribed neighbourhood of the zero section
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`). For a compact set `K`
of scalars and a one-form `α` close to zero, the image of the graph of `s α` under `φ⁻¹` is the
graph of a diffeomorphism for every `s ∈ K`
(`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`).

`TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.LocallyContractible` uses the two
charts to show that the symplectomorphism group of a compact symplectic manifold is strongly
locally contractible.

**Maps supported in a compact set.** The same charts serve a manifold `M` that need not be compact,
once the maps are supported in a fixed compact set `K`, as for the compactly supported
symplectomorphisms of a noncompact symplectic manifold. On the `C^∞` maps `k : M → M` equal to the
identity outside `K`, with the weak Whitney topology, the chart is continuous at every map close
enough to the identity (`Diffeomorph.eventually_continuousWithinAt_diagonalChart_of_isCompact`),
and `θ_k` is the zero covector outside `K`
(`Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph_of_isCompact`). On the maps
`S : M → T*M` equal to the zero section outside `K`, the inverse chart, read in the `C^∞` maps
`M → M`, is continuous at every map close enough to the zero section
(`Diffeomorph.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact`), and its values are
the identity outside `K`
(`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact`). The two charts are
inverse to each other there
(`Diffeomorph.eventually_diagonalChartSymm_diagonalChart_of_isCompact`,
`Diffeomorph.eventually_diagonalChart_diagonalChartSymm_of_isCompact`). The weak Whitney topology
of a noncompact source only controls compact sets, so the arguments of the compact case are run
relative to `K`: a map equal to the identity outside `K` has its graph in `U` as soon as it does
over `K`; maps near the identity and equal to it outside `K` are diffeomorphisms
(`Diffeomorph.eventually_exists_diffeomorph_coe_eq_of_isCompact`); and inversion is continuous on
the diffeomorphisms equal to the identity outside `K`
(`ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact`). For compact `M` the continuity of
the charts on their domains is the case `K = M`.

**Fixed compact support.** For a manifold `M` that need not be compact, the last part of the file
bundles both charts on a fixed compact support `K`: the diffeomorphisms fixing `Kᶜ` pointwise
carry the weak Whitney topology of `TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport`,
the supported sections into `T*M` are `ContMDiffSection.supportedSections` for the cotangent
bundle, bundled as `ContMDiffSection.SupportedSection` with zero section
`ContMDiffSection.zeroSupportedSection`, and the chart and its inverse are continuous near the
identity and near the zero section
(`Diffeomorph.eventually_continuousAt_diagonalChartFixing`,
`Diffeomorph.eventually_continuousAt_diagonalChartSymmFixing`). The inverse chart sends the zero
supported section to the identity (`Diffeomorph.diagonalChartSymmFixing_zero`). The chart of a
supported diffeomorphism takes values in `ContMDiffSection.SupportedSection` for the cotangent
bundle and hence lies over the identity of `M` (`ContMDiffSection.supportedSection_proj`),
agreeing eventually with `Diffeomorph.diagonalChart`
(`Diffeomorph.eventually_coe_diagonalChartFixing`,
`Diffeomorph.coe_diagonalChartFixing`), and the support-stage charts are inverse near the
identity and near the zero section
(`Diffeomorph.eventually_diagonalChartSymmFixing_diagonalChartFixing`,
`Diffeomorph.eventually_diagonalChartFixing_diagonalChartSymmFixing`). The inverse chart also has
the value lemma `Diffeomorph.coe_diagonalChartSymmFixing`, and the chart sends the identity to the
zero supported section (`Diffeomorph.diagonalChartFixing_one`). When the diagonal chart is not
supported in `K`, the chart takes the zero supported section
(`Diffeomorph.diagonalChartFixing_eq_zero`), and when the inverse chart does not fix `Kᶜ`, the
inverse chart takes the identity (`Diffeomorph.diagonalChartSymmFixing_eq_one`).

## Main results

* `Diffeomorph.eventually_continuousAt_diagonalChart`,
  `Diffeomorph.eventually_continuousAt_diagonalChartSymm`: the chart and its inverse are continuous
  near the identity and near the zero section.
* `Diffeomorph.eventually_diagonalChartSymm_diagonalChart`,
  `Diffeomorph.eventually_diagonalChart_diagonalChartSymm`: they are inverse to each other there.
* `Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`: for `k` close to the
  identity in the weak Whitney topology, the graph of `k` is the image under `φ⁻¹` of the graph of
  a one-form whose graph lies in any prescribed weak Whitney neighbourhood of the zero section.
* `Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`: for a one-form `α` close to
  the zero section in the weak Whitney topology and `s` in a compact set, the image of the graph of
  `s α` under `φ⁻¹` is the graph of a diffeomorphism.
* `Diffeomorph.eventually_continuousAt_diagonalChartFixing`,
  `Diffeomorph.eventually_continuousAt_diagonalChartSymmFixing`: with a fixed compact support
  `K` and `M` not necessarily compact, the charts on diffeomorphisms fixing `Kᶜ` and on supported
  sections into `T*M` are continuous near the identity and near the zero section.
* `Diffeomorph.eventually_diagonalChartSymmFixing_diagonalChartFixing`,
  `Diffeomorph.eventually_diagonalChartFixing_diagonalChartSymmFixing`: with a fixed compact
  support `K` and `M` not necessarily compact, the support-stage charts are inverse near the
  identity and near the zero section.
* `Diffeomorph.eventually_continuousWithinAt_diagonalChart_of_isCompact`,
  `Diffeomorph.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact`: for `M` not
  necessarily compact, the chart and its inverse are continuous on the maps supported in a compact
  set `K`, near the identity and near the zero section.
* `Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph_of_isCompact`,
  `Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact`: there, they read
  maps as graphs of one-forms and one-forms as graphs of diffeomorphisms, all supported in `K`.
* `Diffeomorph.eventually_diagonalChartSymm_diagonalChart_of_isCompact`,
  `Diffeomorph.eventually_diagonalChart_diagonalChartSymm_of_isCompact`: there, they are inverse to
  each other.
* `Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph_of_isCompact`: for a one-form
  `α` supported in `K` and close to the zero section, and `s` in a compact set, the image of the
  graph of `s α` under `φ⁻¹` is the graph of a diffeomorphism.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (the weak topology).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney
  TauCeti.FixingSubgroupWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}

/-! ### One-forms read from maps near the identity -/

variable (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-- The image under `φ` of a point of `U`, as a `C^∞` map into `T*M`. -/
private def imageMap : C^∞⟮I.prod I, U; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ⟨fun u ↦ φ u, contMDiff_subtypeVal.comp φ.contMDiff⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem imageMap_apply (u : U) : imageMap φ u = φ u :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The diagonal `x ↦ (x, x)` has values in `U`. -/
private theorem diagonal_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) (x : M) :
    (ContMDiffMap.id.prodMk ContMDiffMap.id : C^∞⟮I, M; I.prod I, M × M⟯) x ∈ U := by
  rw [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]
  exact (hφ₀ x).1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- `φ` sends the diagonal to the zero section, the graph of the zero one-form. -/
private theorem compOpens_imageMap_diagonal
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    (imageMap φ).compOpens (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
        (ContMDiffMap.id.prodMk ContMDiffMap.id) =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.compOpens_apply _ _ (diagonal_mem φ hφ₀), imageMap_apply, map_zero,
      ContMDiffSection.toContMDiffMap_zero_apply, ← (hφ₀ x).2]
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

/-! ### Graphs of one-forms near the zero section -/

/-- The image under `φ⁻¹` of a point of `V`, followed by a `C^∞` map `pr : M × M → M`. -/
private def symmImageMap (pr : C^∞⟮I.prod I, M × M; I, M⟯) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), V; I, M⟯ :=
  pr.comp ⟨fun v ↦ φ.symm v, contMDiff_subtypeVal.comp φ.symm.contMDiff⟩

/-! ### Continuity of the chart and of its inverse -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The graph of the zero one-form is the zero section, in its simp-normal form. -/
private theorem degreeOneEquiv_zero_toContMDiffMap :
    (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap =
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap :=
  congrArg _ (map_zero _)

/-- The projection to `M` of the image under `φ` of the graph `x ↦ (x, k x)` of `k`. -/
private def projGraph (k : C^∞⟮I, M; I, M⟯) : C^∞⟮I, M; I, M⟯ :=
  ContMDiffMap.totalSpaceProj.comp ((imageMap φ).compOpens
    (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
    (ContMDiffMap.id.prodMk k))

/-- **The Weinstein chart of the diagonal on maps.** For a map `k : M → M` near the identity, the
graph `y ↦ θ_y` of the one-form `θ` whose graph `φ⁻¹` carries onto the graph of `k`: its value at
`y` is `φ(f y, k (f y))`, where `f` is the inverse of the diffeomorphism
`x ↦ π(φ(x, k x))`. Only its values at maps near the identity are meaningful
(`Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph`). -/
def diagonalChart (k : C^∞⟮I, M; I, M⟯) :
    C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  (imageMap φ).compOpens (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
    (((projGraph φ k).toDiffeomorph).symm.toContMDiffMap.prodMk
      (k.comp ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap))

/-- The maps near which `Diffeomorph.diagonalChart` is defined: their graphs lie in `U`, and the
projection of the image of the graph under `φ` is a diffeomorphism. -/
private def chartDomain : Set C^∞⟮I, M; I, M⟯ :=
  {k | ∀ x, (x, k x) ∈ U} ∩
    projGraph φ ⁻¹' range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem continuousOn_projGraph : ContinuousOn (projGraph φ) {k | ∀ x, (x, k x) ∈ U} :=
  (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney
    ContMDiffMap.totalSpaceProj).comp_continuousOn
    ((ContMDiffMap.continuousOn_compOpens_manifoldWeakWhitney (imageMap φ) _).comp
      (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun _ hk ↦ hk)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem projGraph_apply {k : C^∞⟮I, M; I, M⟯} (hk : ∀ x, (x, k x) ∈ U) (x : M) :
    projGraph φ k x = (φ ⟨(x, k x), hk x⟩ : CotangentBundle I M).proj := by
  rw [projGraph, ContMDiffMap.comp_apply, ContMDiffMap.compOpens_apply _ _ fun x ↦ hk x,
    imageMap_apply]
  simp only [ContMDiffMap.totalSpaceProj_apply, ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The projection of the image of the graph of `k` fixes every point fixed by `k`. -/
private theorem projGraph_apply_of_apply_eq
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : C^∞⟮I, M; I, M⟯} (hk : ∀ x, (x, k x) ∈ U) {x : M} (hx : k x = x) :
    projGraph φ k x = x := by
  have hpt : (⟨(x, k x), hk x⟩ : U) = ⟨(x, x), (hφ₀ x).1⟩ := Subtype.ext (Prod.ext rfl hx)
  rw [projGraph_apply φ hk, hpt, (hφ₀ x).2, zeroSection_proj]

private theorem isOpen_chartDomain : IsOpen (chartDomain φ) := by
  refine (continuousOn_projGraph φ).isOpen_inter_preimage ?_
    (isOpen_range_toContMDiffMap (by simp))
  have h := (ContMDiffMap.isOpen_setOf_forall_mem (I := I) (M := M) (n := ∞) (J := I.prod I)
    U).preimage (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
      ((continuous_const (y := (ContMDiffMap.id : C^∞⟮I, M; I, M⟯))).prodMk continuous_id))
  convert h using 1
  ext k
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, ContMDiffMap.prodMk_apply,
    ContMDiffMap.id_apply, id_eq]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On its domain, the chart is the image under `φ` of the points `(f y, k (f y))`, where `f` is
the inverse of the projection of the image of the graph of `k`. -/
private theorem diagonalChart_spec {k : C^∞⟮I, M; I, M⟯} (hk : k ∈ chartDomain φ) :
    ∃ (hU : ∀ y, (((projGraph φ k).toDiffeomorph).symm y,
        k (((projGraph φ k).toDiffeomorph).symm y)) ∈ U),
      (∀ y, φ.diagonalChart k y = φ ⟨_, hU y⟩) ∧
      ∀ x, (projGraph φ k).toDiffeomorph x = (φ ⟨(x, k x), hk.1 x⟩ : CotangentBundle I M).proj :=
  by
  have hU (y : M) : (((projGraph φ k).toDiffeomorph).symm y,
      k (((projGraph φ k).toDiffeomorph).symm y)) ∈ U := hk.1 _
  refine ⟨hU, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [diagonalChart, ContMDiffMap.compOpens_apply _ _ fun y ↦ hU y, imageMap_apply]
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply, coe_toContMDiffMap]
  · rw [← coe_toContMDiffMap, ContMDiffMap.toContMDiffMap_toDiffeomorph hk.2, projGraph,
      ContMDiffMap.comp_apply, ContMDiffMap.compOpens_apply _ _ fun x ↦ hk.1 x, imageMap_apply]
    simp only [ContMDiffMap.totalSpaceProj_apply, ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

omit [I.Boundaryless] [CompactSpace M] in
/-- The chart is continuous on the maps of its domain equal to the identity outside a compact
set `K`. For compact `M`, taking `K = M` gives continuity on the whole domain. -/
private theorem continuousOn_diagonalChart_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ContinuousOn φ.diagonalChart (chartDomain φ ∩ {k | ∀ x ∉ K, k x = x}) := by
  -- The inverse `f` of the projection of the image of the graph depends continuously on `k`: the
  -- projection is a diffeomorphism equal to the identity outside `K`.
  have hf : ContinuousOn (fun k ↦ ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap)
      (chartDomain φ ∩ {k | ∀ x ∉ K, k x = x}) :=
    (ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact hK).comp
      ((continuousOn_projGraph φ).mono fun _ hk ↦ hk.1.1) fun _ hk ↦
        ⟨hk.1.2, fun _ hx ↦ projGraph_apply_of_apply_eq φ hφ₀ hk.1.1 (hk.2 _ hx)⟩
  have hF : ContinuousOn (fun k ↦ ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap.prodMk
      (k.comp ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap))
      (chartDomain φ ∩ {k | ∀ x ∉ K, k x = x}) :=
    ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp_continuousOn (hf.prodMk
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp_continuousOn
        (continuousOn_id.prodMk hf)))
  refine (ContMDiffMap.continuousOn_compOpens_manifoldWeakWhitney (imageMap φ) _).comp hF
    fun k hk y ↦ ?_
  obtain ⟨hU, -, -⟩ := φ.diagonalChart_spec hk.1
  simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply]
  exact hU y

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem projGraph_id
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    projGraph φ ContMDiffMap.id = ContMDiffMap.id :=
  ContMDiffMap.ext fun x ↦ by
    rw [projGraph, ContMDiffMap.comp_apply, compOpens_imageMap_diagonal φ hφ₀, map_zero,
      ContMDiffSection.toContMDiffMap_zero_apply]
    simp only [ContMDiffMap.totalSpaceProj_apply, zeroSection_proj, ContMDiffMap.id_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem id_mem_chartDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ContMDiffMap.id ∈ chartDomain φ :=
  ⟨fun x ↦ (hφ₀ x).1, by
    rw [mem_preimage, projGraph_id φ hφ₀]
    exact ⟨_, toContMDiffMap_refl⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The chart sends the identity to the zero section. -/
@[simp]
theorem diagonalChart_id
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    φ.diagonalChart ContMDiffMap.id =
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap :=
  by
  rw [← degreeOneEquiv_zero_toContMDiffMap, ← compOpens_imageMap_diagonal φ hφ₀, diagonalChart,
    projGraph_id φ hφ₀, ContMDiffMap.toDiffeomorph_id, symm_refl, toContMDiffMap_refl]
  -- Mathlib has no `ContMDiffMap.id_comp`, so collapse `id.comp id` by extensionality.
  have hid : (ContMDiffMap.id : C^∞⟮I, M; I, M⟯).comp ContMDiffMap.id = ContMDiffMap.id :=
    ContMDiffMap.ext fun x ↦ by simp only [ContMDiffMap.comp_apply, ContMDiffMap.id_apply]
  rw [hid]

/-- **The Weinstein chart of the diagonal is continuous near the identity.** Let `M` be compact and
let `φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of `M × M` to an open
neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at `x`. Then
the chart `k ↦ θ_k` (`Diffeomorph.diagonalChart`), read in the weak Whitney topologies of the
`C^∞` maps `M → M` and `M → T*M`, is continuous at every map close enough to the identity. -/
theorem eventually_continuousAt_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id, ContinuousAt φ.diagonalChart k := by
  filter_upwards [(isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀)] with k hk
  exact (φ.continuousOn_diagonalChart_of_isCompact hφ₀ isCompact_univ k
    ⟨hk, fun x hx ↦ absurd (mem_univ x) hx⟩).continuousAt
    (mem_of_superset ((isOpen_chartDomain φ).mem_nhds hk) fun k hk ↦
      ⟨hk, fun x hx ↦ absurd (mem_univ x) hx⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On its domain, the image under `φ⁻¹` of the graph of the chart is the graph of `k`, parametrized
by the inverse of the projection of the image of the graph of `k`. -/
private theorem symm_diagonalChart_eq_graph {k : C^∞⟮I, M; I, M⟯} (hk : k ∈ chartDomain φ) :
    ∃ hV : ∀ y, φ.diagonalChart k y ∈ V, ∀ y, (φ.diagonalChart k y).proj = y ∧
      (φ.symm ⟨_, hV y⟩ : M × M) = (((projGraph φ k).toDiffeomorph).symm y,
        k (((projGraph φ k).toDiffeomorph).symm y)) := by
  obtain ⟨hU, hθ, hproj⟩ := φ.diagonalChart_spec hk
  refine ⟨fun y ↦ hθ y ▸ (φ _).property, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [hθ, ← hproj, apply_symm_apply]
  · have hpt : (⟨_, hθ y ▸ (φ _).property⟩ : V) = φ ⟨_, hU y⟩ := Subtype.ext (hθ y)
    rw [hpt, φ.symm_apply_apply]

/-- **The chart reads maps near the identity as graphs of one-forms.** For every map `k` close
enough to the identity, the value of `Diffeomorph.diagonalChart` at `k` lies over the identity of
`M` and in `V`, and there is a diffeomorphism `f` of `M` with `φ⁻¹(θ_k(y)) = (f y, k (f y))`: the
image under `φ⁻¹` of the graph of `θ_k` is the graph of `k`. -/
theorem eventually_exists_symm_diagonalChart_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id, ∃ (hV : ∀ y, φ.diagonalChart k y ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ y, (φ.diagonalChart k y).proj = y ∧ (φ.symm ⟨_, hV y⟩ : M × M) = (f y, k (f y)) := by
  filter_upwards [(isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀)] with k hk
  obtain ⟨hV, hgr⟩ := φ.symm_diagonalChart_eq_graph hk
  exact ⟨hV, _, hgr⟩

/-! ### The chart on maps supported in a compact set -/

omit [CompactSpace M] in
/-- Near the identity, the maps equal to the identity outside a compact set `K` lie in the domain
of the chart: their graphs lie in `U`, since they do over `K` by compactness and lie on the
diagonal elsewhere, and the projection of the image of the graph is a map close to the identity and
equal to it outside `K`, hence a diffeomorphism. -/
private theorem eventually_mem_chartDomain_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k in 𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id, k ∈ chartDomain φ := by
  set A := {k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}
  have hgraph : ∀ᶠ k in 𝓝[A] ContMDiffMap.id, ∀ x, (x, k x) ∈ U := by
    have hc : Continuous fun k : C^∞⟮I, M; I, M⟯ ↦
        (ContMDiffMap.id.prodMk k : C^∞⟮I, M; I.prod I, M × M⟯) :=
      ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
        (continuous_const.prodMk continuous_id)
    have h := (hc.tendsto ContMDiffMap.id).eventually
      (ContMDiffMap.eventually_mapsTo hK U.isOpen fun x _ ↦ (hφ₀ x).1)
    filter_upwards [nhdsWithin_le_nhds h, eventually_mem_nhdsWithin] with k hkK hkA x
    by_cases hx : x ∈ K
    · exact hkK hx
    · rw [hkA x hx]
      exact (hφ₀ x).1
  have hproj : Tendsto (projGraph φ) (𝓝[A] ContMDiffMap.id)
      (𝓝 (Diffeomorph.refl I M ∞).toContMDiffMap) := by
    have h := ((continuousOn_projGraph φ) ContMDiffMap.id fun x ↦ (hφ₀ x).1).tendsto
    rw [projGraph_id φ hφ₀] at h
    exact h.mono_left (nhdsWithin_le_of_mem hgraph)
  have hprojK : ∀ᶠ k in 𝓝[A] ContMDiffMap.id, ∀ x ∉ K, projGraph φ k x = x := by
    filter_upwards [hgraph, eventually_mem_nhdsWithin] with k hkU hkA x hx
    exact projGraph_apply_of_apply_eq φ hφ₀ hkU (hkA x hx)
  filter_upwards [hgraph,
    eventually_mem_range_toContMDiffMap_of_tendsto (Diffeomorph.refl I M ∞) hproj hK
      (by simp) hprojK]
    with k hkU hk
  exact ⟨hkU, hk⟩

omit [CompactSpace M] in
/-- **The Weinstein chart of the diagonal is continuous on maps supported in a compact set.** Let
`φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of `M × M` to an open
neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at `x`, where `M`
need not be compact, and let `K ⊆ M` be compact. On the `C^∞` maps `M → M` equal to the identity
outside `K`, with the weak Whitney topology, the chart `k ↦ θ_k` (`Diffeomorph.diagonalChart`) is
continuous at every map close enough to the identity. -/
theorem eventually_continuousWithinAt_diagonalChart_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k in 𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id,
      ContinuousWithinAt φ.diagonalChart {k | ∀ x ∉ K, k x = x} k := by
  filter_upwards [eventually_eventually_nhdsWithin.2
    (φ.eventually_mem_chartDomain_of_isCompact hφ₀ hK), eventually_mem_nhdsWithin] with k hk hkA
  exact (φ.continuousOn_diagonalChart_of_isCompact hφ₀ hK k
    ⟨hk.self_of_nhdsWithin hkA, hkA⟩).mono_of_mem_nhdsWithin (inter_mem hk self_mem_nhdsWithin)

omit [CompactSpace M] in
/-- **The chart reads maps supported in a compact set as graphs of one-forms supported there.** Let
`K ⊆ M` be compact, where `M` need not be compact. For every map `k` equal to the identity outside
`K` and close enough to the identity, the value of `Diffeomorph.diagonalChart` at `k` lies over the
identity of `M` and in `V`, and there is a diffeomorphism `f` of `M` with
`φ⁻¹(θ_k(y)) = (f y, k (f y))`. Outside `K`, `f` is the identity and `θ_k` is the zero covector. -/
theorem eventually_exists_symm_diagonalChart_eq_graph_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k in 𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id,
      ∃ (hV : ∀ y, φ.diagonalChart k y ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ y, (φ.diagonalChart k y).proj = y ∧ (φ.symm ⟨_, hV y⟩ : M × M) = (f y, k (f y))) ∧
        ∀ y ∉ K, f y = y ∧
          φ.diagonalChart k y =
            zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y := by
  filter_upwards [φ.eventually_mem_chartDomain_of_isCompact hφ₀ hK, eventually_mem_nhdsWithin]
    with k hk hkA
  obtain ⟨hV, hgr⟩ := φ.symm_diagonalChart_eq_graph hk
  obtain ⟨hU, hθ, -⟩ := φ.diagonalChart_spec hk
  set e := (projGraph φ k).toDiffeomorph
  have hf (y : M) (hy : y ∉ K) : e.symm y = y := by
    have he : e y = y := by
      rw [ContMDiffMap.toDiffeomorph_apply hk.2, projGraph_apply_of_apply_eq φ hφ₀ hk.1 (hkA y hy)]
    exact (congrArg e.symm he).symm.trans (e.symm_apply_apply y)
  refine ⟨hV, e.symm, hgr, fun y hy ↦ ⟨hf y hy, ?_⟩⟩
  have hpt : (⟨_, hU y⟩ : U) = ⟨(y, y), (hφ₀ y).1⟩ :=
    Subtype.ext (Prod.ext (hf y hy) ((congrArg k (hf y hy)).trans (hkA y hy)))
  rw [hθ, hpt, (hφ₀ y).2]

/-- The image under `φ⁻¹`, followed by `pr : M × M → M`, of a map into `T*M` with values in `V`. -/
private def symmComp (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) : C^∞⟮I, M; I, M⟯ :=
  (symmImageMap φ pr).compOpens ContMDiffMap.id S

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem symmComp_apply (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : ∀ x, S x ∈ V) (x : M) :
    symmComp φ pr S x = pr (φ.symm ⟨S x, hS x⟩) :=
  ContMDiffMap.compOpens_apply _ _ hS x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- At a point where `S` is the zero covector, `φ⁻¹ ∘ S` followed by a map which is the identity on
the diagonal is the identity. -/
private theorem symmComp_apply_of_apply_eq_zeroSection
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : ∀ x, S x ∈ V) {x : M}
    (hx : S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    symmComp φ pr S x = x := by
  have hpt : (⟨S x, hS x⟩ : V) = φ ⟨(x, x), (hφ₀ x).1⟩ := Subtype.ext (hx.trans (hφ₀ x).2.symm)
  rw [symmComp_apply φ pr hS, hpt, φ.symm_apply_apply, hpr]

/-- **The inverse of the Weinstein chart of the diagonal.** For a map `S : M → T*M` near the zero
section, such as the graph of a small one-form, the diffeomorphism `h = f₂ ∘ f₁⁻¹` whose graph is
the image of `S` under `φ⁻¹`, where `f₁` and `f₂` are the two components of `φ⁻¹ ∘ S`. Only its
values at maps near the zero section are meaningful
(`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm`). -/
def diagonalChartSymm (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) :
    M ≃ₘ⟮I, I⟯ M :=
  ((symmComp φ ContMDiffMap.fst S).toDiffeomorph).symm.trans
    ((symmComp φ ContMDiffMap.snd S).toDiffeomorph)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse chart is `f₂ ∘ f₁⁻¹`, for the two components `f₁, f₂` of `φ⁻¹ ∘ S`. -/
private theorem diagonalChartSymm_apply
    (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) (x : M) :
    φ.diagonalChartSymm S x = (symmComp φ ContMDiffMap.snd S).toDiffeomorph
      ((symmComp φ ContMDiffMap.fst S).toDiffeomorph.symm x) :=
  rfl

/-- The maps near which `Diffeomorph.diagonalChartSymm` is defined: they have values in `V`, and
both components of their images under `φ⁻¹` are diffeomorphisms. -/
private def chartSymmDomain : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ({S | ∀ x, S x ∈ V} ∩ symmComp φ ContMDiffMap.fst ⁻¹'
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) ∩
    ({S | ∀ x, S x ∈ V} ∩ symmComp φ ContMDiffMap.snd ⁻¹'
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯))

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem continuousOn_symmComp (pr : C^∞⟮I.prod I, M × M; I, M⟯) :
    ContinuousOn (symmComp φ pr) {S | ∀ x, S x ∈ V} :=
  ContMDiffMap.continuousOn_compOpens_manifoldWeakWhitney (symmImageMap φ pr) _

private theorem isOpen_chartSymmDomain : IsOpen (chartSymmDomain φ) := by
  have hV := ContMDiffMap.isOpen_setOf_forall_mem (I := I) (M := M) (n := ∞)
    (J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) V
  exact ((continuousOn_symmComp φ _).isOpen_inter_preimage hV
    (isOpen_range_toContMDiffMap (by simp))).inter
    ((continuousOn_symmComp φ _).isOpen_inter_preimage hV (isOpen_range_toContMDiffMap (by simp)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On its domain, the inverse chart reads the image of `S` under `φ⁻¹` as the graph of a
diffeomorphism, parametrized by the first component. -/
private theorem diagonalChartSymm_spec
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : S ∈ chartSymmDomain φ)
    (x : M) : (φ.symm ⟨S x, hS.1.1 x⟩ : M × M) =
      ((symmComp φ ContMDiffMap.fst S).toDiffeomorph x,
        φ.diagonalChartSymm S ((symmComp φ ContMDiffMap.fst S).toDiffeomorph x)) := by
  rw [diagonalChartSymm_apply, symm_apply_apply,
    ContMDiffMap.toDiffeomorph_apply hS.1.2, ContMDiffMap.toDiffeomorph_apply hS.2.2,
    symmComp_apply φ _ hS.1.1, symmComp_apply φ _ hS.1.1, ContMDiffMap.fst_apply,
    ContMDiffMap.snd_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A point of `V` whose image under `φ⁻¹` is `u` is the image of `u` under `φ`. -/
private theorem eq_apply_of_symm_eq {v : CotangentBundle I M} (hv : v ∈ V) {u : M × M}
    (hu : u ∈ U) (h : (φ.symm ⟨v, hv⟩ : M × M) = u) : v = φ ⟨u, hu⟩ := by
  have h' : φ.symm ⟨v, hv⟩ = ⟨u, hu⟩ := Subtype.ext h
  rw [← h', φ.apply_symm_apply]

omit [I.Boundaryless] [CompactSpace M] in
/-- The inverse chart, read in the `C^∞` maps, is continuous on the maps of its domain equal to the
zero section outside a compact set `K`. For compact `M`, taking `K = M` gives continuity on the
whole domain. -/
private theorem continuousOn_diagonalChartSymm_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ContinuousOn (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap) (chartSymmDomain φ ∩
      {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}) := by
  have hV : chartSymmDomain φ ∩ {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x} ⊆
      {S | ∀ x, S x ∈ V} := fun _ hS ↦ hS.1.1.1
  -- The first component of `φ⁻¹ ∘ S` is a diffeomorphism equal to the identity outside `K`, so its
  -- inverse depends continuously on `S`.
  have hf := (ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact hK).comp
    ((continuousOn_symmComp φ ContMDiffMap.fst).mono hV) fun S hS ↦ ⟨hS.1.1.2, fun x hx ↦
      symmComp_apply_of_apply_eq_zeroSection φ hφ₀ _ (fun _ ↦ rfl) hS.1.1.1 (hS.2 x hx)⟩
  refine (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp_continuousOn
    (((continuousOn_symmComp φ ContMDiffMap.snd).mono hV).prodMk hf)).congr
    fun S hS ↦ ContMDiffMap.ext fun x ↦ ?_
  rw [coe_toContMDiffMap, diagonalChartSymm_apply, ContMDiffMap.toDiffeomorph_apply hS.1.2.2]
  simp only [Function.comp_apply, ContMDiffMap.comp_apply, coe_toContMDiffMap]

omit [I.Boundaryless] in
/-- The inverse chart is continuous on its domain. -/
private theorem continuousOn_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ContinuousOn φ.diagonalChartSymm (chartSymmDomain φ) :=
  isEmbedding_toContMDiffMap.isInducing.continuousOn_iff.2
    ((φ.continuousOn_diagonalChartSymm_of_isCompact hφ₀ isCompact_univ).mono fun _ hS ↦
      ⟨hS, fun x hx ↦ absurd (mem_univ x) hx⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The chart carries the zero section to the diagonal, so `φ⁻¹` followed by a map which is the
identity on the diagonal is the identity on the zero section. -/
private theorem symmComp_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x) :
    (∀ x, (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x ∈ V) ∧
      symmComp φ pr (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap =
        ContMDiffMap.id := by
  obtain ⟨hV₀, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
  have hZ (x : M) : (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x ∈ V := by
    rw [ContMDiffSection.toContMDiffMap_apply]
    exact hV₀ x
  refine ⟨hZ, ContMDiffMap.ext fun x ↦ ?_⟩
  rw [symmComp_apply φ pr hZ, ContMDiffMap.id_apply]
  refine (congrArg pr ?_).trans (hpr x)
  exact (congrArg (fun v : V ↦ (φ.symm v : M × M)) (Subtype.ext
    (ContMDiffSection.toContMDiffMap_apply _ x))).trans (hsymm₀ x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem zero_mem_chartSymmDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap ∈
      chartSymmDomain φ := by
  rw [← degreeOneEquiv_zero_toContMDiffMap]
  obtain ⟨hZ, h₁⟩ := φ.symmComp_zero hφ₀ ContMDiffMap.fst fun _ ↦ rfl
  obtain ⟨-, h₂⟩ := φ.symmComp_zero hφ₀ ContMDiffMap.snd fun _ ↦ rfl
  exact ⟨⟨hZ, by rw [mem_preimage, h₁]; exact ⟨_, toContMDiffMap_refl⟩⟩,
    ⟨hZ, by rw [mem_preimage, h₂]; exact ⟨_, toContMDiffMap_refl⟩⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse chart sends the zero section to the identity. -/
@[simp]
theorem diagonalChartSymm_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    φ.diagonalChartSymm
        (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap =
      Diffeomorph.refl I M ∞ := by
  rw [← degreeOneEquiv_zero_toContMDiffMap, diagonalChartSymm,
    (φ.symmComp_zero hφ₀ ContMDiffMap.fst fun _ ↦ rfl).2,
    (φ.symmComp_zero hφ₀ ContMDiffMap.snd fun _ ↦ rfl).2, ContMDiffMap.toDiffeomorph_id, symm_refl,
    refl_trans]

/-- **The inverse of the Weinstein chart of the diagonal is continuous near the zero section.**
Let `M` be compact and let `φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of
`M × M` to an open neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero
covector at `x`. Then `Diffeomorph.diagonalChartSymm`, from the `C^∞` maps `M → T*M` to the
diffeomorphisms of `M`, both with their weak Whitney topologies, is continuous at every map close
enough to the zero section. -/
theorem eventually_continuousAt_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ContinuousAt φ.diagonalChartSymm S := by
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀)] with S hS
  exact (φ.continuousOn_diagonalChartSymm hφ₀ S hS).continuousAt
    ((isOpen_chartSymmDomain φ).mem_nhds hS)

/-- **The inverse chart reads maps near the zero section as graphs of diffeomorphisms.** For every
map `S : M → T*M` close enough to the zero section, `S` has values in `V`, and there is a
diffeomorphism `f` of `M` with `φ⁻¹(S x) = (f x, h (f x))` for
`h = Diffeomorph.diagonalChartSymm φ S`: the image of `S` under `φ⁻¹` is the graph of `h`. -/
theorem eventually_exists_symm_eq_graph_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x)) := by
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀)] with S hS
  exact ⟨hS.1.1, _, φ.diagonalChartSymm_spec hS⟩

omit [CompactSpace M] in
/-- Near the zero section, the maps equal to the zero section outside a compact set `K` lie in the
domain of the inverse chart: they have values in `V`, since they do over `K` by compactness and lie
on the zero section elsewhere, and both components of their images under `φ⁻¹` are maps close to
the identity and equal to it outside `K`, hence diffeomorphisms. -/
private theorem eventually_mem_chartSymmDomain_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S in 𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      S ∈ chartSymmDomain φ := by
  set A := {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}
  set Z := (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
    fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap with hZ
  obtain ⟨⟨hZV, -⟩, -⟩ := φ.zero_mem_chartSymmDomain hφ₀
  have hV : ∀ᶠ S in 𝓝[A] Z, ∀ x, S x ∈ V := by
    filter_upwards [nhdsWithin_le_nhds (ContMDiffMap.eventually_mapsTo hK V.isOpen
      fun x _ ↦ hZV x), eventually_mem_nhdsWithin] with S hSK hSA x
    by_cases hx : x ∈ K
    · exact hSK hx
    · rw [hSA x hx]
      simpa only [ContMDiffSection.toContMDiffMap_zero_apply] using hZV x
  have hpr (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x) :
      ∀ᶠ S in 𝓝[A] Z,
        symmComp φ pr S ∈ range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := by
    have h0 : symmComp φ pr Z = ContMDiffMap.id := by
      rw [hZ, ← degreeOneEquiv_zero_toContMDiffMap]
      exact (φ.symmComp_zero hφ₀ pr hpr).2
    have h := ((continuousOn_symmComp φ pr) _ hZV).tendsto
    rw [h0, ← toContMDiffMap_refl] at h
    refine eventually_mem_range_toContMDiffMap_of_tendsto (Diffeomorph.refl I M ∞)
      (h.mono_left (nhdsWithin_le_of_mem hV)) hK (by simp) ?_
    filter_upwards [hV, eventually_mem_nhdsWithin] with S hSV hSA x hx
    exact symmComp_apply_of_apply_eq_zeroSection φ hφ₀ pr hpr hSV (hSA x hx)
  filter_upwards [hV, hpr ContMDiffMap.fst fun _ ↦ rfl, hpr ContMDiffMap.snd fun _ ↦ rfl]
    with S hSV h₁ h₂
  exact ⟨⟨hSV, h₁⟩, ⟨hSV, h₂⟩⟩

omit [CompactSpace M] in
/-- **The inverse of the Weinstein chart of the diagonal is continuous on maps supported in a
compact set.** Let `φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of `M × M` to
an open neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at `x`,
where `M` need not be compact, and let `K ⊆ M` be compact. On the `C^∞` maps `S : M → T*M` equal
to the zero section outside `K`, with the weak Whitney topology, the inverse chart `S ↦ h`
(`Diffeomorph.diagonalChartSymm`), read in the weak Whitney topology of the `C^∞` maps `M → M`, is
continuous at every map close enough to the zero section. -/
theorem eventually_continuousWithinAt_diagonalChartSymm_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S in 𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ContinuousWithinAt (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
        {S | ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}
        S := by
  filter_upwards [eventually_eventually_nhdsWithin.2
    (φ.eventually_mem_chartSymmDomain_of_isCompact hφ₀ hK), eventually_mem_nhdsWithin]
    with S hS hSA
  exact (φ.continuousOn_diagonalChartSymm_of_isCompact hφ₀ hK S
    ⟨hS.self_of_nhdsWithin hSA, hSA⟩).mono_of_mem_nhdsWithin (inter_mem hS self_mem_nhdsWithin)

omit [CompactSpace M] in
/-- **The inverse chart reads maps supported in a compact set as graphs of diffeomorphisms
supported there.** Let `K ⊆ M` be compact, where `M` need not be compact. For every map
`S : M → T*M` equal to the zero section outside `K` and close enough to the zero section, `S` has
values in `V`, and there is a diffeomorphism `f` of `M` with `φ⁻¹(S x) = (f x, h (f x))` for
`h = Diffeomorph.diagonalChartSymm φ S`. Outside `K`, both `f` and `h` are the identity. -/
theorem eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S in 𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
        ∀ x ∉ K, f x = x ∧ φ.diagonalChartSymm S x = x := by
  filter_upwards [φ.eventually_mem_chartSymmDomain_of_isCompact hφ₀ hK, eventually_mem_nhdsWithin]
    with S hS hSA
  set f₁ := (symmComp φ ContMDiffMap.fst S).toDiffeomorph
  have h₁ (x : M) (hx : x ∉ K) : f₁ x = x := by
    rw [ContMDiffMap.toDiffeomorph_apply hS.1.2]
    exact symmComp_apply_of_apply_eq_zeroSection φ hφ₀ _ (fun _ ↦ rfl) hS.1.1 (hSA x hx)
  refine ⟨hS.1.1, f₁, φ.diagonalChartSymm_spec hS, fun x hx ↦ ⟨h₁ x hx, ?_⟩⟩
  have hs : f₁.symm x = x := (congrArg f₁.symm (h₁ x hx)).symm.trans (f₁.symm_apply_apply x)
  rw [diagonalChartSymm_apply, hs, ContMDiffMap.toDiffeomorph_apply hS.2.2]
  exact symmComp_apply_of_apply_eq_zeroSection φ hφ₀ _ (fun _ ↦ rfl) hS.1.1 (hSA x hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On the domains of the two charts, the inverse chart recovers a map from its chart. -/
private theorem diagonalChartSymm_diagonalChart_of_mem {k : C^∞⟮I, M; I, M⟯}
    (hk : k ∈ chartDomain φ) (hS : φ.diagonalChart k ∈ chartSymmDomain φ) :
    (φ.diagonalChartSymm (φ.diagonalChart k)).toContMDiffMap = k := by
  obtain ⟨hV, hf⟩ := φ.symm_diagonalChart_eq_graph hk
  set f := ((projGraph φ k).toDiffeomorph).symm
  -- Both charts read the image under `φ⁻¹` of the same map, so they have the same graph.
  have hgraph (y : M) := (hf y).2.symm.trans (φ.diagonalChartSymm_spec hS y)
  refine ContMDiffMap.ext fun z ↦ ?_
  have h₁ := congrArg Prod.fst (hgraph (f.symm z))
  have h₂ := congrArg Prod.snd (hgraph (f.symm z))
  simp only [apply_symm_apply] at h₁ h₂
  rw [← h₁] at h₂
  rw [coe_toContMDiffMap]
  exact h₂.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On the domains of the two charts, the chart recovers a map lying over the identity of `M` from
its inverse chart. -/
private theorem diagonalChart_diagonalChartSymm_of_mem
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : S ∈ chartSymmDomain φ)
    (hh : (φ.diagonalChartSymm S).toContMDiffMap ∈ chartDomain φ) (hproj : ∀ y, (S y).proj = y) :
    φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S := by
  set h := φ.diagonalChartSymm S
  set f₁ := (symmComp φ ContMDiffMap.fst S).toDiffeomorph
  obtain ⟨hU, hθ, hD⟩ := φ.diagonalChart_spec hh
  -- `S x` is the image under `φ` of the point `(f₁ x, h (f₁ x))` of the graph of `h`.
  have hU' (x : M) : (f₁ x, h (f₁ x)) ∈ U := by
    rw [← φ.diagonalChartSymm_spec hS x]
    exact (φ.symm _).property
  have hS' (x : M) : S x = φ ⟨_, hU' x⟩ :=
    φ.eq_apply_of_symm_eq (hS.1.1 x) (hU' x) (φ.diagonalChartSymm_spec hS x)
  -- So the projection of the image of the graph of `h` inverts `f₁`.
  have hf (y : M) : ((projGraph φ h.toContMDiffMap).toDiffeomorph).symm y = f₁ y := by
    have hD' : (projGraph φ h.toContMDiffMap).toDiffeomorph (f₁ y) = y := by
      rw [hD]
      simp only [coe_toContMDiffMap]
      rw [← hS', hproj]
    rw [← symm_apply_apply ((projGraph φ h.toContMDiffMap).toDiffeomorph) (f₁ y), hD']
  refine ContMDiffMap.ext fun y ↦ ?_
  rw [hθ y, hS' y]
  simp only [coe_toContMDiffMap, hf]

/-- **The inverse chart inverts the chart near the identity.** For every diffeomorphism `k` of `M`
close enough to the identity, `Diffeomorph.diagonalChartSymm` recovers `k` from the graph
`Diffeomorph.diagonalChart φ k` of its one-form. -/
theorem eventually_diagonalChartSymm_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k : M ≃ₘ⟮I, I⟯ M in 𝓝 (Diffeomorph.refl I M ∞),
      φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k := by
  have hk := (continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)).eventually
    ((isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀))
  have hS := (continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)).eventually
    ((φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto.eventually
      ((isOpen_chartSymmDomain φ).mem_nhds (φ.diagonalChart_id hφ₀ ▸
        φ.zero_mem_chartSymmDomain hφ₀)))
  filter_upwards [hk, hS] with k hk hS
  exact toContMDiffMap_injective (φ.diagonalChartSymm_diagonalChart_of_mem hk hS)

/-- **The chart inverts the inverse chart near the zero section.** For every map `S : M → T*M`
lying over the identity of `M` and close enough to the zero section, for instance the graph of a
small one-form, the chart `Diffeomorph.diagonalChart` recovers `S` from the diffeomorphism
`Diffeomorph.diagonalChartSymm φ S`. -/
theorem eventually_diagonalChart_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      (∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S := by
  have hh : Tendsto (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
      (𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap)
      (𝓝 ContMDiffMap.id) := by
    rw [← toContMDiffMap_refl, ← φ.diagonalChartSymm_zero hφ₀]
    exact (continuous_toContMDiffMap.tendsto _).comp
      (φ.eventually_continuousAt_diagonalChartSymm hφ₀).self_of_nhds.tendsto
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀),
    hh.eventually ((isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀))] with S hS hh
    hproj
  exact φ.diagonalChart_diagonalChartSymm_of_mem hS hh hproj

omit [CompactSpace M] in
/-- **The inverse chart inverts the chart on maps supported in a compact set.** Let `K ⊆ M` be
compact, where `M` need not be compact. For every map `k : M → M` equal to the identity outside `K`
and close enough to the identity, `Diffeomorph.diagonalChartSymm` recovers `k` from
`Diffeomorph.diagonalChart φ k`; in particular `k` is a diffeomorphism. -/
theorem eventually_diagonalChartSymm_diagonalChart_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k in 𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id,
      (φ.diagonalChartSymm (φ.diagonalChart k)).toContMDiffMap = k := by
  have hθ : Tendsto φ.diagonalChart (𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id)
      (𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
        (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
          fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((φ.eventually_continuousWithinAt_diagonalChart_of_isCompact hφ₀
        hK).self_of_nhdsWithin fun _ _ ↦ rfl).tendsto
      rwa [φ.diagonalChart_id hφ₀] at h
    · exact (φ.eventually_exists_symm_diagonalChart_eq_graph_of_isCompact hφ₀ hK).mono
        fun _ ⟨_, _, _, h⟩ x hx ↦ (h x hx).2
  filter_upwards [φ.eventually_mem_chartDomain_of_isCompact hφ₀ hK,
    hθ.eventually (φ.eventually_mem_chartSymmDomain_of_isCompact hφ₀ hK)] with k hk hS
  exact φ.diagonalChartSymm_diagonalChart_of_mem hk hS

omit [CompactSpace M] in
/-- **The chart inverts the inverse chart on maps supported in a compact set.** Let `K ⊆ M` be
compact, where `M` need not be compact. For every map `S : M → T*M` lying over the identity of `M`,
equal to the zero section outside `K` and close enough to the zero section, the chart
`Diffeomorph.diagonalChart` recovers `S` from the diffeomorphism
`Diffeomorph.diagonalChartSymm φ S`. -/
theorem eventually_diagonalChart_diagonalChartSymm_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S in 𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      (∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S := by
  have hh : Tendsto (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
      (𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
        (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap)
      (𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((φ.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact hφ₀
        hK).self_of_nhdsWithin fun x _ ↦ ContMDiffSection.toContMDiffMap_zero_apply x).tendsto
      rwa [φ.diagonalChartSymm_zero hφ₀, toContMDiffMap_refl] at h
    · exact (φ.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact hφ₀ hK).mono
        fun _ ⟨_, _, _, h⟩ x hx ↦ by rw [coe_toContMDiffMap]; exact (h x hx).2
  filter_upwards [φ.eventually_mem_chartSymmDomain_of_isCompact hφ₀ hK,
    hh.eventually (φ.eventually_mem_chartDomain_of_isCompact hφ₀ hK)] with S hS hh hproj
  exact φ.diagonalChart_diagonalChartSymm_of_mem hS hh hproj

/-! ### Reading maps and one-forms through the chart -/

omit [CompactSpace M] in
/-- **The chart is the graph of a one-form on maps supported in a compact set.** Let `K ⊆ M` be
compact, where `M` need not be compact. For every map `k` equal to the identity outside `K` and
close enough to the identity, the value of `Diffeomorph.diagonalChart` at `k` is the graph of a
one-form `θ` with values in `V`, vanishing outside `K`, and there is a diffeomorphism `f` of `M`
with `φ⁻¹(θ_x) = (f x, k (f x))`: the image of the graph of `θ` under `φ⁻¹` is the graph of `k`. -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k in 𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧ (∀ x ∉ K, θ.val x = 0) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k := by
  filter_upwards [φ.eventually_exists_symm_diagonalChart_eq_graph_of_isCompact hφ₀ hK]
    with k ⟨hV, f, hf, hfK⟩
  have hU (y : M) : (f y, k (f y)) ∈ U := by
    rw [← (hf y).2]
    exact (φ.symm _).property
  obtain ⟨θ, hθV, hgraph, hθ⟩ := φ.exists_smoothForm_of_proj_eq (φ.diagonalChart k).contMDiff
    (fun y ↦ (hf y).1) hU fun y ↦ φ.eq_apply_of_symm_eq (hV y) (hU y) (hf y).2
  refine ⟨θ, hθV, f, hgraph, fun x hx ↦ ?_, ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffSection.toContMDiffMap_apply, hθ]⟩
  exact SmoothForm.degreeOneEquiv_apply_eq_zero_iff.1
    (TotalSpace.mk_injective x ((hθ x).trans (hfK x hx).2))

/-- **The chart is the graph of a one-form near the identity.** For every map `k` close enough to
the identity, the value of `Diffeomorph.diagonalChart` at `k` is the graph of a one-form `θ` with
values in `V`, and there is a diffeomorphism `f` of `M` with `φ⁻¹(θ_x) = (f x, k (f x))`: the image
of the graph of `θ` under `φ⁻¹` is the graph of `k`. -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k := by
  have h := φ.eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart_of_isCompact
    hφ₀ isCompact_univ
  simp only [mem_univ, not_true_eq_false, false_implies, implies_true, ofPred_true,
    nhdsWithin_univ, true_and] at h
  exact h

/-- **Maps near the identity are read in the Weinstein chart of the diagonal as small one-forms.**
Let `M` be a compact boundaryless manifold and let `φ : U ≃ V` be a chart from an open
neighbourhood of the diagonal of `M × M` to an open neighbourhood of the zero section of `T*M`,
sending `(x, x)` to the zero covector at `x`. Let `N` be a neighbourhood of the zero section, the
graph of the zero one-form, in the weak Whitney topology on the `C^∞` maps `M → T*M`. Then for
every `C^∞` map `k : M → M` close enough to the identity in the weak Whitney topology there are a
one-form `θ`, whose graph lies in `V` and, as a map `M → T*M`, in `N`, and a diffeomorphism `f` of
`M` such that `φ⁻¹(θ_x) = (f x, k (f x))`: the image of the graph of `θ` is the whole graph of
`k`. Each `θ` is determined by this property (`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_and_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {N : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN : N ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ k : C^∞⟮I, M; I, M⟯ in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap ∈ N := by
  have hN' := (φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto
  rw [φ.diagonalChart_id hφ₀] at hN'
  filter_upwards [φ.eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart hφ₀,
    hN' hN]
    with k ⟨θ, hV, f, hgraph, hθ⟩ hkN
  exact ⟨θ, hV, f, hgraph, hθ ▸ hkN⟩

omit [CompactSpace M] in
/-- **Graphs of one-forms near the zero section with support in a compact set are graphs of
diffeomorphisms.** Let `φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of `M × M`
to an open neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at `x`,
where `M` need not be compact. Let `K ⊆ M` be compact and let `C` be a compact set of scalars. For
every one-form `α` vanishing outside `K` whose graph `x ↦ α_x`, as a `C^∞` map `M → T*M`, is close
enough to the zero section in the weak Whitney topology, and for every `s ∈ C`, the graph of `s • α`
lies in `V`, and there are diffeomorphisms `f` and `h` of `M` such that
`φ⁻¹(s α_x) = (f x, h (f x))`: the image of the graph of `s • α` is the graph of `h`. -/
theorem eventually_forall_smul_exists_symm_section_eq_graph_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) {C : Set ℝ} (hC : IsCompact C) :
    ∀ᶠ S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∀ α : SmoothForm I M ℝ 1, (SmoothForm.degreeOneEquiv α).toContMDiffMap = S →
        (∀ x ∉ K, α.val x = 0) → ∀ s ∈ C,
        ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (s • α) x) ∈ V)
          (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) := by
  set Z :=
    (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap
  -- The property to be propagated from `S` to its multiples, for maps supported in `K`.
  let Good : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ → Prop := fun S ↦
    (∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) →
    ∃ (hS : ∀ x, S x ∈ V) (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨S x, hS x⟩ : M × M) = (f x, h (f x))
  have hgood : ∀ᶠ S in 𝓝 Z, Good S := eventually_nhdsWithin_iff.1
    ((φ.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact hφ₀ hK).mono
      fun _ ⟨hS, f, hf, _⟩ ↦ ⟨hS, f, _, hf⟩)
  -- Near `Z` the multiples by `s ∈ C` stay near `s • Z = Z`, by compactness of `C`.
  have hev : ∀ᶠ S in 𝓝 Z, ∀ s ∈ C, Good ((vectorBundleFiberSMul s).comp S) :=
    eventually_forall_vectorBundleFiberSMul_comp_mem (N := {T | Good T}) hC
      (fun s _ ↦ by rw [vectorBundleFiberSMul_comp_toContMDiffMap, smul_zero]) hgood
  filter_upwards [hev] with S hS α hα hαK s hs
  subst hα
  have hs' := hS s hs
  rw [vectorBundleFiberSMul_comp_toContMDiffMap, ← map_smul] at hs'
  obtain ⟨hS', f, h, hgr⟩ := hs' fun x hx ↦ by
    have h₀ : SmoothForm.degreeOneEquiv (s • α) x = 0 :=
      SmoothForm.degreeOneEquiv_apply_eq_zero_iff.2 (by simp [hαK x hx])
    rw [ContMDiffSection.toContMDiffMap_apply, h₀]
    rfl
  refine ⟨fun x ↦ ContMDiffSection.toContMDiffMap_apply (SmoothForm.degreeOneEquiv (s • α)) x ▸
    hS' x, f, h, fun x ↦ ?_⟩
  exact (congrArg (fun v : V ↦ (φ.symm v : M × M))
    (Subtype.ext (ContMDiffSection.toContMDiffMap_apply _ x).symm)).trans (hgr x)

/-- **Graphs of one-forms near the zero section are graphs of diffeomorphisms.** Let `M` be a
compact manifold and let `φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of
`M × M` to an open neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero
covector at `x`. Let `K` be a compact set of scalars. For every one-form `α` whose graph
`x ↦ α_x`, as a `C^∞` map `M → T*M`, is close enough to the zero section in the weak Whitney
topology, and for every `s ∈ K`, the graph of `s • α` lies in `V`, and there are diffeomorphisms
`f` and `h` of `M` such that `φ⁻¹(s α_x) = (f x, h (f x))`: the image of the graph of `s • α` is
the graph of `h`. -/
theorem eventually_forall_smul_exists_symm_section_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∀ α : SmoothForm I M ℝ 1, (SmoothForm.degreeOneEquiv α).toContMDiffMap = S → ∀ s ∈ K,
        ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (s • α) x) ∈ V)
          (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) :=
  (φ.eventually_forall_smul_exists_symm_section_eq_graph_of_isCompact hφ₀ isCompact_univ hK).mono
    fun _ hS α hα ↦ hS α hα fun x hx ↦ absurd (mem_univ x) hx

/-! ### The support-stage chart for a fixed compact support -/

section SupportStage

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **The support-stage Weinstein chart on a fixed compact support.** A diffeomorphism of `M`
fixing `Kᶜ` pointwise is read as a supported section `M → T*M`: its value is the diagonal chart
`Diffeomorph.diagonalChart` when that is supported in `K`, and the zero supported section
otherwise.
Only its values near the identity are meaningful
(`eventually_continuousAt_diagonalChartFixing`). -/
noncomputable def diagonalChartFixing (K : Set M)
    (k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K :=
  Function.extend Subtype.val id
    (fun _ ↦ ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K)
    (φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On a diffeomorphism whose diagonal chart is supported in `K`, the underlying map of the
support-stage chart is the diagonal chart. -/
@[simp]
theorem coe_diagonalChartFixing {K : Set M} {k : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (h : φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈
      ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K) :
    (φ.diagonalChartFixing K k).val =
      φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := by
  rw [diagonalChartFixing, Function.extend_val_apply h]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On a diffeomorphism whose diagonal chart is not supported in `K`, the support-stage chart is
the zero supported section. -/
@[simp]
theorem diagonalChartFixing_eq_zero {K : Set M} {k : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (h : φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∉
      ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K) :
    φ.diagonalChartFixing K k =
      ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K := by
  rw [diagonalChartFixing, Function.extend_val_apply' h]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The support-stage chart sends the identity to the zero supported section. -/
@[simp]
theorem diagonalChartFixing_one
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (K : Set M) :
    φ.diagonalChartFixing K 1 =
      ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K := by
  have h1 : ((1 : fixingSubgroup (I := I) (n := ∞) Kᶜ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
      ContMDiffMap.id := by
    rw [Subgroup.coe_one, Diffeomorph.one_def, Diffeomorph.toContMDiffMap_refl]
  have hmem : φ.diagonalChart
      ((1 : fixingSubgroup (I := I) (n := ∞) Kᶜ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈
      ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K := by
    rw [h1, φ.diagonalChart_id hφ₀, ← ContMDiffSection.coe_zeroSupportedSection]
    exact (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K).property
  apply Subtype.ext
  rw [φ.coe_diagonalChartFixing hmem, h1, φ.diagonalChart_id hφ₀,
    ContMDiffSection.coe_zeroSupportedSection]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **The inverse support-stage chart.** A supported section `S : M → T*M` is sent to
`Diffeomorph.diagonalChartSymm S` when that fixes `Kᶜ` pointwise, and to the identity otherwise.
Only its values near the zero section are meaningful
(`eventually_continuousAt_diagonalChartSymmFixing`). -/
noncomputable def diagonalChartSymmFixing (K : Set M)
    (S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ :=
  Function.extend Subtype.val id (fun _ ↦ (1 : fixingSubgroup (I := I) (n := ∞) Kᶜ))
    (φ.diagonalChartSymm S.val)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On a supported section whose inverse diagonal chart does not fix `Kᶜ`, the inverse
support-stage chart is the identity. -/
@[simp]
theorem diagonalChartSymmFixing_eq_one {K : Set M}
    (S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K)
    (h : φ.diagonalChartSymm S.val ∉ fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    φ.diagonalChartSymmFixing K S = 1 := by
  rw [diagonalChartSymmFixing, Function.extend_val_apply' h]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On a supported section whose inverse diagonal chart fixes `Kᶜ`, the underlying diffeomorphism
of the inverse support-stage chart is the inverse diagonal chart. -/
@[simp]
theorem coe_diagonalChartSymmFixing {K : Set M}
    (S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K)
    (h : φ.diagonalChartSymm S.val ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    (φ.diagonalChartSymmFixing K S : M ≃ₘ⟮I, I⟯ M) =
      φ.diagonalChartSymm S.val := by
  rw [diagonalChartSymmFixing, Function.extend_val_apply h]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse support-stage chart sends the zero supported section to the identity. -/
@[simp]
theorem diagonalChartSymmFixing_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (K : Set M) :
    φ.diagonalChartSymmFixing K
      (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K) = 1 := by
  have hzero : φ.diagonalChartSymm
      (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K).val =
      Diffeomorph.refl I M ∞ := by
    rw [ContMDiffSection.coe_zeroSupportedSection, φ.diagonalChartSymm_zero hφ₀]
  have hm : φ.diagonalChartSymm
      (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K).val ∈
      fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    rw [hzero, ← Diffeomorph.one_def]
    exact one_mem _
  apply Subtype.ext
  rw [φ.coe_diagonalChartSymmFixing (K := K) _ hm, hzero, Subgroup.coe_one, Diffeomorph.one_def]

omit [CompactSpace M] in
/-- Near the identity, the diagonal chart of a supported diffeomorphism is supported in `K`. -/
private theorem eventually_diagonalChart_mem_supportedSections
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈
        ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K := by
  refine eventually_nhds_one_fixingSubgroup_of_eventually (I := I) (n := ∞) (s := Kᶜ)
    (P := fun m ↦ φ.diagonalChart m ∈
      ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K) ?_
  filter_upwards [φ.eventually_exists_symm_diagonalChart_eq_graph_of_isCompact hφ₀ hK]
    with k hk
  obtain ⟨_, _, hgr, hsupp⟩ := hk
  rw [ContMDiffSection.mem_supportedSections]
  obtain ⟨s, hs⟩ := ContMDiffSection.mem_range_toContMDiffMap_iff.2 fun x ↦ (hgr x).1
  refine ⟨s, hs, ?_⟩
  apply (ContMDiffSection.tsupport_subset_iff hK.isClosed).2
  intro x hx
  have hval : s.toContMDiffMap x = zeroSection (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x := by
    rw [hs]
    exact (hsupp x hx).2
  rw [ContMDiffSection.toContMDiffMap_apply] at hval
  simpa only using TotalSpace.mk_inj.1 hval

omit [CompactSpace M] in
/-- **The support-stage chart agrees eventually with the diagonal chart.** Near the identity, the
diagonal chart of a supported diffeomorphism is supported, so the support-stage chart and the
diagonal chart have the same underlying map. -/
theorem eventually_coe_diagonalChartFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      (φ.diagonalChartFixing K k).val =
        φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := by
  filter_upwards [φ.eventually_diagonalChart_mem_supportedSections hφ₀ hK] with k hk
  exact φ.coe_diagonalChartFixing hk

omit [CompactSpace M] in
/-- **The support-stage chart is continuous near the identity.** For a compact `K` and a chart
from a neighbourhood of the diagonal to a neighbourhood of the zero section sending `(x, x)` to
the zero covector at `x`, the chart `k ↦ θ_k` on diffeomorphisms fixing `Kᶜ` pointwise is
continuous at every such diffeomorphism close enough to the identity, for the weak Whitney
topologies on the fixed-support subgroup and on supported sections into `T*M`. -/
theorem eventually_continuousAt_diagonalChartFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
        φ.diagonalChartFixing K k) k := by
  have hcont : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      ContinuousWithinAt φ.diagonalChart {k' : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k' x = x}
        (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap :=
    eventually_nhds_one_fixingSubgroup_of_eventually (I := I) (n := ∞) (s := Kᶜ)
      (φ.eventually_continuousWithinAt_diagonalChart_of_isCompact hφ₀ hK)
  have hsupp : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      ∀ᶠ k' : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k,
        φ.diagonalChart (k' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈
          ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
            (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K :=
    (φ.eventually_diagonalChart_mem_supportedSections hφ₀ hK).eventually_nhds
  filter_upwards [hcont, hsupp] with k hk_cont hk_supp
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have heq : (fun k' : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      (φ.diagonalChartFixing K k').val) =ᶠ[𝓝 k]
      (fun k' : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
        φ.diagonalChart (k' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) := by
    filter_upwards [hk_supp] with k' hk'
    exact φ.coe_diagonalChartFixing hk'
  have hamb : ContinuousAt (fun k' : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      φ.diagonalChart (k' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) k :=
    hk_cont.tendsto.comp (tendsto_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) (s := Kᶜ) k)
  simpa only [Function.comp_def] using hamb.congr heq.symm

omit [CompactSpace M] in
/-- The inverse chart is eventually a supported diffeomorphism on supported sections near the zero
section. -/
theorem eventually_diagonalChartSymm_mem_fixingSubgroup
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K in
      𝓝 (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K),
      φ.diagonalChartSymm S.val ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ := by
  refine ContMDiffSection.eventually_nhds_zeroSupportedSection_of_eventually (I := I) (K := K)
    (P := fun S ↦ φ.diagonalChartSymm S ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ) ?_
  filter_upwards [φ.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact hφ₀ hK]
    with S hS
  obtain ⟨_, _, _, hfix⟩ := hS
  refine mem_fixingSubgroup_of_forall fun x hx ↦ ?_
  exact (hfix x (by simpa using hx : x ∉ K)).2

omit [CompactSpace M] in
/-- **The inverse support-stage chart is continuous near the zero section.** For a compact `K`
and a chart from a neighbourhood of the diagonal to a neighbourhood of the zero section sending
`(x, x)` to the zero covector at `x`, the inverse chart `S ↦ h_S` on supported sections into
`T*M` is continuous at every supported section close enough to the zero supported section, for
the weak Whitney topologies on the fixed-support subgroup and on supported sections into `T*M`.
-/
theorem eventually_continuousAt_diagonalChartSymmFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K in
      𝓝 (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K),
      ContinuousAt (φ.diagonalChartSymmFixing K) S := by
  have hcont' : ∀ᶠ S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K in
      𝓝 (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K),
      ContinuousWithinAt (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
        {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
          ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ)
            (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x} S.val := by
    refine ContMDiffSection.eventually_nhds_zeroSupportedSection_of_eventually ?_
    exact φ.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact hφ₀ hK
  filter_upwards [hcont',
      (φ.eventually_diagonalChartSymm_mem_fixingSubgroup hφ₀ hK).eventually_nhds]
    with S hS_cont hS_fix
  rw [(isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).isInducing
    |>.continuousAt_iff]
  simp only [Function.comp_def]
  have hEq : (fun T : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K ↦
      ((φ.diagonalChartSymmFixing K T : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
        M ≃ₘ⟮I, I⟯ M).toContMDiffMap) =ᶠ[𝓝 S]
      (fun T : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K ↦
        (φ.diagonalChartSymm T.val).toContMDiffMap) := by
    filter_upwards [hS_fix] with T hT
    rw [φ.coe_diagonalChartSymmFixing (K := K) T hT]
  have hcont_at_S : ContinuousAt
      (fun T : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K ↦
        (φ.diagonalChartSymm T.val).toContMDiffMap) S :=
    hS_cont.tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨continuousAt_subtypeVal,
          .of_forall fun T x hx ↦ ContMDiffSection.supportedSection_apply_eq_zeroSection T hx⟩)
  exact hcont_at_S.congr hEq.symm

omit [CompactSpace M] in
/-- **The inverse support-stage chart recovers a supported diffeomorphism near the identity.** -/
theorem eventually_diagonalChartSymmFixing_diagonalChartFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      φ.diagonalChartSymmFixing K (φ.diagonalChartFixing K k) = k := by
  have hsymm : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      (φ.diagonalChartSymm
          (φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)).toContMDiffMap =
        (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap :=
    eventually_nhds_one_fixingSubgroup_of_eventually (I := I) (n := ∞) (s := Kᶜ)
      (φ.eventually_diagonalChartSymm_diagonalChart_of_isCompact hφ₀ hK)
  filter_upwards [hsymm, φ.eventually_coe_diagonalChartFixing hφ₀ hK] with k hk hval
  have hk' : φ.diagonalChartSymm (φ.diagonalChartFixing K k).val =
      (k : M ≃ₘ⟮I, I⟯ M) := by
    apply toContMDiffMap_injective
    simpa only [hval] using hk
  have hfix : φ.diagonalChartSymm (φ.diagonalChartFixing K k).val ∈
      fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    rw [hk']
    exact k.property
  apply Subtype.ext
  rw [φ.coe_diagonalChartSymmFixing (K := K) (φ.diagonalChartFixing K k) hfix]
  exact hk'

omit [CompactSpace M] in
/-- **The support-stage chart recovers a supported section near the zero section.** A supported
cotangent section close enough to the zero section is recovered by the chart from its inverse
chart. -/
theorem eventually_diagonalChartFixing_diagonalChartSymmFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K in
      𝓝 (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K),
      φ.diagonalChartFixing K (φ.diagonalChartSymmFixing K S) = S := by
  have hround : ∀ᶠ S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K in
      𝓝 (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K),
      φ.diagonalChart (φ.diagonalChartSymm S.val).toContMDiffMap = S.val := by
    have h : ∀ᶠ S in
        𝓝[{S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ |
          ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ)
            (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}]
        (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).toContMDiffMap,
        (∀ y, (S y).proj = y) →
          φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S := by
      exact φ.eventually_diagonalChart_diagonalChartSymm_of_isCompact hφ₀ hK
    have h' : ∀ᶠ S : ContMDiffSection.SupportedSection I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K in
        𝓝 (ContMDiffSection.zeroSupportedSection I (E →L[ℝ] ℝ) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K),
        (∀ y, (S.val y).proj = y) →
          φ.diagonalChart (φ.diagonalChartSymm S.val).toContMDiffMap = S.val :=
      ContMDiffSection.eventually_nhds_zeroSupportedSection_of_eventually h
    filter_upwards [h'] with S hS
    exact hS fun y ↦ ContMDiffSection.supportedSection_proj S y
  filter_upwards [φ.eventually_diagonalChartSymm_mem_fixingSubgroup hφ₀ hK, hround]
    with S hfix hround
  apply Subtype.ext
  have hsymm : φ.diagonalChartSymm S.val =
      (φ.diagonalChartSymmFixing K S : M ≃ₘ⟮I, I⟯ M) :=
    (φ.coe_diagonalChartSymmFixing (K := K) S hfix).symm
  have hsupp : φ.diagonalChart ((φ.diagonalChartSymmFixing K S :
        fixingSubgroup (I := I) (n := ∞) Kᶜ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈
      ContMDiffSection.supportedSections I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K := by
    rw [← hsymm, hround]
    exact S.property
  rw [φ.coe_diagonalChartFixing hsupp, ← hsymm]
  exact hround

end SupportStage

end Diffeomorph
