/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport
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
graph `{(f₁ x, h (f₁ x))}` of the diffeomorphism `h = f₂ ∘ f₁⁻¹` (`Diffeomorph.diagonalChartSymm`;
`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact` with `K = M`). The
inverse chart `S ↦ h` sends the zero section to the identity (`Diffeomorph.diagonalChartSymm_zero`)
and, read in the `C^∞` maps `M → M` with their weak Whitney topology, is continuous at every map
close enough to the zero section
(`Diffeomorph.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact` with `K = M`). The two
charts are inverse to each other near the identity and near the zero section, among the maps lying
over the identity of `M` (`Diffeomorph.eventually_diagonalChartSymm_diagonalChart_of_isCompact` and
`Diffeomorph.eventually_diagonalChart_diagonalChartSymm_of_isCompact` with `K = M`).

Both charts are built from continuous operations of the weak Whitney topologies: graphs, pairs and
composites of maps, composition with `φ` or `φ⁻¹` on maps with values in their open domains
(`ContMDiffMap.continuousOn_compOpens_manifoldWeakWhitney`), and inversion of the diffeomorphisms
equal to the identity outside a compact set `K`
(`ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact`, with `K = M`). Maps close to a
diffeomorphism of the compact manifold `M` are diffeomorphisms
(`Diffeomorph.isOpen_range_toContMDiffMap`), so the domains of the charts are open.

**Fixed compact support.** The last part of the file extends both charts to a fixed compact
support `K`: the diffeomorphisms fixing `Kᶜ` pointwise carry the weak Whitney topology of
`TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport`, and the chart and its inverse are
continuous there on their domains (`Diffeomorph.eventually_continuousAt_diagonalChartFixing`,
`Diffeomorph.eventually_continuousAt_diagonalChartSymmFixing`).

**Consequences.** For every `C^∞` map `k` close to the identity, the graph of `k` is the image of
the graph of a one-form lying in any prescribed neighbourhood of the zero section
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`). For a compact set `K`
of scalars and a one-form `α` close to zero, the image of the graph of `s α` under `φ⁻¹` is the
graph of a diffeomorphism for every `s ∈ K`
(`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`).

`TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.LocallyContractible` uses the two
charts to show that the symplectomorphisms of a symplectic manifold supported in a fixed compact set
form a strongly locally contractible group.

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

## Main results

* `Diffeomorph.eventually_continuousAt_diagonalChart`: the chart is continuous near the identity.
* `Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`: for `k` close to the
  identity in the weak Whitney topology, the graph of `k` is the image under `φ⁻¹` of the graph of
  a one-form whose graph lies in any prescribed weak Whitney neighbourhood of the zero section.
* `Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`: for a one-form `α` close to
  the zero section in the weak Whitney topology and `s` in a compact set, the image of the graph of
  `s α` under `φ⁻¹` is the graph of a diffeomorphism.
* `Diffeomorph.eventually_continuousWithinAt_diagonalChart_of_isCompact`,
  `Diffeomorph.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact`: for `M` not
  necessarily compact, the chart and its inverse are continuous on the maps supported in a compact
  set `K`, near the identity and near the zero section.
* `Diffeomorph.tendsto_diagonalChart_of_isCompact`,
  `Diffeomorph.tendsto_diagonalChartSymm_of_isCompact`: on these maps the chart tends to the zero
  section at the identity, and its inverse to the identity at the zero section.
* `Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph_of_isCompact`,
  `Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact`: there, they read
  maps as graphs of one-forms and one-forms as graphs of diffeomorphisms, all supported in `K`.
* `Diffeomorph.eventually_diagonalChartSymm_diagonalChart_of_isCompact`,
  `Diffeomorph.eventually_diagonalChart_diagonalChartSymm_of_isCompact`: there, they are inverse to
  each other.
* `Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph_of_isCompact`: for a one-form
  `α` supported in `K` and close to the zero section, and `s` in a compact set, the image of the
  graph of `s α` under `φ⁻¹` is the graph of a diffeomorphism.
* `Diffeomorph.eventually_continuousAt_diagonalChartFixing`,
  `Diffeomorph.eventually_continuousAt_diagonalChartSymmFixing`: with a fixed compact support
  `K`, the charts on diffeomorphisms fixing `Kᶜ` and on supported maps into `T*M` are continuous
  near the identity and near the zero section.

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
/-- Maps tending to the identity which are eventually equal to it outside a compact set `K` are
eventually diffeomorphisms. -/
private theorem eventually_mem_range_toContMDiffMap_of_tendsto {α : Type*} {l : Filter α}
    {F : α → C^∞⟮I, M; I, M⟯} (hF : Tendsto F l (𝓝 (Diffeomorph.refl I M ∞).toContMDiffMap))
    {K : Set M} (hK : IsCompact K) (hFK : ∀ᶠ a in l, ∀ x ∉ K, F a x = x) :
    ∀ᶠ a in l, F a ∈ range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := by
  filter_upwards [hF.eventually (eventually_exists_diffeomorph_coe_eq_of_isCompact
    (Diffeomorph.refl I M ∞) (by simp) hK), hFK] with a ha haK
  obtain ⟨f, hf⟩ := ha haK
  exact ⟨f, ContMDiffMap.ext fun x ↦ by rw [coe_toContMDiffMap, hf]⟩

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
  filter_upwards [hgraph, eventually_mem_range_toContMDiffMap_of_tendsto hproj hK hprojK]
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
(`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact`). -/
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
    refine eventually_mem_range_toContMDiffMap_of_tendsto (h.mono_left (nhdsWithin_le_of_mem hV))
      hK ?_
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

omit [CompactSpace M] in
/-- On the maps `M → M` equal to the identity outside a compact set `K`, the chart
`Diffeomorph.diagonalChart` tends to the zero section at the identity, through maps equal to the
zero section outside `K`. -/
theorem tendsto_diagonalChart_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    Tendsto φ.diagonalChart (𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id)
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

omit [CompactSpace M] in
/-- On the maps `M → T*M` equal to the zero section outside a compact set `K`, the inverse chart
`Diffeomorph.diagonalChartSymm`, read in the `C^∞` maps `M → M`, tends to the identity at the zero
section, through maps equal to the identity outside `K`. -/
theorem tendsto_diagonalChartSymm_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    Tendsto (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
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
  filter_upwards [φ.eventually_mem_chartDomain_of_isCompact hφ₀ hK,
    (φ.tendsto_diagonalChart_of_isCompact hφ₀ hK).eventually
      (φ.eventually_mem_chartSymmDomain_of_isCompact hφ₀ hK)] with k hk hS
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
  filter_upwards [φ.eventually_mem_chartSymmDomain_of_isCompact hφ₀ hK,
    (φ.tendsto_diagonalChartSymm_of_isCompact hφ₀ hK).eventually
      (φ.eventually_mem_chartDomain_of_isCompact hφ₀ hK)] with S hS hh hproj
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
/-- **Supported maps into the cotangent bundle.** The `C^∞` maps `M → T*M` equal to the zero
section outside a set `K`. For a compact `K` these are the maps with support in `K`, and a
one-form whose graph has support in `K` determines such a map
(`SmoothForm.degreeOneEquiv`). -/
def supportedCotangentMaps (K : Set M) :
    Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  {S | ∀ x ∉ K, S x =
    zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}

/-- Supported `C^∞` maps into the cotangent bundle, bundled as a subtype; a map has support in
`K` when it agrees with the zero section outside `K`
(`Diffeomorph.supportedCotangentMaps`). -/
abbrev SupportedCotangentMap (K : Set M) :=
  {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ //
    S ∈ supportedCotangentMaps (I := I) K}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Membership in `supportedCotangentMaps` is the pointwise vanishing condition off `K`. -/
@[simp]
theorem mem_supportedCotangentMaps {K : Set M}
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} :
    S ∈ supportedCotangentMaps (I := I) K ↔ ∀ x ∉ K, S x =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The zero section as a supported map into the cotangent bundle. -/
noncomputable def zeroSupportedCotangentMap (K : Set M) :
    SupportedCotangentMap (I := I) K :=
  ⟨(0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
    fun x _ ↦ ContMDiffSection.toContMDiffMap_zero_apply (I := I)
      (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x⟩

omit [CompactSpace M] in
/-- A map near a diffeomorphism which fixes `Kᶜ` pointwise and itself fixes `Kᶜ` pointwise is the
underlying map of a diffeomorphism fixing `Kᶜ` pointwise. -/
theorem eventually_exists_mem_fixingSubgroup_of_isCompact {K : Set M} (hK : IsCompact K)
    (f₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    ∀ᶠ g : C^∞⟮I, M; I, M⟯ in 𝓝 (f₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap,
      (∀ x ∉ K, g x = x) →
        ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
          (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = g := by
  filter_upwards [eventually_exists_diffeomorph_coe_eq_of_isCompact
    (f₀ : M ≃ₘ⟮I, I⟯ M) (by simp) hK] with g hg hfix
  have hfg : ∀ x ∉ K, g x = (f₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x := fun x hx ↦ by
    rw [hfix x hx]
    exact (apply_eq_of_mem_fixingSubgroup f₀.property hx).symm
  obtain ⟨f, hf⟩ := hg hfg
  have hfix' : ∀ x ∉ K, f x = x := fun x hx ↦ by
    have := congrFun hf x
    rw [hfix x hx] at this
    exact this
  refine ⟨⟨f, mem_fixingSubgroup_of_forall fun x hx ↦ hfix' x hx⟩, ?_⟩
  exact ContMDiffMap.ext fun x ↦ congrFun hf x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A `C^∞` self-map together with the assertion that it is the underlying map of a
diffeomorphism fixing `Kᶜ` pointwise; when no such diffeomorphism exists the value is the
identity. Only the region where one exists is used. -/
private noncomputable def fixingDiffeomorphOfMap (K : Set M) (y : C^∞⟮I, M; I, M⟯) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ := by
  classical
  exact if h : ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
      (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = y then
    Classical.choose h
  else 1
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem fixingDiffeomorphOfMap_toContMDiffMap {K : Set M}
    {y : C^∞⟮I, M; I, M⟯}
    (h : ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
      (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = y) :
    ((fixingDiffeomorphOfMap (I := I) K y : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
      M ≃ₘ⟮I, I⟯ M).toContMDiffMap = y := by
  rw [fixingDiffeomorphOfMap, dite_eq_left h]
  exact Classical.choose_spec h
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem continuousAt_fixingDiffeomorphOfMap {K : Set M} {Q : Type*}
    [TopologicalSpace Q] {y : Q → C^∞⟮I, M; I, M⟯} {q₀ : Q} (hy : ContinuousAt y q₀)
    (hev : ∀ᶠ q in 𝓝 q₀,
      ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
        (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = y q) :
    ContinuousAt (fun q ↦ fixingDiffeomorphOfMap (I := I) K (y q)) q₀ := by
  rw [(isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).isInducing
    |>.continuousAt_iff]
  refine hy.congr ?_
  filter_upwards [hev] with q hq
  exact (fixingDiffeomorphOfMap_toContMDiffMap hq).symm
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The image under `φ` of the graph of a map fixing `Kᶜ` pointwise also fixes `Kᶜ` pointwise,
whenever the graph lies in `U`. -/
private theorem projGraph_fixes
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : C^∞⟮I, M; I, M⟯} (hk : ∀ x, (x, k x) ∈ U) {x : M}
    (hkx : k x = x) :
    projGraph φ k x = x := by
  have hkU : ∀ y, (ContMDiffMap.id.prodMk k : C^∞⟮I, M; I.prod I, M × M⟯) y ∈ U :=
    fun y ↦ by simpa only [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply] using hk y
  rw [projGraph, ContMDiffMap.comp_apply, ContMDiffMap.compOpens_apply _ _ hkU x,
    imageMap_apply]
  simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]
  have hpt : (⟨(x, k x), hk x⟩ : U) = ⟨(x, x), (hφ₀ x).1⟩ :=
    Subtype.ext (Prod.ext rfl hkx)
  rw [hpt, (hφ₀ x).2]
  simp only [ContMDiffMap.totalSpaceProj_apply, Bundle.zeroSection_proj]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **The support-stage Weinstein chart on a fixed compact support.** A diffeomorphism of `M`
fixing `Kᶜ` pointwise is read, near the identity, as a map `M → T*M` vanishing outside `K`; its
defining formula is the diagonal chart `Diffeomorph.diagonalChart`. Only its values near the
identity are meaningful (`eventually_continuousAt_diagonalChartFixing`). -/
def diagonalChartFixing (K : Set M)
    (k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The support-stage chart evaluated at a supported diffeomorphism is the diagonal chart of its
underlying `C^∞` map. -/
@[simp]
theorem diagonalChartFixing_apply (K : Set M)
    (k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    φ.diagonalChartFixing K k =
      φ.diagonalChart (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap :=
  by simp only [diagonalChartFixing]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **The inverse support-stage chart.** A map `S : M → T*M` supported in `K` and near the zero
section is read as a diffeomorphism fixing `Kᶜ` pointwise; only its values near the zero section
are meaningful (`eventually_continuousAt_diagonalChartSymmFixing`). -/
noncomputable def diagonalChartSymmFixing (K : Set M)
    (S : SupportedCotangentMap (I := I) K) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ := by
  classical
  exact if h : φ.diagonalChartSymm S.val ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ then
    ⟨φ.diagonalChartSymm S.val, h⟩
  else 1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse support-stage chart is the inverse diagonal chart when that chart yields a
supported diffeomorphism. -/
theorem diagonalChartSymmFixing_eq_mk (K : Set M)
    (S : SupportedCotangentMap (I := I) K)
    (h : φ.diagonalChartSymm S.val ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    φ.diagonalChartSymmFixing K S = ⟨φ.diagonalChartSymm S.val, h⟩ := by
  rw [diagonalChartSymmFixing, dite_eq_left h]
omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- For a map fixing `Kᶜ` pointwise whose graph lies in `U`, nearby maps fixing `Kᶜ` pointwise
have their graphs in `U` as well. -/
private theorem eventually_forall_graph_mem_U_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {k₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk₀ : ∀ x, (x, (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x) ∈ U) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k₀,
      ∀ x, (x, (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x) ∈ U := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let F : fixingSubgroup (I := I) (n := ∞) Kᶜ →
      C^∞⟮I, M; I.prod I, M × M⟯ := fun k ↦
    ContMDiffMap.id.prodMk (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap
  have hF : Continuous F :=
    ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
      (continuous_const.prodMk
        (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).continuous)
  have hev : ∀ᶠ q : C^∞⟮I, M; I.prod I, M × M⟯ in 𝓝 (F k₀), MapsTo q K U :=
    ContMDiffMap.eventually_mapsTo hK U.isOpen fun x _ ↦ hk₀ x
  have hnear : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k₀, MapsTo (F k) K U :=
    (hF.tendsto k₀).eventually hev
  filter_upwards [hnear] with k hk x
  by_cases hx : x ∈ K
  · exact hk hx
  · have hkx : (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x = x := by
      simpa using apply_eq_of_mem_fixingSubgroup k.property (by simpa using hx : x ∈ Kᶜ)
    rw [show (x, (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x) = (x, x) from Prod.ext rfl hkx]
    exact (hφ₀ x).1

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The graph projection `projGraph φ` is continuous at a supported map whose graph lies in `U`,
without compactness of `M`. -/
private theorem continuousAt_projGraph_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {k₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk₀ : ∀ x, (x, (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x) ∈ U) :
    ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) k₀ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let F : fixingSubgroup (I := I) (n := ∞) Kᶜ →
      C^∞⟮I, M; I.prod I, M × M⟯ := fun k ↦
    ContMDiffMap.id.prodMk (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap
  have hpair : Continuous (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      ((ContMDiffMap.id : C^∞⟮I, M; I, M⟯), (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)) :=
    continuous_const.prodMk
      (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).continuous
  have hF : ContinuousAt F k₀ :=
    ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.continuousAt.comp hpair.continuousAt
  have hevU : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k₀,
      ∀ x, F k x ∈ U :=
    eventually_forall_graph_mem_U_of_isCompact φ hφ₀ hK hk₀
  have hcomp : ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      ContMDiffMap.compOpens (imageMap φ)
        (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap (F k)) k₀ :=
    ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney_of_eventually (imageMap φ)
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap hF hevU
  have hpost := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney
    (ContMDiffMap.totalSpaceProj (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
      (n := ∞))).continuousAt.comp hcomp
  exact hpost.congr (by
    filter_upwards with k
    rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The domain of the support-stage chart: supported maps whose graph lies in `U` and whose
graph projection is a diffeomorphism. -/
private def supportChartDomain (K : Set M) :
    Set (fixingSubgroup (I := I) (n := ∞) Kᶜ) :=
  {k | (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈ chartDomain φ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The graph projection of a supported map read as a diffeomorphism fixing `Kᶜ` pointwise; it
agrees with `projGraph φ` on the support-stage chart domain. -/
private noncomputable def supportChartProjection (K : Set M)
    (k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ :=
  fixingDiffeomorphOfMap (I := I) K
    (projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem supportChartProjection_toContMDiffMap
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} {k : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk : k ∈ supportChartDomain (I := I) φ K) :
    ((supportChartProjection (I := I) φ K k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
      M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
      projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := by
  have hkC : (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈ chartDomain φ := hk
  obtain ⟨f, hf⟩ := hkC.2
  have hf_fix : f ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    refine mem_fixingSubgroup_of_forall fun x hx ↦ ?_
    have hfx : f x = projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x := by
      change ((f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) x =
        projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x
      rw [hf]
    rw [hfx]
    exact projGraph_fixes φ hφ₀ hkC.1
      (by simpa using apply_eq_of_mem_fixingSubgroup k.property (by simpa using hx : x ∈ Kᶜ))
  have hex : ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
      (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
        projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap :=
    ⟨⟨f, hf_fix⟩, hf⟩
  rw [supportChartProjection]
  exact fixingDiffeomorphOfMap_toContMDiffMap hex
omit [CompactSpace M] in
/-- The graph projection of a supported map is continuous as a map into the fixed-support
diffeomorphism group at every point of the support-stage chart domain. -/
private theorem continuousAt_supportChartProjection
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {k₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk₀ : k₀ ∈ supportChartDomain (I := I) φ K) :
    ContinuousAt (supportChartProjection (I := I) φ K) k₀ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hU₀ : ∀ x, (x, (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x) ∈ U := hk₀.1
  have hproj_cont := continuousAt_projGraph_of_isCompact φ hφ₀ hK hU₀
  obtain ⟨f₀, hf₀⟩ := hk₀.2
  have hf₀_fix : f₀ ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    refine mem_fixingSubgroup_of_forall fun x hx ↦ ?_
    have hfx : f₀ x = projGraph φ (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x := by
      change ((f₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) x =
        projGraph φ (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x
      rw [hf₀]
    rw [hfx]
    exact projGraph_fixes φ hφ₀ hU₀
      (by simpa using apply_eq_of_mem_fixingSubgroup k₀.property (by simpa using hx : x ∈ Kᶜ))
  let f₀' : fixingSubgroup (I := I) (n := ∞) Kᶜ := ⟨f₀, hf₀_fix⟩
  have hcenter : projGraph φ (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
      (f₀' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := hf₀.symm
  have hprojTendsto : Tendsto (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) (𝓝 k₀)
      (𝓝 (f₀' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) :=
    hcenter ▸ hproj_cont.tendsto
  have hevU := eventually_forall_graph_mem_U_of_isCompact φ hφ₀ hK hU₀
  have hevExists := hprojTendsto.eventually
    (eventually_exists_mem_fixingSubgroup_of_isCompact (I := I) hK f₀')
  have hevGood : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k₀,
      ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
        (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
          projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := by
    filter_upwards [hevU, hevExists] with k hkU hkExists
    refine hkExists ?_
    intro x hx
    exact projGraph_fixes φ hφ₀ hkU
      (by simpa using apply_eq_of_mem_fixingSubgroup k.property (by simpa using hx : x ∈ Kᶜ))
  rw [(isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).isInducing
    |>.continuousAt_iff]
  refine hproj_cont.congr ?_
  filter_upwards [hevGood] with k hk
  change projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
    ((fixingDiffeomorphOfMap (I := I) K
      (projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) : fixingSubgroup
        (I := I) (n := ∞) Kᶜ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap
  exact (fixingDiffeomorphOfMap_toContMDiffMap hk).symm
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On the support-stage chart domain, the graph projection as a diffeomorphism is the one
obtained by reading the `C^∞` projection as a diffeomorphism. -/
private theorem supportChartProjection_eq_toDiffeomorph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} {k : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk : k ∈ supportChartDomain (I := I) φ K) :
    (supportChartProjection (I := I) φ K k : M ≃ₘ⟮I, I⟯ M) =
      (projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap).toDiffeomorph := by
  apply Diffeomorph.toContMDiffMap_injective
  rw [supportChartProjection_toContMDiffMap φ hφ₀ hk,
    ContMDiffMap.toContMDiffMap_toDiffeomorph hk.2]
omit [CompactSpace M] in
/-- Every point of the support-stage chart domain has a neighbourhood contained in it. -/
private theorem eventually_mem_supportChartDomain_of_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {k₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk₀ : k₀ ∈ supportChartDomain (I := I) φ K) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k₀,
      k ∈ supportChartDomain (I := I) φ K := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hU₀ : ∀ x, (x, (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x) ∈ U := hk₀.1
  have hproj_cont := continuousAt_projGraph_of_isCompact φ hφ₀ hK hU₀
  obtain ⟨f₀, hf₀⟩ := hk₀.2
  have hf₀_fix : f₀ ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    refine mem_fixingSubgroup_of_forall fun x hx ↦ ?_
    have hfx : f₀ x = projGraph φ (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x := by
      change ((f₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) x =
        projGraph φ (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x
      rw [hf₀]
    rw [hfx]
    exact projGraph_fixes φ hφ₀ hU₀
      (by simpa using apply_eq_of_mem_fixingSubgroup k₀.property (by simpa using hx : x ∈ Kᶜ))
  let f₀' : fixingSubgroup (I := I) (n := ∞) Kᶜ := ⟨f₀, hf₀_fix⟩
  have hcenter : projGraph φ (k₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
      (f₀' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := hf₀.symm
  have hprojTendsto : Tendsto (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) (𝓝 k₀)
      (𝓝 (f₀' : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) :=
    hcenter ▸ hproj_cont.tendsto
  have hevU := eventually_forall_graph_mem_U_of_isCompact φ hφ₀ hK hU₀
  have hevExists := hprojTendsto.eventually
    (eventually_exists_mem_fixingSubgroup_of_isCompact (I := I) hK f₀')
  filter_upwards [hevU, hevExists] with k hkU hkExists
  refine ⟨hkU, ?_⟩
  have hfix : ∀ x ∉ K, projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap x = x :=
    fun x hx ↦ projGraph_fixes φ hφ₀ hkU
      (by simpa using apply_eq_of_mem_fixingSubgroup k.property (by simpa using hx : x ∈ Kᶜ))
  obtain ⟨f, hf⟩ := hkExists hfix
  exact ⟨(f : M ≃ₘ⟮I, I⟯ M), hf⟩
omit [CompactSpace M] in
/-- The support-stage chart domain is open in the fixed-support diffeomorphism group. -/
private theorem isOpen_supportChartDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    IsOpen (supportChartDomain (I := I) φ K) :=
  isOpen_iff_mem_nhds.2 fun _ hk ↦
    eventually_mem_supportChartDomain_of_mem φ hφ₀ hK hk
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse of the graph projection on the support-stage chart domain. -/
private noncomputable def supportChartInv (K : Set M)
    (k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ :=
  (supportChartProjection (I := I) φ K k)⁻¹
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem supportChartInv_eq_symm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} {k : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk : k ∈ supportChartDomain (I := I) φ K) :
    (supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M) =
      ((projGraph φ (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap).toDiffeomorph).symm := by
  change (supportChartProjection (I := I) φ K k : M ≃ₘ⟮I, I⟯ M)⁻¹ = _
  rw [supportChartProjection_eq_toDiffeomorph φ hφ₀ hk, Diffeomorph.inv_def]
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The argument of the support-stage chart: the inverse relation of the graph projection,
paired with the map itself. -/
private noncomputable def supportChartArg (K : Set M)
    (k : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
    C^∞⟮I, M; I.prod I, M × M⟯ :=
  ((supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap).prodMk
    ((k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap.comp
      (supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)
omit [CompactSpace M] in
private theorem continuousAt_supportChartArg
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {k₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk₀ : k₀ ∈ supportChartDomain (I := I) φ K) :
    ContinuousAt (supportChartArg (I := I) φ K) k₀ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hTG : IsTopologicalGroup (fixingSubgroup (I := I) (n := ∞) Kᶜ) :=
    isTopologicalGroup_fixingSubgroup_compl (I := I) (n := ∞) hK
  have htoC : Continuous (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) :=
    (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).continuous
  have hinv_cont : ContinuousAt (supportChartInv (I := I) φ K) k₀ :=
    hTG.toContinuousInv.continuous_inv.continuousAt.comp
      (continuousAt_supportChartProjection φ hφ₀ hK hk₀)
  have hinvC : ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      (supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) k₀ :=
    htoC.continuousAt.comp hinv_cont
  have hkC : ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) k₀ := htoC.continuousAt
  have hkcomp : ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap.comp
        (supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) k₀ :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.continuousAt.comp (hkC.prodMk hinvC)
  exact ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.continuousAt.comp
    (hinvC.prodMk hkcomp)
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The support-stage chart argument takes values in `U` on the support-stage chart domain. -/
private theorem supportChartArg_mem_of_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} {k : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk : k ∈ supportChartDomain (I := I) φ K) :
    ∀ x, supportChartArg (I := I) φ K k x ∈ U := by
  intro x
  obtain ⟨hU, -, -⟩ := φ.diagonalChart_spec hk
  change ((supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M) x,
    (k : M ≃ₘ⟮I, I⟯ M).toContMDiffMap
      ((supportChartInv (I := I) φ K k : M ≃ₘ⟮I, I⟯ M) x)) ∈ U
  rw [supportChartInv_eq_symm φ hφ₀ hk]
  exact hU x
omit [CompactSpace M] in
/-- **The support-stage chart is continuous on its domain.** The fixed-support diffeomorphism
group carries `TauCeti.FixingSubgroupWeakWhitney`, and the chart takes values in the weak Whitney
topology on maps `M → T*M`. -/
private theorem continuousAt_diagonalChartFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {k₀ : fixingSubgroup (I := I) (n := ∞) Kᶜ}
    (hk₀ : k₀ ∈ supportChartDomain (I := I) φ K) :
    ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
      φ.diagonalChartFixing K k) k₀ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hargC := continuousAt_supportChartArg φ hφ₀ hK hk₀
  have hevArg : ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 k₀,
      ∀ x, supportChartArg (I := I) φ K k x ∈ U := by
    filter_upwards [(isOpen_supportChartDomain φ hφ₀ hK).mem_nhds hk₀] with k hk
    exact supportChartArg_mem_of_mem φ hφ₀ hk
  have hcompOpen := ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney_of_eventually
    (imageMap φ) (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap hargC hevArg
  refine hcompOpen.congr ?_
  filter_upwards [(isOpen_supportChartDomain φ hφ₀ hK).mem_nhds hk₀] with k hk
  rw [diagonalChartFixing_apply, Diffeomorph.diagonalChart]
  simp only [supportChartArg, supportChartInv_eq_symm φ hφ₀ hk]
omit [CompactSpace M] in
/-- **The support-stage chart is continuous near the identity.** For a compact `K` and a chart
from a neighbourhood of the diagonal to a neighbourhood of the zero section, the chart
`k ↦ θ_k` on diffeomorphisms fixing `Kᶜ` pointwise is continuous at every such diffeomorphism
close enough to the identity, for the weak Whitney topologies on the fixed-support subgroup and
on maps into `T*M`. -/
theorem eventually_continuousAt_diagonalChartFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ k : fixingSubgroup (I := I) (n := ∞) Kᶜ in 𝓝 1,
      ContinuousAt (fun k : fixingSubgroup (I := I) (n := ∞) Kᶜ ↦
        φ.diagonalChartFixing K k) k := by
  have h1map : ((1 : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
      M ≃ₘ⟮I, I⟯ M).toContMDiffMap = ContMDiffMap.id := by
    change (1 : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = ContMDiffMap.id
    rw [Diffeomorph.one_def, Diffeomorph.toContMDiffMap_refl]
  have hid : (1 : fixingSubgroup (I := I) (n := ∞) Kᶜ) ∈
      supportChartDomain (I := I) φ K := by
    change ((1 : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
      M ≃ₘ⟮I, I⟯ M).toContMDiffMap ∈ chartDomain φ
    rw [h1map]
    exact id_mem_chartDomain φ hφ₀
  filter_upwards [(isOpen_supportChartDomain φ hφ₀ hK).mem_nhds hid] with k hk
  exact φ.continuousAt_diagonalChartFixing hφ₀ hK hk
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The zero section, as a supported map into the cotangent bundle, takes values in `V`. -/
private theorem zeroSupportedCotangentMap_mem_V
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (x : M) :
    (zeroSupportedCotangentMap (I := I) K).val x ∈ V := by
  obtain ⟨hV₀, -⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
  have hEq : (zeroSupportedCotangentMap (I := I) K).val =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
    degreeOneEquiv_zero_toContMDiffMap.symm
  rw [hEq, ContMDiffSection.toContMDiffMap_apply]
  exact hV₀ x
omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Every supported map near a supported map taking values in `V` takes values in `V`. -/
private theorem eventually_forall_mem_V_of_isCompact
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : ∀ x, S₀.val x ∈ V) :
    ∀ᶠ S : SupportedCotangentMap (I := I) K in 𝓝 S₀,
      ∀ x, S.val x ∈ V := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hval : Continuous (fun S : {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      CotangentBundle I M⟯ // S ∈ supportedCotangentMaps (I := I) K} ↦ S.val) :=
    continuous_subtypeVal
  have hmapsto : MapsTo S₀.val K V := fun x _ ↦ hS₀ x
  have hnear : ∀ᶠ S : SupportedCotangentMap (I := I) K in 𝓝 S₀,
      MapsTo S.val K V :=
    hval.continuousAt.tendsto.eventually
      (ContMDiffMap.eventually_mapsTo hK V.isOpen hmapsto)
  filter_upwards [hnear] with S hS x
  by_cases hx : x ∈ K
  · exact hS hx
  · have hzero : (zeroSupportedCotangentMap (I := I) K).val x =
        zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x :=
      ContMDiffSection.toContMDiffMap_zero_apply (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    rw [S.property x hx, ← hzero]
    exact zeroSupportedCotangentMap_mem_V φ hφ₀ x
omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Composition with `pr` on the open set `V` is continuous at a supported map with values in
`V`. -/
private theorem continuousAt_symmComp_of_supported
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : ∀ x, S₀.val x ∈ V) :
    ContinuousAt (fun S : SupportedCotangentMap (I := I) K ↦ symmComp φ pr S.val) S₀ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hScont : ContinuousAt (fun S : {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      CotangentBundle I M⟯ // S ∈ supportedCotangentMaps (I := I) K} ↦ S.val) S₀ :=
    continuous_subtypeVal.continuousAt
  have hcomp := ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney_of_eventually
    (symmImageMap φ pr) ContMDiffMap.id hScont
    (eventually_forall_mem_V_of_isCompact φ hφ₀ hK hS₀)
  simpa only [symmComp] using hcomp
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem symmComp_zeroSupported
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x) :
    symmComp φ pr (zeroSupportedCotangentMap (I := I) K).val = ContMDiffMap.id := by
  have hEq : (zeroSupportedCotangentMap (I := I) K).val =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
    degreeOneEquiv_zero_toContMDiffMap.symm
  rw [hEq]
  exact (φ.symmComp_zero hφ₀ pr hpr).2
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem symmComp_zero_mem_range
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x) :
    symmComp φ pr (zeroSupportedCotangentMap (I := I) K).val ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := by
  refine ⟨Diffeomorph.refl I M ∞, ?_⟩
  rw [symmComp_zeroSupported φ hφ₀ pr hpr]
  exact Diffeomorph.toContMDiffMap_refl
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A supported map into the cotangent bundle agrees with the zero section off its support, where
the composition `pr ∘ φ⁻¹` fixes the diagonal. -/
private theorem symmComp_apply_eq_self_of_supported
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} {pr : C^∞⟮I.prod I, M × M; I, M⟯} (hpr : ∀ x, pr (x, x) = x)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hS : S ∈ supportedCotangentMaps (I := I) K)
    (hV : ∀ y, S y ∈ V) {x : M} (hx : x ∉ K) :
    symmComp φ pr S x = x := by
  have hdeg : (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x := by
    rw [degreeOneEquiv_zero_toContMDiffMap,
      ContMDiffSection.toContMDiffMap_zero_apply]
  have hSx : S x = (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x :=
    (hS x hx).trans hdeg.symm
  rw [symmComp_apply φ pr hV]
  obtain ⟨hV₀, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
  have hV₀' : (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x ∈ V := by
    rw [ContMDiffSection.toContMDiffMap_apply]
    exact hV₀ x
  have hpt : (⟨S x, hV x⟩ : V) =
      ⟨(SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x, hV₀'⟩ :=
    Subtype.ext hSx
  have hs : (⟨(SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x, hV₀'⟩ :
      V) = ⟨TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1) x), hV₀ x⟩ :=
    Subtype.ext (ContMDiffSection.toContMDiffMap_apply _ x)
  rw [hpt, hs, hsymm₀ x]
  exact hpr x
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A supported map whose image under `φ⁻¹` is a diffeomorphism one-form yields a diffeomorphism
fixing `Kᶜ` pointwise. -/
private theorem exists_mem_fixingSubgroup_of_symmComp_range
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hS : S ∈ supportedCotangentMaps (I := I) K) (hV : ∀ y, S y ∈ V)
    (hRange : symmComp φ pr S ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) :
    ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
      (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = symmComp φ pr S := by
  obtain ⟨f, hf⟩ := hRange
  have hfix : f ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    refine mem_fixingSubgroup_of_forall fun x hx ↦ ?_
    have hfx : f x = symmComp φ pr S x := by
      change f.toContMDiffMap x = symmComp φ pr S x
      rw [hf]
    rw [hfx]
    exact symmComp_apply_eq_self_of_supported φ hφ₀ hpr hS hV hx
  exact ⟨⟨f, hfix⟩, hf⟩
omit [CompactSpace M] in
/-- Near a supported map in the inverse chart domain, the components of the image under `φ⁻¹`
are diffeomorphisms fixing `Kᶜ` pointwise. -/
private theorem eventually_exists_fixing_symmComp
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    (hpr : ∀ x, pr (x, x) = x)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hV₀ : ∀ x, S₀.val x ∈ V)
    (hRange₀ : symmComp φ pr S₀.val ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) :
    ∀ᶠ S : SupportedCotangentMap (I := I) K in 𝓝 S₀,
      ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
        (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = symmComp φ pr S.val := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  obtain ⟨f₀, hf₀⟩ :=
    exists_mem_fixingSubgroup_of_symmComp_range φ hφ₀ pr hpr S₀.property hV₀ hRange₀
  have hcont := continuousAt_symmComp_of_supported φ hφ₀ hK pr hV₀
  have hcenter : symmComp φ pr S₀.val = (f₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap := hf₀.symm
  have hTend : Tendsto (fun S : {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      CotangentBundle I M⟯ // S ∈ supportedCotangentMaps (I := I) K} ↦ symmComp φ pr S.val)
      (𝓝 S₀) (𝓝 (f₀ : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) :=
    hcenter ▸ hcont.tendsto
  have hevExists := hTend.eventually
    (eventually_exists_mem_fixingSubgroup_of_isCompact (I := I) hK f₀)
  filter_upwards [hevExists, eventually_forall_mem_V_of_isCompact φ hφ₀ hK hV₀] with S hS hV
  refine hS fun x hx ↦ ?_
  exact symmComp_apply_eq_self_of_supported φ hφ₀ hpr S.property hV hx

omit [CompactSpace M] in
/-- The first component of the image of a supported map under `φ⁻¹`, read as a diffeomorphism
fixing `Kᶜ` pointwise. -/
private noncomputable def supportChartFst
    (K : Set M) (S : SupportedCotangentMap (I := I) K) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ :=
  fixingDiffeomorphOfMap (I := I) K (symmComp φ ContMDiffMap.fst S.val)

omit [CompactSpace M] in
/-- The second component of the image of a supported map under `φ⁻¹`, read as a diffeomorphism
fixing `Kᶜ` pointwise. -/
private noncomputable def supportChartSnd
    (K : Set M) (S : SupportedCotangentMap (I := I) K) :
    fixingSubgroup (I := I) (n := ∞) Kᶜ :=
  fixingDiffeomorphOfMap (I := I) K (symmComp φ ContMDiffMap.snd S.val)
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem supportChartFst_toContMDiffMap (K : Set M)
    (S : SupportedCotangentMap (I := I) K)
    (h : ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
      (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = symmComp φ ContMDiffMap.fst S.val) :
    ((supportChartFst (I := I) φ K S : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
      M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
      symmComp φ ContMDiffMap.fst S.val := by
  change ((fixingDiffeomorphOfMap (I := I) K
    (symmComp φ ContMDiffMap.fst S.val) : fixingSubgroup
      (I := I) (n := ∞) Kᶜ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = _
  exact fixingDiffeomorphOfMap_toContMDiffMap h
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem supportChartSnd_toContMDiffMap (K : Set M)
    (S : SupportedCotangentMap (I := I) K)
    (h : ∃ f : fixingSubgroup (I := I) (n := ∞) Kᶜ,
      (f : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = symmComp φ ContMDiffMap.snd S.val) :
    ((supportChartSnd (I := I) φ K S : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
      M ≃ₘ⟮I, I⟯ M).toContMDiffMap =
      symmComp φ ContMDiffMap.snd S.val := by
  change ((fixingDiffeomorphOfMap (I := I) K
    (symmComp φ ContMDiffMap.snd S.val) : fixingSubgroup
      (I := I) (n := ∞) Kᶜ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap = _
  exact fixingDiffeomorphOfMap_toContMDiffMap h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The domain of the inverse support-stage chart: supported maps whose image under `φ⁻¹` has
both components diffeomorphisms. -/
private def supportChartSymmDomain (K : Set M) :
    Set (SupportedCotangentMap (I := I) K) :=
  {S | S.val ∈ chartSymmDomain φ}
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The zero section lies in the inverse support-stage chart domain. -/
private theorem zero_mem_supportChartSymmDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} :
    zeroSupportedCotangentMap (I := I) K ∈ supportChartSymmDomain (I := I) φ K :=
  ⟨⟨zeroSupportedCotangentMap_mem_V φ hφ₀,
      symmComp_zero_mem_range φ hφ₀ ContMDiffMap.fst fun _ ↦ rfl⟩,
    ⟨zeroSupportedCotangentMap_mem_V φ hφ₀,
      symmComp_zero_mem_range φ hφ₀ ContMDiffMap.snd fun _ ↦ rfl⟩⟩
omit [CompactSpace M] in
/-- Every point of the inverse support-stage chart domain has a neighbourhood contained in it. -/
private theorem eventually_mem_supportChartSymmDomain_of_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : S₀ ∈ supportChartSymmDomain (I := I) φ K) :
    ∀ᶠ S : SupportedCotangentMap (I := I) K in 𝓝 S₀,
      S ∈ supportChartSymmDomain (I := I) φ K := by
  have hV₀ : ∀ x, S₀.val x ∈ V := hS₀.1.1
  have hRFst₀ : symmComp φ ContMDiffMap.fst S₀.val ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := hS₀.1.2
  have hRSnd₀ : symmComp φ ContMDiffMap.snd S₀.val ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := hS₀.2.2
  filter_upwards [eventually_forall_mem_V_of_isCompact φ hφ₀ hK hV₀,
    eventually_exists_fixing_symmComp φ hφ₀ hK ContMDiffMap.fst (fun _ ↦ rfl) hV₀ hRFst₀,
    eventually_exists_fixing_symmComp φ hφ₀ hK ContMDiffMap.snd (fun _ ↦ rfl) hV₀ hRSnd₀]
    with S hV hExFst hExSnd
  refine ⟨⟨hV, ?_⟩, ⟨hV, ?_⟩⟩
  · obtain ⟨f, hf⟩ := hExFst
    exact ⟨(f : M ≃ₘ⟮I, I⟯ M), hf⟩
  · obtain ⟨f, hf⟩ := hExSnd
    exact ⟨(f : M ≃ₘ⟮I, I⟯ M), hf⟩
omit [CompactSpace M] in
/-- The inverse support-stage chart domain is open. -/
private theorem isOpen_supportChartSymmDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    IsOpen (supportChartSymmDomain (I := I) φ K) :=
  isOpen_iff_mem_nhds.2 fun _ hS ↦
    eventually_mem_supportChartSymmDomain_of_mem φ hφ₀ hK hS
omit [CompactSpace M] in
/-- The first inverse support-chart component is continuous at every supported map in the inverse
chart domain. -/
private theorem continuousAt_supportChartFst
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : S₀ ∈ supportChartSymmDomain (I := I) φ K) :
    ContinuousAt (supportChartFst (I := I) φ K) S₀ :=
  continuousAt_fixingDiffeomorphOfMap
    (continuousAt_symmComp_of_supported φ hφ₀ hK ContMDiffMap.fst hS₀.1.1)
    (eventually_exists_fixing_symmComp φ hφ₀ hK ContMDiffMap.fst (fun _ ↦ rfl) hS₀.1.1 hS₀.1.2)
omit [CompactSpace M] in
/-- The second inverse support-chart component is continuous at every supported map in the inverse
chart domain. -/
private theorem continuousAt_supportChartSnd
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : S₀ ∈ supportChartSymmDomain (I := I) φ K) :
    ContinuousAt (supportChartSnd (I := I) φ K) S₀ :=
  continuousAt_fixingDiffeomorphOfMap
    (continuousAt_symmComp_of_supported φ hφ₀ hK ContMDiffMap.snd hS₀.2.1)
    (eventually_exists_fixing_symmComp φ hφ₀ hK ContMDiffMap.snd (fun _ ↦ rfl) hS₀.2.1 hS₀.2.2)
omit [CompactSpace M] in
/-- Near a point of the inverse support-stage chart domain, the inverse chart is the group product
of the second component with the inverse of the first. -/
private theorem eventually_diagonalChartSymmFixing_eq_mul
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : S₀ ∈ supportChartSymmDomain (I := I) φ K) :
    ∀ᶠ S : SupportedCotangentMap (I := I) K in 𝓝 S₀,
      φ.diagonalChartSymmFixing K S =
        supportChartSnd (I := I) φ K S * (supportChartFst (I := I) φ K S)⁻¹ := by
  have hV₀ : ∀ x, S₀.val x ∈ V := hS₀.1.1
  have hRFst₀ := hS₀.1.2
  have hRSnd₀ := hS₀.2.2
  filter_upwards [eventually_exists_fixing_symmComp φ hφ₀ hK ContMDiffMap.fst (fun _ ↦ rfl)
      hV₀ hRFst₀,
    eventually_exists_fixing_symmComp φ hφ₀ hK ContMDiffMap.snd (fun _ ↦ rfl) hV₀ hRSnd₀]
    with S hExFst hExSnd
  have hfstC := supportChartFst_toContMDiffMap (I := I) φ K S hExFst
  have hsndC := supportChartSnd_toContMDiffMap (I := I) φ K S hExSnd
  have hrangeFst : symmComp φ ContMDiffMap.fst S.val ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) :=
    ⟨(supportChartFst (I := I) φ K S : M ≃ₘ⟮I, I⟯ M), hfstC⟩
  have hrangeSnd : symmComp φ ContMDiffMap.snd S.val ∈
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) :=
    ⟨(supportChartSnd (I := I) φ K S : M ≃ₘ⟮I, I⟯ M), hsndC⟩
  have hfstD : (symmComp φ ContMDiffMap.fst S.val).toDiffeomorph =
      (supportChartFst (I := I) φ K S : M ≃ₘ⟮I, I⟯ M) := by
    apply Diffeomorph.toContMDiffMap_injective
    rw [ContMDiffMap.toContMDiffMap_toDiffeomorph hrangeFst, hfstC]
  have hsndD : (symmComp φ ContMDiffMap.snd S.val).toDiffeomorph =
      (supportChartSnd (I := I) φ K S : M ≃ₘ⟮I, I⟯ M) := by
    apply Diffeomorph.toContMDiffMap_injective
    rw [ContMDiffMap.toContMDiffMap_toDiffeomorph hrangeSnd, hsndC]
  have hprod_eq : φ.diagonalChartSymm S.val =
      (supportChartSnd (I := I) φ K S : M ≃ₘ⟮I, I⟯ M) *
        ((supportChartFst (I := I) φ K S : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
          M ≃ₘ⟮I, I⟯ M)⁻¹ := by
    rw [diagonalChartSymm, hfstD, hsndD, Diffeomorph.inv_def, Diffeomorph.mul_def]
  have hmem : φ.diagonalChartSymm S.val ∈ fixingSubgroup (I := I) (n := ∞) Kᶜ := by
    rw [hprod_eq]
    exact (supportChartSnd (I := I) φ K S *
      (supportChartFst (I := I) φ K S)⁻¹ : fixingSubgroup (I := I) (n := ∞) Kᶜ).property
  rw [diagonalChartSymmFixing_eq_mk φ K S hmem]
  apply Subtype.ext
  change φ.diagonalChartSymm S.val =
    ((supportChartSnd (I := I) φ K S *
      (supportChartFst (I := I) φ K S)⁻¹ : fixingSubgroup (I := I) (n := ∞) Kᶜ) :
        M ≃ₘ⟮I, I⟯ M)
  rw [hprod_eq]
  rfl
omit [CompactSpace M] in
/-- **The inverse support-stage chart is continuous on its domain.** -/
private theorem continuousAt_diagonalChartSymmFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K)
    {S₀ : SupportedCotangentMap (I := I) K}
    (hS₀ : S₀ ∈ supportChartSymmDomain (I := I) φ K) :
    ContinuousAt (φ.diagonalChartSymmFixing K) S₀ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hTG : IsTopologicalGroup (fixingSubgroup (I := I) (n := ∞) Kᶜ) :=
    isTopologicalGroup_fixingSubgroup_compl (I := I) (n := ∞) hK
  have hfst := continuousAt_supportChartFst φ hφ₀ hK hS₀
  have hsnd := continuousAt_supportChartSnd φ hφ₀ hK hS₀
  have hfstInv : ContinuousAt (fun S : {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      CotangentBundle I M⟯ // S ∈ supportedCotangentMaps (I := I) K} ↦
      (supportChartFst (I := I) φ K S)⁻¹) S₀ :=
    hTG.toContinuousInv.continuous_inv.continuousAt.comp hfst
  have hmul : ContinuousAt (fun S : {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      CotangentBundle I M⟯ // S ∈ supportedCotangentMaps (I := I) K} ↦
      supportChartSnd (I := I) φ K S * (supportChartFst (I := I) φ K S)⁻¹) S₀ :=
    hTG.toContinuousMul.continuous_mul.continuousAt.comp (hsnd.prodMk hfstInv)
  refine hmul.congr ?_
  filter_upwards [eventually_diagonalChartSymmFixing_eq_mul φ hφ₀ hK hS₀] with S hS
  exact hS.symm
omit [CompactSpace M] in
/-- **The inverse support-stage chart is continuous near the zero section.** -/
theorem eventually_continuousAt_diagonalChartSymmFixing
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ S : SupportedCotangentMap (I := I) K in 𝓝 (zeroSupportedCotangentMap (I := I) K),
      ContinuousAt (φ.diagonalChartSymmFixing K) S := by
  filter_upwards [(isOpen_supportChartSymmDomain φ hφ₀ hK).mem_nhds
    (zero_mem_supportChartSymmDomain φ hφ₀)] with S hS
  exact continuousAt_diagonalChartSymmFixing φ hφ₀ hK hS

end SupportStage

end Diffeomorph
