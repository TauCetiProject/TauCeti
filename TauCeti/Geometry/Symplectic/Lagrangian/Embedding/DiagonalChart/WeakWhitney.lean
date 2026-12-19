/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Diffeomorphism.Open
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.LocallyContractible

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
(`ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney`), and inversion of diffeomorphisms
(`Diffeomorph.continuous_symm`). Maps close to a diffeomorphism of the compact manifold `M` are
diffeomorphisms (`Diffeomorph.isOpen_range_toContMDiffMap`), and the diffeomorphisms carry the
topology induced from the maps, so a map near a diffeomorphism is read continuously as one.

**Consequences.** For every `C^∞` map `k` close to the identity, the graph of `k` is the image of
the graph of a one-form lying in any prescribed neighbourhood of the zero section
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`). For a compact set `K`
of scalars and a one-form `α` close to zero, the image of the graph of `s α` under `φ⁻¹` is the
graph of a diffeomorphism for every `s ∈ K`
(`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`).

**Local contractibility.** Let `φ` pull `ω` back to `pr₂^* σ - pr₁^* σ`. A diffeomorphism `g` near
the identity preserving `σ` is read as a closed one-form `θ_g`. The multiples `t θ_g`, `t ∈ [0, 1]`,
are closed, so their inverse charts preserve `σ`, and `t ↦ Diffeomorph.diagonalChartSymm φ (t θ_g)`
joins the identity to `g`, continuously in `(t, g)`. Choosing the neighbourhood of the identity so
that these paths stay in it, every neighbourhood of the identity in the group of diffeomorphisms
preserving `σ` contains a contractible one
(`Diffeomorph.exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer`). By translation, the
symplectomorphism group `Symp(M, σ)` of a compact symplectic manifold is strongly locally
contractible
(`TauCeti.SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_diffeomorphStabilizer`), and
in particular locally path-connected.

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
* `TauCeti.SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_diffeomorphStabilizer`: the
  symplectomorphism group of a compact symplectic manifold is strongly locally contractible.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (the weak topology).
* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346 (local contractibility of the symplectomorphism group through the chart of the
  diagonal).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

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

open Classical in
/-- A `C^∞` self-map of `M` read as a diffeomorphism when it is one, and the identity otherwise. -/
private def liftDiffeomorph (g : C^∞⟮I, M; I, M⟯) : M ≃ₘ⟮I, I⟯ M :=
  if h : g ∈ range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) then h.choose
  else Diffeomorph.refl I M ∞

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem toContMDiffMap_liftDiffeomorph {g : C^∞⟮I, M; I, M⟯}
    (hg : g ∈ range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) :
    (liftDiffeomorph g).toContMDiffMap = g := by
  rw [liftDiffeomorph, dite_eq_left hg]
  exact hg.choose_spec

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem continuousOn_liftDiffeomorph :
    ContinuousOn (liftDiffeomorph (I := I) (M := M))
      (range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) :=
  isEmbedding_toContMDiffMap.isInducing.continuousOn_iff.2
    (continuousOn_id.congr fun _ hg ↦ toContMDiffMap_liftDiffeomorph hg)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem liftDiffeomorph_apply {g : C^∞⟮I, M; I, M⟯}
    (hg : g ∈ range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) (x : M) :
    liftDiffeomorph g x = g x := by
  rw [← coe_toContMDiffMap, toContMDiffMap_liftDiffeomorph hg]

/-- The bundle projection `T*M → M`, as a `C^∞` map. -/
private def projMap : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M; I, M⟯ :=
  ⟨TotalSpace.proj, Bundle.contMDiff_proj _⟩

/-- The projection to `M` of the image under `φ` of the graph `x ↦ (x, k x)` of `k`. -/
private def projGraph (k : C^∞⟮I, M; I, M⟯) : C^∞⟮I, M; I, M⟯ :=
  projMap.comp ((imageMap φ).compOpens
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
    ((liftDiffeomorph (projGraph φ k)).symm.toContMDiffMap.prodMk
      (k.comp (liftDiffeomorph (projGraph φ k)).symm.toContMDiffMap))

/-- The maps near which `Diffeomorph.diagonalChart` is defined: their graphs lie in `U`, and the
projection of the image of the graph under `φ` is a diffeomorphism. -/
private def chartDomain : Set C^∞⟮I, M; I, M⟯ :=
  {k | ∀ x, (x, k x) ∈ U} ∩
    projGraph φ ⁻¹' range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)

omit [I.Boundaryless] [T2Space M] in
private theorem continuousOn_projGraph : ContinuousOn (projGraph φ) {k | ∀ x, (x, k x) ∈ U} :=
  fun k hk ↦ ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney projMap).continuousAt.comp
    ((ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney (imageMap φ) _
      (f := ContMDiffMap.id.prodMk k) hk).comp
      (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
        (continuous_const.prodMk continuous_id)).continuousAt)).continuousWithinAt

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
    ∃ (hU : ∀ y, ((liftDiffeomorph (projGraph φ k)).symm y,
        k ((liftDiffeomorph (projGraph φ k)).symm y)) ∈ U),
      (∀ y, φ.diagonalChart k y = φ ⟨_, hU y⟩) ∧
      ∀ x, liftDiffeomorph (projGraph φ k) x = (φ ⟨(x, k x), hk.1 x⟩ : CotangentBundle I M).proj :=
  by
  have hU (y : M) : ((liftDiffeomorph (projGraph φ k)).symm y,
      k ((liftDiffeomorph (projGraph φ k)).symm y)) ∈ U := hk.1 _
  refine ⟨hU, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [diagonalChart, ContMDiffMap.compOpens_apply _ _ fun y ↦ hU y, imageMap_apply]
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply, coe_toContMDiffMap]
  · rw [← coe_toContMDiffMap, toContMDiffMap_liftDiffeomorph hk.2, projGraph,
      ContMDiffMap.comp_apply, ContMDiffMap.compOpens_apply _ _ fun x ↦ hk.1 x, imageMap_apply]
    simp only [projMap, ContMDiffMap.coeFn_mk, ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

omit [I.Boundaryless] in
/-- The chart is continuous on its domain. -/
private theorem continuousOn_diagonalChart : ContinuousOn φ.diagonalChart (chartDomain φ) := by
  -- The inverse `f` of the projection of the image of the graph depends continuously on `k`.
  have hf : ContinuousOn (fun k ↦ (liftDiffeomorph (projGraph φ k)).symm.toContMDiffMap)
      (chartDomain φ) :=
    (continuous_toContMDiffMap.comp continuous_symm).comp_continuousOn
      (continuousOn_liftDiffeomorph.comp ((continuousOn_projGraph φ).mono fun _ hk ↦ hk.1)
        fun _ hk ↦ hk.2)
  have hF : ContinuousOn (fun k ↦ (liftDiffeomorph (projGraph φ k)).symm.toContMDiffMap.prodMk
      (k.comp (liftDiffeomorph (projGraph φ k)).symm.toContMDiffMap)) (chartDomain φ) :=
    ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp_continuousOn (hf.prodMk
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp_continuousOn
        (continuousOn_id.prodMk hf)))
  intro k hk
  obtain ⟨hU, -, -⟩ := φ.diagonalChart_spec hk
  exact (ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney (imageMap φ) _ fun y ↦ by
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply]
    exact hU y).comp_continuousWithinAt (hF k hk)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem projGraph_id
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    projGraph φ ContMDiffMap.id = ContMDiffMap.id :=
  ContMDiffMap.ext fun x ↦ by
    rw [projGraph, ContMDiffMap.comp_apply, compOpens_imageMap_diagonal φ hφ₀, map_zero,
      ContMDiffSection.toContMDiffMap_zero_apply]
    simp only [projMap, ContMDiffMap.coeFn_mk, zeroSection_proj, ContMDiffMap.id_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem liftDiffeomorph_id : liftDiffeomorph (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) =
    Diffeomorph.refl I M ∞ :=
  toContMDiffMap_injective (toContMDiffMap_liftDiffeomorph ⟨_, toContMDiffMap_refl⟩)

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
theorem diagonalChart_id
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    φ.diagonalChart ContMDiffMap.id =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap := by
  rw [← compOpens_imageMap_diagonal φ hφ₀, diagonalChart, projGraph_id φ hφ₀, liftDiffeomorph_id,
    symm_refl, toContMDiffMap_refl]
  rfl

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
  exact (φ.continuousOn_diagonalChart k hk).continuousAt ((isOpen_chartDomain φ).mem_nhds hk)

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
  obtain ⟨hU, hθ, hproj⟩ := φ.diagonalChart_spec hk
  refine ⟨fun y ↦ hθ y ▸ (φ _).property, (liftDiffeomorph (projGraph φ k)).symm, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [hθ, ← hproj, apply_symm_apply]
  · have hpt : (⟨_, hθ y ▸ (φ _).property⟩ : V) = φ ⟨_, hU y⟩ := Subtype.ext (hθ y)
    rw [hpt, φ.symm_apply_apply]

/-- The image under `φ⁻¹`, followed by `pr : M × M → M`, of a map into `T*M` with values in `V`. -/
private def symmComp (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) : C^∞⟮I, M; I, M⟯ :=
  (symmImageMap φ pr).compOpens ContMDiffMap.id S

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem symmComp_apply (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : ∀ x, S x ∈ V) (x : M) :
    symmComp φ pr S x = pr (φ.symm ⟨S x, hS x⟩) :=
  ContMDiffMap.compOpens_apply _ _ hS x

/-- **The inverse of the Weinstein chart of the diagonal.** For a map `S : M → T*M` near the zero
section, such as the graph of a small one-form, the diffeomorphism `h = f₂ ∘ f₁⁻¹` whose graph is
the image of `S` under `φ⁻¹`, where `f₁` and `f₂` are the two components of `φ⁻¹ ∘ S`. Only its
values at maps near the zero section are meaningful
(`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm`). -/
def diagonalChartSymm (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) :
    M ≃ₘ⟮I, I⟯ M :=
  (liftDiffeomorph (symmComp φ ContMDiffMap.fst S)).symm.trans
    (liftDiffeomorph (symmComp φ ContMDiffMap.snd S))

/-- The maps near which `Diffeomorph.diagonalChartSymm` is defined: they have values in `V`, and
both components of their images under `φ⁻¹` are diffeomorphisms. -/
private def chartSymmDomain : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ({S | ∀ x, S x ∈ V} ∩ symmComp φ ContMDiffMap.fst ⁻¹'
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) ∩
    ({S | ∀ x, S x ∈ V} ∩ symmComp φ ContMDiffMap.snd ⁻¹'
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯))

omit [I.Boundaryless] [T2Space M] in
private theorem continuousOn_symmComp (pr : C^∞⟮I.prod I, M × M; I, M⟯) :
    ContinuousOn (symmComp φ pr) {S | ∀ x, S x ∈ V} := fun _ hS ↦
  (ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney (symmImageMap φ pr) _
    hS).continuousWithinAt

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
      (liftDiffeomorph (symmComp φ ContMDiffMap.fst S) x,
        φ.diagonalChartSymm S (liftDiffeomorph (symmComp φ ContMDiffMap.fst S) x)) := by
  rw [diagonalChartSymm, coe_trans, Function.comp_apply, symm_apply_apply,
    liftDiffeomorph_apply hS.1.2, liftDiffeomorph_apply hS.2.2, symmComp_apply φ _ hS.1.1,
    symmComp_apply φ _ hS.1.1]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A point of `V` whose image under `φ⁻¹` is `u` is the image of `u` under `φ`. -/
private theorem eq_apply_of_symm_eq {v : CotangentBundle I M} (hv : v ∈ V) {u : M × M}
    (hu : u ∈ U) (h : (φ.symm ⟨v, hv⟩ : M × M) = u) : v = φ ⟨u, hu⟩ := by
  have h' : φ.symm ⟨v, hv⟩ = ⟨u, hu⟩ := Subtype.ext h
  rw [← h', φ.apply_symm_apply]

omit [I.Boundaryless] in
/-- The inverse chart is continuous on its domain. -/
private theorem continuousOn_diagonalChartSymm :
    ContinuousOn φ.diagonalChartSymm (chartSymmDomain φ) := by
  have hV : chartSymmDomain φ ⊆ {S | ∀ x, S x ∈ V} := fun _ hS ↦ hS.1.1
  exact continuous_trans.comp_continuousOn ((continuous_symm.comp_continuousOn
    (continuousOn_liftDiffeomorph.comp ((continuousOn_symmComp φ _).mono hV)
      fun _ hS ↦ hS.1.2)).prodMk
    (continuousOn_liftDiffeomorph.comp ((continuousOn_symmComp φ _).mono hV) fun _ hS ↦ hS.2.2))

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
    (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap ∈ chartSymmDomain φ := by
  obtain ⟨hZ, h₁⟩ := φ.symmComp_zero hφ₀ ContMDiffMap.fst fun _ ↦ rfl
  obtain ⟨-, h₂⟩ := φ.symmComp_zero hφ₀ ContMDiffMap.snd fun _ ↦ rfl
  exact ⟨⟨hZ, by rw [mem_preimage, h₁]; exact ⟨_, toContMDiffMap_refl⟩⟩,
    ⟨hZ, by rw [mem_preimage, h₂]; exact ⟨_, toContMDiffMap_refl⟩⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse chart sends the zero section to the identity. -/
theorem diagonalChartSymm_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    φ.diagonalChartSymm (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap =
      Diffeomorph.refl I M ∞ := by
  rw [diagonalChartSymm, (φ.symmComp_zero hφ₀ ContMDiffMap.fst fun _ ↦ rfl).2,
    (φ.symmComp_zero hφ₀ ContMDiffMap.snd fun _ ↦ rfl).2, liftDiffeomorph_id]
  rfl


/-- **The inverse of the Weinstein chart of the diagonal is continuous near the zero section.**
Let `M` be compact and let `φ : U ≃ V` be a chart from an open neighbourhood of the diagonal of
`M × M` to an open neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero
covector at `x`. Then `Diffeomorph.diagonalChartSymm`, from the `C^∞` maps `M → T*M` to the
diffeomorphisms of `M`, both with their weak Whitney topologies, is continuous at every map close
enough to the zero section. -/
theorem eventually_continuousAt_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in 𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap,
      ContinuousAt φ.diagonalChartSymm S := by
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀)] with S hS
  exact (φ.continuousOn_diagonalChartSymm S hS).continuousAt
    ((isOpen_chartSymmDomain φ).mem_nhds hS)

/-- **The inverse chart reads maps near the zero section as graphs of diffeomorphisms.** For every
map `S : M → T*M` close enough to the zero section, `S` has values in `V`, and there is a
diffeomorphism `f` of `M` with `φ⁻¹(S x) = (f x, h (f x))` for
`h = Diffeomorph.diagonalChartSymm φ S`: the image of `S` under `φ⁻¹` is the graph of `h`. -/
theorem eventually_exists_symm_eq_graph_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in 𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap,
      ∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x)) := by
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀)] with S hS
  exact ⟨hS.1.1, _, φ.diagonalChartSymm_spec hS⟩

/-- **The inverse chart inverts the chart near the identity.** For every diffeomorphism `k` of `M`
close enough to the identity, `Diffeomorph.diagonalChartSymm` recovers `k` from the graph
`Diffeomorph.diagonalChart φ k` of its one-form. -/
theorem eventually_diagonalChartSymm_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k : M ≃ₘ⟮I, I⟯ M in 𝓝 (Diffeomorph.refl I M ∞),
      φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k := by
  have hk := (continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)).eventually
    (φ.eventually_exists_symm_diagonalChart_eq_graph hφ₀)
  have hS := (continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)).eventually
    ((φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto.eventually
      ((isOpen_chartSymmDomain φ).mem_nhds (φ.diagonalChart_id hφ₀ ▸
        φ.zero_mem_chartSymmDomain hφ₀)))
  filter_upwards [hk, hS] with k ⟨hV, f, hf⟩ hS
  -- Both charts read the image under `φ⁻¹` of the same map, so they have the same graph.
  have hgraph (y : M) := (hf y).2.symm.trans (φ.diagonalChartSymm_spec hS y)
  refine Diffeomorph.ext fun z ↦ ?_
  have h₁ := congrArg Prod.fst (hgraph (f.symm z))
  have h₂ := congrArg Prod.snd (hgraph (f.symm z))
  simp only [apply_symm_apply] at h₁ h₂
  rw [← h₁] at h₂
  exact h₂.symm

/-- **The chart inverts the inverse chart near the zero section.** For every map `S : M → T*M`
lying over the identity of `M` and close enough to the zero section, for instance the graph of a
small one-form, the chart `Diffeomorph.diagonalChart` recovers `S` from the diffeomorphism
`Diffeomorph.diagonalChartSymm φ S`. -/
theorem eventually_diagonalChart_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in 𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap,
      (∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S := by
  have hh : Tendsto (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
      (𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap)
      (𝓝 ContMDiffMap.id) := by
    rw [← toContMDiffMap_refl, ← φ.diagonalChartSymm_zero hφ₀]
    exact (continuous_toContMDiffMap.tendsto _).comp
      (φ.eventually_continuousAt_diagonalChartSymm hφ₀).self_of_nhds.tendsto
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀),
    hh.eventually ((isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀))] with S hS hh
    hproj
  set h := φ.diagonalChartSymm S
  set f₁ := liftDiffeomorph (symmComp φ ContMDiffMap.fst S)
  obtain ⟨hU, hθ, hD⟩ := φ.diagonalChart_spec hh
  -- `S x` is the image under `φ` of the point `(f₁ x, h (f₁ x))` of the graph of `h`.
  have hU' (x : M) : (f₁ x, h (f₁ x)) ∈ U := by
    rw [← φ.diagonalChartSymm_spec hS x]
    exact (φ.symm _).property
  have hS' (x : M) : S x = φ ⟨_, hU' x⟩ :=
    φ.eq_apply_of_symm_eq (hS.1.1 x) (hU' x) (φ.diagonalChartSymm_spec hS x)
  -- So the projection of the image of the graph of `h` inverts `f₁`.
  have hf (y : M) : (liftDiffeomorph (projGraph φ h.toContMDiffMap)).symm y = f₁ y := by
    have hD' : liftDiffeomorph (projGraph φ h.toContMDiffMap) (f₁ y) = y := by
      rw [hD]
      simp only [coe_toContMDiffMap]
      rw [← hS', hproj]
    rw [← symm_apply_apply (liftDiffeomorph (projGraph φ h.toContMDiffMap)) (f₁ y), hD']
  refine ContMDiffMap.ext fun y ↦ ?_
  rw [hθ y, hS' y]
  simp only [coe_toContMDiffMap, hf]


/-! ### Reading maps and one-forms through the chart -/

/-- Near the identity, the chart is the graph of a one-form, whose image under `φ⁻¹` is the graph
of the map. -/
private theorem eventually_exists_smoothForm_diagonalChart_eq
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k := by
  filter_upwards [φ.eventually_exists_symm_diagonalChart_eq_graph hφ₀] with k ⟨hV, f, hf⟩
  have hU (y : M) : (f y, k (f y)) ∈ U := by
    rw [← (hf y).2]
    exact (φ.symm _).property
  obtain ⟨θ, hθV, hgraph, hθ⟩ := φ.exists_smoothForm_of_proj_eq (φ.diagonalChart k).contMDiff
    (fun y ↦ (hf y).1) hU fun y ↦ φ.eq_apply_of_symm_eq (hV y) (hU y) (hf y).2
  exact ⟨θ, hθV, f, hgraph, ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffSection.toContMDiffMap_apply, hθ]⟩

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
    (hN : N ∈ 𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap) :
    ∀ᶠ k : C^∞⟮I, M; I, M⟯ in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap ∈ N := by
  have hN' := (φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto
  rw [φ.diagonalChart_id hφ₀] at hN'
  filter_upwards [φ.eventually_exists_smoothForm_diagonalChart_eq hφ₀, hN' hN]
    with k ⟨θ, hV, f, hgraph, hθ⟩ hkN
  exact ⟨θ, hV, f, hgraph, hθ ▸ hkN⟩

/-- Fibrewise multiplication by `s` on `T*M`, as a `C^∞` map. -/
private def fiberSMul (s : ℝ) : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M;
    I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ⟨fun v ↦ ⟨v.proj, s • v.snd⟩,
    ContMDiff.smul_totalSpace (a := fun _ ↦ s) (g := fun v ↦ v) contMDiff_const contMDiff_id⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem fiberSMul_apply (s : ℝ) (v : CotangentBundle I M) :
    fiberSMul s v = ⟨v.proj, s • v.snd⟩ :=
  (rfl)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Fibrewise rescaling of maps into `T*M` is jointly continuous in the map and the scalar. -/
private theorem continuous_fiberSMul_comp :
    Continuous fun p : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ × ℝ ↦
      (fiberSMul p.2).comp p.1 :=
  ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    (((ContMDiff.continuous_manifoldWeakWhitney (f := fiberSMul (I := I) (M := M))
      (ContMDiff.smul_totalSpace (a := Prod.fst) (g := Prod.snd) contMDiff_fst
        contMDiff_snd)).comp continuous_snd).prodMk continuous_fst)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Fibrewise rescaling of the graph of a one-form is the graph of its multiple. -/
private theorem fiberSMul_comp_degreeOneEquiv (s : ℝ) (α : SmoothForm I M ℝ 1) :
    (fiberSMul s).comp (SmoothForm.degreeOneEquiv α).toContMDiffMap =
      (SmoothForm.degreeOneEquiv (s • α)).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.comp_apply, fiberSMul_apply, ContMDiffSection.toContMDiffMap_apply,
      ContMDiffSection.toContMDiffMap_apply]
    simp [map_smul]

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
      𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap,
      ∀ α : SmoothForm I M ℝ 1, (SmoothForm.degreeOneEquiv α).toContMDiffMap = S → ∀ s ∈ K,
        ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (s • α) x) ∈ V)
          (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) := by
  set Z := (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
  let Good : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ → Prop := fun S ↦
    ∃ (hS : ∀ x, S x ∈ V) (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨S x, hS x⟩ : M × M) = (f x, h (f x))
  have hgood : ∀ᶠ S in 𝓝 Z, Good S :=
    (φ.eventually_exists_symm_eq_graph_diagonalChartSymm hφ₀).mono fun _ ⟨hS, f, hf⟩ ↦
      ⟨hS, f, _, hf⟩
  -- Near `Z` the multiples by `s ∈ K` stay near `s • Z = Z`, by compactness of `K`.
  have h₀ (s : ℝ) : ∀ᶠ T in 𝓝 ((fiberSMul s).comp Z), Good T := by
    rw [fiberSMul_comp_degreeOneEquiv, smul_zero]
    exact hgood
  have hev : ∀ᶠ S in 𝓝 Z, ∀ s ∈ K, Good ((fiberSMul s).comp S) :=
    hK.eventually_forall_of_forall_eventually fun s _ ↦
      (continuous_fiberSMul_comp.tendsto (Z, s)).eventually (h₀ s)
  filter_upwards [hev] with S hS α hα s hs
  subst hα
  have hs' := hS s hs
  rw [fiberSMul_comp_degreeOneEquiv] at hs'
  obtain ⟨hS', f, h, hgr⟩ := hs'
  refine ⟨fun x ↦ ContMDiffSection.toContMDiffMap_apply (SmoothForm.degreeOneEquiv (s • α)) x ▸
    hS' x, f, h, fun x ↦ ?_⟩
  exact (congrArg (fun v : V ↦ (φ.symm v : M × M))
    (Subtype.ext (ContMDiffSection.toContMDiffMap_apply _ x).symm)).trans (hgr x)

/-! ### Contractible neighbourhoods of the identity among form-preserving diffeomorphisms -/

variable {σ : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem fiberSMul_comp_fiberSMul (r s : ℝ)
    (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) :
    (fiberSMul r).comp ((fiberSMul s).comp S) = (fiberSMul (r * s)).comp S :=
  ContMDiffMap.ext fun x ↦ by simp [fiberSMul_apply, mul_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem fiberSMul_one_comp (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) :
    (fiberSMul 1).comp S = S :=
  ContMDiffMap.ext fun x ↦ by simp [fiberSMul_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Rescaling a map lying over the identity of `M` by zero gives the zero section. -/
private theorem fiberSMul_zero_comp
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : ∀ y, (S y).proj = y) :
    (fiberSMul 0).comp S = (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    have hx := hS x
    rw [ContMDiffMap.comp_apply]
    generalize S x = v at hx ⊢
    subst hx
    simp [fiberSMul_apply, ContMDiffSection.toContMDiffMap_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- If the image under `φ⁻¹` of the graph `S` of a closed one-form is the graph of `h`, then `h`
preserves `σ`. -/
private theorem mem_diffeomorphStabilizer_of_symm_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1} (hα : α.IsClosed)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hSα : (SmoothForm.degreeOneEquiv α).toContMDiffMap = S) (hV : ∀ x, S x ∈ V)
    {f h : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, h (f x))) :
    h ∈ SmoothForm.diffeomorphStabilizer σ := by
  subst hSα
  have hV' (x : M) : TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V :=
    ContMDiffSection.toContMDiffMap_apply (SmoothForm.degreeOneEquiv α) x ▸ hV x
  have hgraph' (x : M) : (φ.symm ⟨_, hV' x⟩ : M × M) = (f x, h (f x)) :=
    (congrArg (fun v : V ↦ (φ.symm v : M × M))
      (Subtype.ext (ContMDiffSection.toContMDiffMap_apply _ x).symm)).trans (hgraph x)
  exact SmoothForm.mem_diffeomorphStabilizer.2
    ((φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV' hgraph').2 hα)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Along `s ∈ [0, 1]`, the inverse chart of the rescaled graph `s θ_g` of a diffeomorphism `g`
preserving `σ` preserves `σ` again, and stays in the sets `A` and `B'` used to build the
contraction. -/
private theorem mem_diffeomorphStabilizer_diagonalChartSymm_fiberSMul_comp
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {A : Set (M ≃ₘ⟮I, I⟯ M)} {B' : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hA : ∀ k ∈ A, k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1,
      θ.IsClosed ∧ (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap)
    (hB : ∀ S ∈ B', (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A)
    {g : M ≃ₘ⟮I, I⟯ M} (hg : g ∈ SmoothForm.diffeomorphStabilizer σ) (hgA : g ∈ A)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 1, (fiberSMul s).comp (φ.diagonalChart g.toContMDiffMap) ∈ B')
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    φ.diagonalChartSymm ((fiberSMul s).comp (φ.diagonalChart g.toContMDiffMap)) ∈
        SmoothForm.diffeomorphStabilizer σ ∧
      φ.diagonalChartSymm ((fiberSMul s).comp (φ.diagonalChart g.toContMDiffMap)) ∈ A ∧
      ∀ r ∈ Icc (0 : ℝ) 1, (fiberSMul r).comp (φ.diagonalChart (φ.diagonalChartSymm
        ((fiberSMul s).comp (φ.diagonalChart g.toContMDiffMap))).toContMDiffMap) ∈ B' := by
  obtain ⟨θ, hθc, hθ⟩ := hA g hgA hg
  obtain ⟨⟨hV, f, hgraph⟩, hinv, hΨA⟩ := hB _ (hgB s hs)
  -- The rescaled graph is the graph of the closed one-form `s θ`.
  have hSθ : (SmoothForm.degreeOneEquiv (s • θ)).toContMDiffMap =
      (fiberSMul s).comp (φ.diagonalChart g.toContMDiffMap) := by
    rw [← fiberSMul_comp_degreeOneEquiv, hθ]
  have hproj (y : M) : ((fiberSMul s).comp (φ.diagonalChart g.toContMDiffMap) y).proj = y := by
    rw [← hSθ, ContMDiffSection.toContMDiffMap_apply]
  refine ⟨φ.mem_diffeomorphStabilizer_of_symm_eq_graph hφσ (hθc.smul s) hSθ hV hgraph, hΨA,
    fun r hr ↦ ?_⟩
  rw [hinv hproj, fiberSMul_comp_fiberSMul]
  exact hgB (r * s) ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_left hs.1 hr.2).trans hs.2⟩

omit [I.Boundaryless] [T2Space M] in
/-- The diffeomorphisms `g` preserving `σ` in a set `A` on which the chart is continuous and
inverted, whose rescaled graphs `s θ_g`, `s ∈ [0, 1]`, lie in a set `B'` on which the inverse chart
is continuous, form a contractible space: `t ↦ Diffeomorph.diagonalChartSymm φ ((1 - t) θ_g)`
contracts them onto the identity. -/
private theorem contractibleSpace_setOf_mem_diffeomorphStabilizer
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {A : Set (M ≃ₘ⟮I, I⟯ M)} {B' : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hA : ∀ k ∈ A, ContinuousAt φ.diagonalChart k.toContMDiffMap ∧
      (k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1, θ.IsClosed ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap) ∧
      φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k)
    (hB : ∀ S ∈ B', ContinuousAt φ.diagonalChartSymm S ∧ (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A)
    (h1 : (1 : SmoothForm.diffeomorphStabilizer σ) ∈ {g : SmoothForm.diffeomorphStabilizer σ |
      (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (fiberSMul s).comp (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'}) :
    ContractibleSpace {g : SmoothForm.diffeomorphStabilizer σ | (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (fiberSMul s).comp (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'} := by
  set W := {g : SmoothForm.diffeomorphStabilizer σ | (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (fiberSMul s).comp (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'}
  have hpath (g : W) (t : unitInterval) :=
    φ.mem_diffeomorphStabilizer_diagonalChartSymm_fiberSMul_comp hφσ (fun k hk ↦ (hA k hk).2.1)
      (fun S hS ↦ (hB S hS).2) (g : SmoothForm.diffeomorphStabilizer σ).property g.property.1
      g.property.2 (unitInterval.symm t).property
  -- The chart is continuous at each point of `W`.
  have hΘ (p : unitInterval × W) : ContinuousAt (fun q : unitInterval × W ↦
      φ.diagonalChart ((q.2 : SmoothForm.diffeomorphStabilizer σ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)
      p :=
    ContinuousAt.comp (g := φ.diagonalChart) (hA _ p.2.property.1).1
      (continuous_toContMDiffMap.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_snd))).continuousAt
  let H : ContinuousMap.Homotopy (ContinuousMap.id W) (ContinuousMap.const W ⟨1, h1⟩) :=
    { toFun := fun p ↦ ⟨⟨_, (hpath p.2 p.1).1⟩, (hpath p.2 p.1).2⟩
      continuous_toFun := (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p ↦
        ContinuousAt.comp (g := φ.diagonalChartSymm)
          (hB _ (p.2.property.2 _ (unitInterval.symm p.1).property)).1
          (continuous_fiberSMul_comp.continuousAt.comp ((hΘ p).prodMk
            (continuous_subtypeVal.comp (unitInterval.continuous_symm.comp
              continuous_fst)).continuousAt))) _).subtype_mk _
      map_zero_left := fun g ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        simp only [unitInterval.symm_zero, Set.Icc.coe_one, fiberSMul_one_comp]
        exact (hA _ g.property.1).2.2
      map_one_left := fun g ↦ by
        obtain ⟨θ, -, hθ⟩ :=
          (hA _ g.property.1).2.1 (g : SmoothForm.diffeomorphStabilizer σ).property
        have hproj (y : M) : (φ.diagonalChart ((g : SmoothForm.diffeomorphStabilizer σ) :
            M ≃ₘ⟮I, I⟯ M).toContMDiffMap y).proj = y := by
          rw [← hθ, ContMDiffSection.toContMDiffMap_apply]
        refine Subtype.ext (Subtype.ext ?_)
        simp only [unitInterval.symm_one, Set.Icc.coe_zero, fiberSMul_zero_comp hproj,
          φ.diagonalChartSymm_zero hφ₀]
        rfl }
  exact (contractible_iff_id_nullhomotopic W).2 ⟨_, ⟨H⟩⟩

/-- **Contractible neighbourhoods of the identity among form-preserving diffeomorphisms.** Let `M`
be compact and let `φ : U ≃ V` be a Weinstein chart of the diagonal for a two-form `σ`, sending
`(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Every
neighbourhood `N` of the identity in the group of diffeomorphisms preserving `σ`, with the weak
Whitney topology, contains a contractible neighbourhood `W` of the identity. The diffeomorphisms
`k ∈ W` are contracted to the identity along `t ↦ Diffeomorph.diagonalChartSymm φ (t θ_k)`, where
`θ_k` is the closed one-form read by the chart `Diffeomorph.diagonalChart`. -/
theorem exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {N : Set (SmoothForm.diffeomorphStabilizer σ)} (hN : N ∈ 𝓝 1) :
    ∃ W ⊆ N, W ∈ 𝓝 1 ∧ ContractibleSpace W := by
  set Z := (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Subgroup.coe_one, Diffeomorph.one_def] at hN
  obtain ⟨N', hN', hN'N⟩ := mem_comap.1 hN
  -- The diffeomorphisms near the identity at which the chart is continuous, reads the
  -- form-preserving ones as graphs of closed one-forms, and is inverted by the inverse chart.
  set A : Set (M ≃ₘ⟮I, I⟯ M) := {k | k ∈ N' ∧ ContinuousAt φ.diagonalChart k.toContMDiffMap ∧
    (k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1, θ.IsClosed ∧
      (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap) ∧
    φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k}
  have hA : A ∈ 𝓝 (Diffeomorph.refl I M ∞) := by
    have ht := continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)
    filter_upwards [hN', ht.eventually (φ.eventually_continuousAt_diagonalChart hφ₀),
      ht.eventually (φ.eventually_exists_smoothForm_diagonalChart_eq hφ₀),
      φ.eventually_diagonalChartSymm_diagonalChart hφ₀] with k h₁ h₂ ⟨θ, hV, f, hgraph, hθ⟩ h₄
    exact ⟨h₁, h₂, fun hk ↦ ⟨θ, (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV
      hgraph).1 (SmoothForm.mem_diffeomorphStabilizer.1 hk), hθ⟩, h₄⟩
  -- The maps near the zero section at which the inverse chart is continuous, reads graphs of
  -- diffeomorphisms in `A`, and is inverted by the chart, and an open part `B'` of them.
  obtain ⟨B', hB'B, hB'o, hZB'⟩ : ∃ B' ⊆ {S | ContinuousAt φ.diagonalChartSymm S ∧
      (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A}, IsOpen B' ∧ Z ∈ B' := by
    refine mem_nhds_iff.1 ?_
    have hΨ := (φ.eventually_continuousAt_diagonalChartSymm hφ₀).self_of_nhds.tendsto
    rw [φ.diagonalChartSymm_zero hφ₀] at hΨ
    filter_upwards [φ.eventually_continuousAt_diagonalChartSymm hφ₀,
      φ.eventually_exists_symm_eq_graph_diagonalChartSymm hφ₀,
      φ.eventually_diagonalChart_diagonalChartSymm hφ₀, hΨ hA] with S h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  -- The rescalings of `Z` by `s ∈ [0, 1]` are `Z`, so the maps all of whose rescalings lie in `B'`
  -- form a neighbourhood of `Z`, and their preimage under the chart a neighbourhood of `1`.
  have hO : ∀ᶠ S in 𝓝 Z, ∀ s ∈ Icc (0 : ℝ) 1, (fiberSMul s).comp S ∈ B' :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦
      (continuous_fiberSMul_comp.tendsto (Z, s)).eventually (hB'o.mem_nhds (by
        rw [fiberSMul_comp_degreeOneEquiv, smul_zero]
        exact hZB'))
  have hΘ := (φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto.comp
    ((continuous_toContMDiffMap.comp continuous_subtypeVal).tendsto
      (1 : SmoothForm.diffeomorphStabilizer σ))
  rw [φ.diagonalChart_id hφ₀] at hΘ
  set W := {g : SmoothForm.diffeomorphStabilizer σ | (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (fiberSMul s).comp
      (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'}
  have hW : W ∈ 𝓝 1 := by
    filter_upwards [(continuous_subtypeVal.tendsto 1) hA, hΘ hO] with g h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨W, fun g hg ↦ hN'N hg.1.1, hW,
    φ.contractibleSpace_setOf_mem_diffeomorphStabilizer hφ₀
      hφσ (fun k hk ↦ hk.2) (fun S hS ↦ hB'B hS) (mem_of_mem_nhds hW)⟩

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- **The symplectomorphism group is strongly locally contractible.** On a compact symplectic
manifold `(M, σ)`, the group `Symp(M, σ)` of diffeomorphisms preserving `σ`, with the weak Whitney
(`C^∞`) topology, has a basis of contractible neighbourhoods at each point. In particular it is
locally path-connected. -/
theorem stronglyLocallyContractibleSpace_diffeomorphStabilizer (hσ : σ.IsSymplectic) :
    StronglyLocallyContractibleSpace (SmoothForm.diffeomorphStabilizer σ) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  exact IsTopologicalGroup.stronglyLocallyContractibleSpace_of_nhds_one fun _ hN ↦
    φ.exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer
      (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hN

end TauCeti.SmoothTwoForm.IsSymplectic
