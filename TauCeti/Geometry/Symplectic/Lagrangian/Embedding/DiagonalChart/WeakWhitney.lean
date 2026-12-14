/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Diffeomorphism.Open
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod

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
`C^∞⟮I, M; I, M⟯`, with no family. For every `k` close enough to the identity, the graph
`{(x, k x)}` lies in `U` and is the image under `φ⁻¹` of the graph of a one-form `θ`: there is a
diffeomorphism `f` of `M` with

`φ⁻¹(θ_x) = (f x, k (f x))`,

and the graph `x ↦ θ_x` of `θ`, a `C^∞` map `M → T*M` (`ContMDiffSection.toContMDiffMap`), is as
close as we like to the zero section in the weak Whitney topology
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`). So the chart
`k ↦ θ` is defined near the identity and continuous at the identity, where it takes the value `0`.
The one-form `θ` is unique (`Diffeomorph.eq_of_symm_section_mem_graph`), and when `k` is a
diffeomorphism and `φ` pulls `ω = -dλ` back to `pr₂^* σ - pr₁^* σ`, it is closed exactly when `k`
preserves `σ` (`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`).

The proof follows the map `k` through continuous operations of the weak Whitney topologies. The
graph `x ↦ (x, k x)` depends continuously on `k`, and for `k` near the identity it has values in
the open set `U`, by compactness of `M`. Composing with `φ` and the bundle projection gives a map
`g_k : M → M`, which tends to the identity as `k` tends to the identity, since `φ` sends the
diagonal to the zero section (`ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq`). Maps
close to the identity of the compact manifold `M` are diffeomorphisms
(`Diffeomorph.eventually_exists_diffeomorph_coe_eq`), so `g_k` is one, and its inverse `f` tends
to the identity as a diffeomorphism (`Diffeomorph.continuous_symm`). The covector `θ_y` is
`φ(f y, k (f y))`, the image under `φ` of the point of the graph of `k` over `f y`
(`Diffeomorph.exists_smoothForm_of_proj_eq`). Composition and pairing are continuous, so the map
`y ↦ θ_y` tends to the image `y ↦ φ(y, y)` of the diagonal, the zero section, as `k` tends to the
identity.

## Main results

* `Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`: for `k` close to the
  identity in the weak Whitney topology, the graph of `k` is the image under `φ⁻¹` of the graph of
  a one-form whose graph lies in any prescribed weak Whitney neighbourhood of the zero section.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (the weak topology).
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

open Classical in
/-- The image under `φ` of a `C^∞` map with values in `U`, and the zero section at the other
maps. -/
private def imageComp (u : C^∞⟮I, M; I.prod I, M × M⟯) :
    C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  if h : ∀ x, u x ∈ U then (imageMap φ).comp (u.codRestrictOpens U h)
  else (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem imageComp_apply {u : C^∞⟮I, M; I.prod I, M × M⟯} (hu : ∀ x, u x ∈ U) (x : M) :
    imageComp φ u x = imageMap φ ⟨u x, hu x⟩ := by
  rw [imageComp, dite_eq_left hu, ContMDiffMap.comp_apply]
  exact congrArg (imageMap φ) (Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply u U hu x))

omit [I.Boundaryless] [T2Space M] in
private theorem continuousAt_imageComp {u : C^∞⟮I, M; I.prod I, M × M⟯} (hu : ∀ x, u x ∈ U) :
    ContinuousAt (imageComp φ) u :=
  ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq U (imageMap φ)
    (fun _ hf ↦ imageComp_apply φ hf) hu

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
private theorem imageComp_diagonal
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    imageComp φ (ContMDiffMap.id.prodMk ContMDiffMap.id) =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    rw [imageComp_apply φ (diagonal_mem φ hφ₀), imageMap_apply, map_zero,
      ContMDiffSection.toContMDiffMap_zero_apply, ← (hφ₀ x).2]
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

/-- For `k` close to the identity, the projection to `M` of the image under `φ` of the graph of `k`
is a diffeomorphism, which tends to the identity as `k` tends to the identity. -/
private theorem exists_tendsto_diffeomorph_proj_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∃ D : C^∞⟮I, M; I, M⟯ → M ≃ₘ⟮I, I⟯ M,
      Tendsto D (𝓝 ContMDiffMap.id) (𝓝 (Diffeomorph.refl I M ∞)) ∧
      ∀ᶠ k : C^∞⟮I, M; I, M⟯ in 𝓝 ContMDiffMap.id, ∃ hU : ∀ x, (x, k x) ∈ U,
        ∀ x, D k x = (φ ⟨(x, k x), hU x⟩ : CotangentBundle I M).proj := by
  classical
  set Γ : C^∞⟮I, M; I, M⟯ → C^∞⟮I, M; I.prod I, M × M⟯ := fun k ↦ ContMDiffMap.id.prodMk k
  have hΓ : Continuous Γ :=
    ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp (continuous_const.prodMk continuous_id)
  have hΓ₀ (x : M) : Γ ContMDiffMap.id x ∈ U := diagonal_mem φ hφ₀ x
  -- The projection to `M` of the image under `φ` of the graph of `k`.
  let pr : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M; I, M⟯ :=
    ⟨TotalSpace.proj, Bundle.contMDiff_proj _⟩
  let g : C^∞⟮I, M; I, M⟯ → C^∞⟮I, M; I, M⟯ := fun k ↦ pr.comp (imageComp φ (Γ k))
  have hg {k : C^∞⟮I, M; I, M⟯} (hk : ∀ x, Γ k x ∈ U) (x : M) :
      g k x = (φ ⟨Γ k x, hk x⟩ : CotangentBundle I M).proj := by
    rw [ContMDiffMap.comp_apply, imageComp_apply φ hk, imageMap_apply]
    simp only [pr, ContMDiffMap.coeFn_mk]
  -- At the identity, the graph is the diagonal, which `φ` sends to the zero section.
  have hg₀ : g ContMDiffMap.id = (Diffeomorph.refl I M ∞).toContMDiffMap :=
    ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffMap.comp_apply, imageComp_diagonal φ hφ₀, map_zero,
        ContMDiffSection.toContMDiffMap_zero_apply]
      simp only [pr, ContMDiffMap.coeFn_mk, zeroSection_proj, coe_toContMDiffMap, coe_refl,
        id_eq]
  have hgt : Tendsto g (𝓝 ContMDiffMap.id) (𝓝 (Diffeomorph.refl I M ∞).toContMDiffMap) :=
    hg₀ ▸ ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney pr).tendsto _).comp
      ((continuousAt_imageComp φ hΓ₀).tendsto.comp (hΓ.tendsto _))
  -- Near the identity, `g` is a diffeomorphism, which is chosen.
  have hD := hgt.eventually (eventually_exists_diffeomorph_coe_eq (Diffeomorph.refl I M ∞)
    (by simp))
  let D : C^∞⟮I, M; I, M⟯ → M ≃ₘ⟮I, I⟯ M := fun k ↦
    if h : ∃ D : M ≃ₘ⟮I, I⟯ M, ⇑D = ⇑(g k) then h.choose else Diffeomorph.refl I M ∞
  have hDeq : ∀ᶠ k in 𝓝 ContMDiffMap.id, (D k).toContMDiffMap = g k :=
    hD.mono fun k hk ↦ ContMDiffMap.ext fun x ↦ by
      simp only [D, dite_eq_left hk, coe_toContMDiffMap, hk.choose_spec]
  refine ⟨D, isEmbedding_toContMDiffMap.isInducing.tendsto_nhds_iff.2
    (hgt.congr' (hDeq.mono fun k hk ↦ hk.symm)), ?_⟩
  filter_upwards [(hΓ.tendsto _).eventually (ContMDiffMap.eventually_mapsTo isCompact_univ
    U.isOpen fun x _ ↦ hΓ₀ x), hDeq] with k hkU hk
  replace hkU (x : M) : Γ k x ∈ U := hkU (mem_univ x)
  refine ⟨hkU, fun x ↦ ?_⟩
  rw [← coe_toContMDiffMap, hk, hg hkU]
  simp only [Γ, ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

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
  classical
  obtain ⟨D, hDt, hD⟩ := φ.exists_tendsto_diffeomorph_proj_graph hφ₀
  -- The inverse `f = D⁻¹` of the projection, and the points `(f y, k (f y))` of the graph of `k`,
  -- depend continuously on `k`.
  set F : C^∞⟮I, M; I, M⟯ → C^∞⟮I, M; I.prod I, M × M⟯ := fun k ↦
    (D k).symm.toContMDiffMap.prodMk (k.comp (D k).symm.toContMDiffMap)
  have hft : Tendsto (fun k ↦ (D k).symm.toContMDiffMap) (𝓝 ContMDiffMap.id)
      (𝓝 ContMDiffMap.id) :=
    (continuous_toContMDiffMap.tendsto _).comp ((continuous_symm.tendsto _).comp hDt)
  have hFt : Tendsto F (𝓝 ContMDiffMap.id) (𝓝 (ContMDiffMap.id.prodMk ContMDiffMap.id)) :=
    (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.tendsto _).comp (hft.prodMk_nhds
      ((ContMDiffMap.continuous_comp_manifoldWeakWhitney.tendsto _).comp
        (tendsto_id.prodMk_nhds hft)))
  -- Their images under `φ` tend to the image of the diagonal, the zero section.
  have hTt := imageComp_diagonal φ hφ₀ ▸
    (continuousAt_imageComp φ (diagonal_mem φ hφ₀)).tendsto.comp hFt
  filter_upwards [hD, hTt hN] with k ⟨hkU, hk⟩ hkN
  -- Over `y`, the covector is the image of the point of the graph of `k` over `f y = D⁻¹ y`.
  have hFk (y : M) : F k y = ((D k).symm y, k ((D k).symm y)) := by
    simp only [F, ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply, coe_toContMDiffMap]
  have hFU (y : M) : F k y ∈ U := by
    rw [hFk]
    exact hkU _
  obtain ⟨θ, hV, hgraph, hθ⟩ := φ.exists_smoothForm_of_proj_eq (imageComp φ (F k)).contMDiff
    (fun y ↦ by
      rw [imageComp_apply φ hFU, imageMap_apply]
      simp only [hFk]
      exact (hk ((D k).symm y)).symm.trans ((D k).apply_symm_apply y))
    (u := fun y ↦ ((D k).symm y, k ((D k).symm y))) (fun y ↦ hkU _)
    (fun y ↦ by
      rw [imageComp_apply φ hFU, imageMap_apply]
      simp only [hFk])
  refine ⟨θ, hV, (D k).symm, hgraph, ?_⟩
  -- The graph of `θ` is `imageComp φ (F k)`, which lies in `N`.
  rw [show (SmoothForm.degreeOneEquiv θ).toContMDiffMap = imageComp φ (F k) from
    ContMDiffMap.ext fun x ↦ by rw [ContMDiffSection.toContMDiffMap_apply, hθ]]
  rwa [mem_preimage, Function.comp_apply] at hkN

end Diffeomorph
