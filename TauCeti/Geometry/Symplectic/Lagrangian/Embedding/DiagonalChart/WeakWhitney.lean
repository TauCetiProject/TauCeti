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
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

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

Conversely, the chart reads the graphs of small one-forms as graphs of diffeomorphisms. For a
compact set `K` of scalars and every one-form `α` whose graph is close enough to the zero section
in the weak Whitney topology, the graph of `s α` lies in `V` for every `s ∈ K`, and its image
under `φ⁻¹` is the graph `{(f x, h (f x))}` of a diffeomorphism `h`, parametrized by a
diffeomorphism `f` (`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`): rescaling
by `s` is continuous in `(s, α)`, and both projections of `φ⁻¹ ∘ α` tend to the identity as `α`
tends to the zero section.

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
* `Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`: for a one-form `α` close to
  the zero section in the weak Whitney topology and `s` in a compact set, the image of the graph of
  `s α` under `φ⁻¹` is the graph of a diffeomorphism.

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

/-! ### Composition with maps on open sets -/

section compOpens

variable {EX HX X EY HY Y : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  [TopologicalSpace Y] [ChartedSpace HY Y] {O : Opens X}

open Classical in
/-- The composite `g ∘ u` of a `C^∞` map `g` on an open set `O` with a `C^∞` map `u : M → X` with
values in `O`, and `d` at the other maps `u`. -/
private def compOpens (g : C^∞⟮IX, O; IY, Y⟯) (d : C^∞⟮I, M; IY, Y⟯) (u : C^∞⟮I, M; IX, X⟯) :
    C^∞⟮I, M; IY, Y⟯ :=
  if h : ∀ x, u x ∈ O then g.comp (u.codRestrictOpens O h) else d

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem compOpens_apply (g : C^∞⟮IX, O; IY, Y⟯) (d : C^∞⟮I, M; IY, Y⟯)
    {u : C^∞⟮I, M; IX, X⟯} (hu : ∀ x, u x ∈ O) (x : M) : compOpens g d u x = g ⟨u x, hu x⟩ := by
  rw [compOpens, dite_eq_left hu, ContMDiffMap.comp_apply]
  exact congrArg g (Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply u O hu x))

omit [I.Boundaryless] [T2Space M] in
private theorem continuousAt_compOpens [IsManifold IX ∞ X] [IsManifold IY ∞ Y]
    (g : C^∞⟮IX, O; IY, Y⟯) (d : C^∞⟮I, M; IY, Y⟯)
    {u : C^∞⟮I, M; IX, X⟯} (hu : ∀ x, u x ∈ O) : ContinuousAt (compOpens g d) u :=
  ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq O g
    (fun _ hf ↦ compOpens_apply g d hf) hu

end compOpens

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
    compOpens (imageMap φ) (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
        (ContMDiffMap.id.prodMk ContMDiffMap.id) =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    rw [compOpens_apply _ _ (diagonal_mem φ hφ₀), imageMap_apply, map_zero,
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
  set Z := (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
  let g : C^∞⟮I, M; I, M⟯ → C^∞⟮I, M; I, M⟯ := fun k ↦ pr.comp (compOpens (imageMap φ) Z (Γ k))
  have hg {k : C^∞⟮I, M; I, M⟯} (hk : ∀ x, Γ k x ∈ U) (x : M) :
      g k x = (φ ⟨Γ k x, hk x⟩ : CotangentBundle I M).proj := by
    rw [ContMDiffMap.comp_apply, compOpens_apply _ _ hk, imageMap_apply]
    simp only [pr, ContMDiffMap.coeFn_mk]
  -- At the identity, the graph is the diagonal, which `φ` sends to the zero section.
  have hg₀ : g ContMDiffMap.id = (Diffeomorph.refl I M ∞).toContMDiffMap :=
    ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffMap.comp_apply, compOpens_imageMap_diagonal φ hφ₀, map_zero,
        ContMDiffSection.toContMDiffMap_zero_apply]
      simp only [pr, ContMDiffMap.coeFn_mk, zeroSection_proj, coe_toContMDiffMap, coe_refl,
        id_eq]
  have hgt : Tendsto g (𝓝 ContMDiffMap.id) (𝓝 (Diffeomorph.refl I M ∞).toContMDiffMap) :=
    hg₀ ▸ ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney pr).tendsto _).comp
      ((continuousAt_compOpens (imageMap φ) Z hΓ₀).tendsto.comp (hΓ.tendsto _))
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
  set Z := (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
  have hTt := compOpens_imageMap_diagonal φ hφ₀ ▸
    (continuousAt_compOpens (imageMap φ) Z (diagonal_mem φ hφ₀)).tendsto.comp hFt
  filter_upwards [hD, hTt hN] with k ⟨hkU, hk⟩ hkN
  -- Over `y`, the covector is the image of the point of the graph of `k` over `f y = D⁻¹ y`.
  have hFk (y : M) : F k y = ((D k).symm y, k ((D k).symm y)) := by
    simp only [F, ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply, coe_toContMDiffMap]
  have hFU (y : M) : F k y ∈ U := by
    rw [hFk]
    exact hkU _
  obtain ⟨θ, hV, hgraph, hθ⟩ :=
    φ.exists_smoothForm_of_proj_eq (compOpens (imageMap φ) Z (F k)).contMDiff
    (fun y ↦ by
      rw [compOpens_apply _ _ hFU, imageMap_apply]
      simp only [hFk]
      exact (hk ((D k).symm y)).symm.trans ((D k).apply_symm_apply y))
    (u := fun y ↦ ((D k).symm y, k ((D k).symm y))) (fun y ↦ hkU _)
    (fun y ↦ by
      rw [compOpens_apply _ _ hFU, imageMap_apply]
      simp only [hFk])
  refine ⟨θ, hV, (D k).symm, hgraph, ?_⟩
  -- The graph of `θ` is `φ ∘ F k`, which lies in `N`.
  rw [show (SmoothForm.degreeOneEquiv θ).toContMDiffMap = compOpens (imageMap φ) Z (F k) from
    ContMDiffMap.ext fun x ↦ by rw [ContMDiffSection.toContMDiffMap_apply, hθ]]
  rwa [mem_preimage, Function.comp_apply] at hkN

/-! ### Graphs of one-forms near the zero section -/

/-- The image under `φ⁻¹` of a point of `V`, followed by a `C^∞` map `pr : M × M → M`. -/
private def symmImageMap (pr : C^∞⟮I.prod I, M × M; I, M⟯) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), V; I, M⟯ :=
  pr.comp ⟨fun v ↦ φ.symm v, contMDiff_subtypeVal.comp φ.symm.contMDiff⟩

/-- For a `C^∞` map `S : M → T*M` close enough to the zero section in the weak Whitney topology,
`S` has values in `V`, and `pr ∘ φ⁻¹ ∘ S` is a diffeomorphism of `M` for each `C^∞` map
`pr : M × M → M` which is the identity on the diagonal, such as either projection. -/
private theorem eventually_exists_diffeomorph_eq_comp_symm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x) :
    ∀ᶠ S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ in
      𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap,
      ∃ (hS : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M), ∀ x, f x = pr (φ.symm ⟨S x, hS x⟩) := by
  -- The chart sends the zero section back to the diagonal.
  obtain ⟨hV₀, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
  have hZx (x : M) : (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x =
      TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1) x) :=
    ContMDiffSection.toContMDiffMap_apply _ x
  have hZ (x : M) : (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x ∈ V := by
    rw [hZx]
    exact hV₀ x
  have hpr' {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : ∀ x, S x ∈ V)
      (x : M) : compOpens (symmImageMap φ pr) ContMDiffMap.id S x = pr (φ.symm ⟨S x, hS x⟩) :=
    compOpens_apply _ _ hS x
  have hZ₀ : compOpens (symmImageMap φ pr) ContMDiffMap.id
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap =
        (Diffeomorph.refl I M ∞).toContMDiffMap :=
    ContMDiffMap.ext fun x ↦ by
      rw [hpr' hZ, coe_toContMDiffMap, coe_refl, id_eq]
      refine (congrArg pr ?_).trans (hpr x)
      exact (congrArg (fun v : V ↦ (φ.symm v : M × M)) (Subtype.ext (hZx x))).trans (hsymm₀ x)
  have ht := hZ₀ ▸ (continuousAt_compOpens (symmImageMap φ pr) ContMDiffMap.id hZ).tendsto
  filter_upwards [ContMDiffMap.eventually_mapsTo isCompact_univ V.isOpen fun x _ ↦ hZ x,
    ht.eventually (eventually_exists_diffeomorph_coe_eq (Diffeomorph.refl I M ∞) (by simp))]
    with S hSV ⟨f, hf⟩
  refine ⟨fun x ↦ hSV (mem_univ x), f, fun x ↦ ?_⟩
  rw [hf, hpr' fun x ↦ hSV (mem_univ x)]

/-- For a `C^∞` map `S : M → T*M` close enough to the zero section in the weak Whitney topology,
`S` has values in `V` and its image under `φ⁻¹` is the graph of a diffeomorphism. -/
private theorem eventually_exists_symm_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ in
      𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap,
      ∃ (hS : ∀ x, S x ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hS x⟩ : M × M) = (f x, h (f x)) := by
  filter_upwards [φ.eventually_exists_diffeomorph_eq_comp_symm hφ₀ ContMDiffMap.fst fun _ ↦ rfl,
    φ.eventually_exists_diffeomorph_eq_comp_symm hφ₀ ContMDiffMap.snd fun _ ↦ rfl]
    with S ⟨hS, f, hf⟩ ⟨_, g, hg⟩
  -- The two components of the image are `f` and `g`, and it is the graph of `h = g ∘ f⁻¹`.
  refine ⟨hS, f, f.symm.trans g, fun x ↦ Prod.ext (hf x).symm ?_⟩
  simpa using (hg x).symm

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
  have hgood : ∀ᶠ S in 𝓝 Z, Good S := φ.eventually_exists_symm_eq_graph hφ₀
  -- Fibrewise multiplication by `s` on `T*M`, as a `C^∞` map depending continuously on `s`.
  let μ : ℝ → C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M;
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ := fun s ↦
    ⟨fun v ↦ ⟨v.proj, s • v.snd⟩,
      ContMDiff.smul_totalSpace (a := fun _ ↦ s) (g := fun v ↦ v) contMDiff_const contMDiff_id⟩
  have hμ : Continuous μ := ContMDiff.continuous_manifoldWeakWhitney
    (ContMDiff.smul_totalSpace (a := Prod.fst) (g := Prod.snd) contMDiff_fst contMDiff_snd)
  have hμS : Continuous fun p : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ × ℝ ↦
      (μ p.2).comp p.1 :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((hμ.comp continuous_snd).prodMk continuous_fst)
  have hμv (s : ℝ) (v : CotangentBundle I M) : μ s v = ⟨v.proj, s • v.snd⟩ := rfl
  have hsec (α : SmoothForm I M ℝ 1) (x : M) : (SmoothForm.degreeOneEquiv α).toContMDiffMap x =
      TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) :=
    ContMDiffSection.toContMDiffMap_apply _ x
  have hμZ (s : ℝ) : (μ s).comp Z = Z := ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.comp_apply, hμv, hsec]
    simp
  have hμα (s : ℝ) (α : SmoothForm I M ℝ 1) :
      (μ s).comp (SmoothForm.degreeOneEquiv α).toContMDiffMap =
        (SmoothForm.degreeOneEquiv (s • α)).toContMDiffMap :=
    ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffMap.comp_apply, hμv, hsec, hsec]
      simp [map_smul]
  -- Near `Z` the multiples by `s ∈ K` stay near `s • Z = Z`, by compactness of `K`.
  have h₀ (s : ℝ) : ∀ᶠ T in 𝓝 ((μ s).comp Z), Good T := by
    rw [hμZ s]
    exact hgood
  have hev : ∀ᶠ S in 𝓝 Z, ∀ s ∈ K, Good ((μ s).comp S) :=
    hK.eventually_forall_of_forall_eventually fun s _ ↦ (hμS.tendsto (Z, s)).eventually (h₀ s)
  filter_upwards [hev] with S hS α hα s hs
  subst hα
  have hs' := hS s hs
  rw [hμα] at hs'
  obtain ⟨hS', f, h, hgr⟩ := hs'
  refine ⟨fun x ↦ hsec (s • α) x ▸ hS' x, f, h, fun x ↦ ?_⟩
  exact (congrArg (fun v : V ↦ (φ.symm v : M × M)) (Subtype.ext (hsec (s • α) x).symm)).trans
    (hgr x)

end Diffeomorph
