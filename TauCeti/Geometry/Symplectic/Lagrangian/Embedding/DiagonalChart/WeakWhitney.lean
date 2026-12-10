/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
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

and the graph `x ↦ θ_x` of `θ`, a `C^∞` map `M → T*M`, is as close as we like to the zero section
in the weak Whitney topology
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`). So the chart
`k ↦ θ` is defined near the identity and continuous at the identity, where it takes the value `0`.
The one-form `θ` is unique (`Diffeomorph.eq_of_symm_section_mem_graph`), and when `k` is a
diffeomorphism and `φ` pulls `ω = -dλ` back to `pr₂^* σ - pr₁^* σ`, it is closed exactly when `k`
preserves `σ` (`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`).

The proof follows the map `k` through continuous operations of the weak Whitney topologies. The
graph `x ↦ (x, k x)` depends continuously on `k`, and for `k` near the identity it has values in
the open set `U`, by compactness of `M`. Composing with `φ` and the bundle projection gives a map
`g_k : M → M`, depending continuously on `k`, which is the identity for `k = id` because `φ` sends
the diagonal to the zero section. Maps close to the identity of the compact manifold `M` are
diffeomorphisms (`Diffeomorph.eventually_exists_diffeomorph_coe_eq`), so `g_k` is one, and its
inverse `f` depends continuously on `k` as a diffeomorphism (`Diffeomorph.continuous_symm`). The
covector `θ_y` is `φ(f y, k (f y))`, the image under `φ` of the point of the graph of `k` over
`f y`. Composition and pairing are continuous, so the map `y ↦ θ_y` depends continuously on `k`
and tends to the image `y ↦ φ(y, y)` of the diagonal, the zero section, as `k` tends to the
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

/-! ### Superposition with maps defined on `U` -/

section Superposition

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

open Classical in
/-- Superposition with a `C^∞` map `ψ` defined on the open set `U`: a map `u : M → M × M` with
values in `U` goes to `ψ ∘ u`, and every other map to the default value `d`. -/
private def compOpens (ψ : C^∞⟮I.prod I, U; J, N⟯) (d : C^∞⟮I, M; J, N⟯)
    (u : C^∞⟮I, M; I.prod I, M × M⟯) : C^∞⟮I, M; J, N⟯ :=
  if h : ∀ x, u x ∈ U then ψ.comp (u.codRestrictOpens U h) else d

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold J ∞ N] in
/-- For a map with values in `U`, the superposition is the composite. -/
private theorem compOpens_of_forall_mem {ψ : C^∞⟮I.prod I, U; J, N⟯} {d : C^∞⟮I, M; J, N⟯}
    {u : C^∞⟮I, M; I.prod I, M × M⟯} (hu : ∀ x, u x ∈ U) :
    compOpens ψ d u = ψ.comp (u.codRestrictOpens U hu) :=
  dite_eq_left hu

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold J ∞ N] in
/-- For a map with values in `U`, the superposition is the composite, pointwise. -/
private theorem compOpens_apply {ψ : C^∞⟮I.prod I, U; J, N⟯} {d : C^∞⟮I, M; J, N⟯}
    {u : C^∞⟮I, M; I.prod I, M × M⟯} (hu : ∀ x, u x ∈ U) (x : M) :
    compOpens ψ d u x = ψ ⟨u x, hu x⟩ := by
  rw [compOpens_of_forall_mem hu, ContMDiffMap.comp_apply]
  exact congrArg ψ (Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply u U hu x))

omit [I.Boundaryless] [T2Space M] in
/-- Superposition with a `C^∞` map defined on `U` is continuous at every map with values in `U`,
for the weak Whitney topologies. -/
private theorem continuousAt_compOpens (ψ : C^∞⟮I.prod I, U; J, N⟯) (d : C^∞⟮I, M; J, N⟯)
    {u₀ : C^∞⟮I, M; I.prod I, M × M⟯} (hu₀ : ∀ x, u₀ x ∈ U) :
    ContinuousAt (compOpens ψ d) u₀ :=
  (continuousOn_iff_continuous_domRestrict.2
    ((ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney I M U ψ).congr
      fun u ↦ (compOpens_of_forall_mem u.property).symm)).continuousAt
    ((ContMDiffMap.eventually_mapsTo isCompact_univ U.isOpen fun x _ ↦ hu₀ x).mono
      fun _ hu x ↦ hu (mem_univ x))

end Superposition

/-! ### One-forms read from maps near the identity -/

variable (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-- The image under `φ` of a point of `U`, as a `C^∞` map into `T*M`. -/
private def imageMap : C^∞⟮I.prod I, U; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ⟨fun u ↦ φ u, contMDiff_subtypeVal.comp φ.contMDiff⟩

/-- The base point of the image under `φ` of a point of `U`, as a `C^∞` map into `M`. -/
private def projMap : C^∞⟮I.prod I, U; I, M⟯ :=
  ⟨fun u ↦ (φ u : CotangentBundle I M).proj,
    (Bundle.contMDiff_proj _).comp (contMDiff_subtypeVal.comp φ.contMDiff)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem imageMap_apply (u : U) : imageMap φ u = φ u :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem projMap_apply (u : U) : projMap φ u = (φ u : CotangentBundle I M).proj :=
  (rfl)

/-- The zero section of `T*M`, as a `C^∞` map. -/
private def zeroSectionMap : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ⟨zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ),
    Bundle.contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)⟩

/-- The graph `x ↦ θ_x` of a one-form, as a `C^∞` map into `T*M`. -/
private def sectionMap (θ : SmoothForm I M ℝ 1) :
    C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ⟨fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x),
    (SmoothForm.degreeOneEquiv θ).contMDiff⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A `C^∞` map `S : M → T*M` lying over the identity of `M`, whose value at `y` is the image under
`φ` of a point `(f y, k (f y))` of `U`, is the graph of a one-form `θ` whose graph lies in `V` and
is carried by `φ⁻¹` onto `{(f y, k (f y))}`. -/
private theorem exists_smoothForm_of_proj_eq
    (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) (hproj : ∀ y, (S y).proj = y)
    {f k : M → M} (hU : ∀ y, (f y, k (f y)) ∈ U)
    (hS : ∀ y, S y = φ ⟨(f y, k (f y)), hU y⟩) :
    ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv θ x) ∈ V),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧ sectionMap θ = S := by
  have hSmk (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y (S y).snd = S y :=
    TotalSpace.ext (hproj y).symm HEq.rfl
  -- Read over its base point, `S` is a smooth section of `T*M`.
  let θ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm
    ⟨fun y ↦ (S y).snd, S.contMDiff.congr fun y ↦ hSmk y⟩
  have hθ (y : M) :
      TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) = S y := by
    simp only [θ, LinearEquiv.apply_symm_apply]
    exact hSmk y
  have hV (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) ∈ V := by
    rw [hθ, hS]
    exact (φ _).property
  refine ⟨θ, hV, fun y ↦ ?_, ContMDiffMap.ext hθ⟩
  have hpt : (⟨_, hV y⟩ : V) = φ ⟨(f y, k (f y)), hU y⟩ := Subtype.ext ((hθ y).trans (hS y))
  rw [hpt, φ.symm_apply_apply]

/-- For `k` close to the identity, the projection to `M` of the image under `φ` of the graph of `k`
is a diffeomorphism, depending continuously on `k` and tending to the identity. -/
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
  have hΓ₀ (x : M) : Γ ContMDiffMap.id x ∈ U := (hφ₀ x).1
  set g := compOpens (projMap φ) ContMDiffMap.id with hg
  -- At the identity, the graph is the diagonal, which `φ` sends to the zero section.
  have hg₀ : g (Γ ContMDiffMap.id) = (Diffeomorph.refl I M ∞).toContMDiffMap :=
    ContMDiffMap.ext fun x ↦ by
      rw [hg, compOpens_apply hΓ₀, projMap_apply]
      exact congrArg Bundle.TotalSpace.proj (hφ₀ x).2
  have hgt : Tendsto (fun k ↦ g (Γ k)) (𝓝 ContMDiffMap.id)
      (𝓝 (Diffeomorph.refl I M ∞).toContMDiffMap) :=
    hg₀ ▸ (continuousAt_compOpens (projMap φ) ContMDiffMap.id hΓ₀).tendsto.comp (hΓ.tendsto _)
  -- Near the identity, `g` is a diffeomorphism, which is chosen.
  have hD := hgt.eventually (eventually_exists_diffeomorph_coe_eq (Diffeomorph.refl I M ∞)
    (by simp))
  let D : C^∞⟮I, M; I, M⟯ → M ≃ₘ⟮I, I⟯ M := fun k ↦
    if h : ∃ D : M ≃ₘ⟮I, I⟯ M, ⇑D = ⇑(g (Γ k)) then h.choose else Diffeomorph.refl I M ∞
  have hDeq : ∀ᶠ k in 𝓝 ContMDiffMap.id, (D k).toContMDiffMap = g (Γ k) :=
    hD.mono fun k hk ↦ ContMDiffMap.ext fun x ↦ by
      simp only [D, dite_eq_left hk, coe_toContMDiffMap, hk.choose_spec]
  refine ⟨D, isEmbedding_toContMDiffMap.isInducing.tendsto_nhds_iff.2
    (hgt.congr' (hDeq.mono fun k hk ↦ hk.symm)), ?_⟩
  filter_upwards [(hΓ.tendsto _).eventually (ContMDiffMap.eventually_mapsTo isCompact_univ
    U.isOpen fun x _ ↦ hΓ₀ x), hDeq] with k hkU hk
  replace hkU (x : M) : (x, k x) ∈ U := hkU (mem_univ x)
  refine ⟨hkU, fun x ↦ ?_⟩
  rw [← coe_toContMDiffMap, hk, hg, compOpens_apply hkU, projMap_apply]
  -- `Γ k x` is the pair `(x, k x)` by definition.
  rfl

/-- **Maps near the identity are read in the Weinstein chart of the diagonal as small one-forms.**
Let `M` be a compact boundaryless manifold and let `φ : U ≃ V` be a chart from an open
neighbourhood of the diagonal of `M × M` to an open neighbourhood of the zero section of `T*M`,
sending `(x, x)` to the zero covector at `x`. Let `N` be a neighbourhood of the zero section in
the weak Whitney topology on the `C^∞` maps `M → T*M`. Then for every `C^∞` map `k : M → M`
close enough to the identity in the weak Whitney topology there are a one-form `θ`, whose graph
lies in `V` and, as a map `M → T*M`, in `N`, and a diffeomorphism `f` of `M` such that
`φ⁻¹(θ_x) = (f x, k (f x))`: the image of the graph of `θ` is the whole graph of `k`. Each `θ` is
determined by this property (`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_and_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {N : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN : N ∈ @nhds C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ _
      ⟨zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ),
        Bundle.contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)⟩) :
    ∀ᶠ k : C^∞⟮I, M; I, M⟯ in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (⟨fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x),
          (SmoothForm.degreeOneEquiv θ).contMDiff⟩ :
            C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) ∈ N := by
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
  have hΔ (x : M) : (ContMDiffMap.id.prodMk ContMDiffMap.id : C^∞⟮I, M; I.prod I, M × M⟯) x ∈ U :=
    (hφ₀ x).1
  have hT₀ : compOpens (imageMap φ) zeroSectionMap (ContMDiffMap.id.prodMk ContMDiffMap.id) =
      zeroSectionMap := ContMDiffMap.ext fun x ↦ by
    rw [compOpens_apply hΔ, imageMap_apply]
    exact (hφ₀ x).2
  have hTt := hT₀ ▸ (continuousAt_compOpens (imageMap φ) zeroSectionMap hΔ).tendsto.comp hFt
  filter_upwards [hD, hTt hN] with k ⟨hkU, hk⟩ hkN
  -- Over `y`, the covector is the image of the point of the graph of `k` over `f y = D⁻¹ y`.
  have hFU (y : M) : F k y ∈ U := hkU ((D k).symm y)
  obtain ⟨θ, hV, hgraph, hθ⟩ := φ.exists_smoothForm_of_proj_eq
    (compOpens (imageMap φ) zeroSectionMap (F k))
    (fun y ↦ by
      rw [compOpens_apply hFU, imageMap_apply]
      exact (hk ((D k).symm y)).symm.trans ((D k).apply_symm_apply y))
    (f := (D k).symm) (k := k) (fun y ↦ hkU _)
    -- `F k y` is the pair `((D k).symm y, k ((D k).symm y))` by definition.
    (fun y ↦ by rw [compOpens_apply hFU, imageMap_apply]; rfl)
  have hkN' : compOpens (imageMap φ) zeroSectionMap (F k) ∈ N := hkN
  rw [← hθ] at hkN'
  exact ⟨θ, hV, (D k).symm, hgraph, hkN'⟩

end Diffeomorph
