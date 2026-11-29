/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CommonGraph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Graph presentations of maps out of manifolds

Let `E` be a Banach space and `N` a manifold with boundary or corners modelled on a Banach space.
A map `Φ : N → E × ℝ`, `C^n` with `1 ≤ n`, whose horizontal derivative `v ↦ (dΦ_{y₀} v).1` is
bijective at an interior point `y₀`, is near `y₀` the graph of a `C^n` height over an open set of
`E`: by the inverse function theorem on manifolds, the horizontal component of `Φ` is a local
diffeomorphism at `y₀`, and the height is the vertical component of `Φ` composed with its local
inverse. This is `TauCeti.exists_isGraphPresentation` for maps whose source is a manifold.

For two maps at a common contact point, a transverse defining function orders their graph
heights when one image lies locally on one side of the other.

## Main declarations

* `TauCeti.exists_isGraphPresentation_subset_of_isInteriorPoint`: the local graph presentation
  of a map out of a manifold at an interior point with bijective horizontal derivative, inside a
  given neighbourhood.
* `TauCeti.exists_isGraphPresentation_of_isInteriorPoint`: the same without the neighbourhood.
* `TauCeti.exists_isGraphPresentation_of_bijective`: the same on a boundaryless manifold.
* `TauCeti.exists_common_isGraphPresentation_of_le_of_isInteriorPoint`: an ordered common graph
  presentation for two maps that touch at interior points.
-/

public section

open Function Set Filter
open scoped Topology Manifold ContDiff

namespace TauCeti

section Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} [IsManifold J n N]

/-- **Local graph presentation of a map out of a manifold, inside a given neighbourhood.** Let
`Φ : N → E × ℝ` be `C^n`, `1 ≤ n`, and `y₀` an interior point of `N` at which the horizontal
derivative `v ↦ (dΦ_{y₀} v).1` is bijective, and `W` a neighbourhood of `y₀`. Then `Φ`
maps an open neighbourhood `V ⊆ W` of `y₀` bijectively onto the graph of a height `u`, `C^n` on
the open image `D` of `V` in `E`. -/
theorem exists_isGraphPresentation_subset_of_isInteriorPoint {Φ : N → WithLp 2 (E × ℝ)}
    (hn : 1 ≤ n) (hΦ : ContMDiff J 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ) {y₀ : N}
    (hy₀ : J.IsInteriorPoint y₀)
    (hbij : Bijective fun v : TangentSpace J y₀ ↦ (WithLp.ofLp (mvfderiv J Φ y₀ v)).1)
    {W : Set N} (hW : W ∈ 𝓝 y₀) :
    ∃ V ⊆ W, IsOpen V ∧ y₀ ∈ V ∧ ∃ D : Set E, IsOpen D ∧ ∃ u : E → ℝ,
      ContDiffOn ℝ n u D ∧ IsGraphPresentation Φ V D u := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  let π : WithLp 2 (E × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  let ν : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ E ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  set pr : N → E := fun y ↦ (WithLp.ofLp (Φ y)).1 with hpr_def
  have hpr : ContMDiff J 𝓘(ℝ, E) n pr := π.contMDiff.comp hΦ
  have hd (v : TangentSpace J y₀) :
      mfderiv J 𝓘(ℝ, E) pr y₀ v = (WithLp.ofLp (mvfderiv J Φ y₀ v)).1 :=
    π.mvfderiv_comp_apply (hΦ.mdifferentiable hn0 y₀) v
  have hbij' : Bijective (mfderiv J 𝓘(ℝ, E) pr y₀) := (funext hd).symm ▸ hbij
  let L : E' ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective (mfderiv J 𝓘(ℝ, E) pr y₀ : E' →L[ℝ] E)
      (LinearMap.ker_eq_bot.mpr hbij'.1) (LinearMap.range_eq_top.mpr hbij'.2)
  have hL : ((L : E' →L[ℝ] E) : TangentSpace J y₀ →L[ℝ] TangentSpace 𝓘(ℝ, E) (pr y₀)) =
      mfderiv J 𝓘(ℝ, E) pr y₀ :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hloc : IsLocalDiffeomorphAt J 𝓘(ℝ, E) n pr y₀ :=
    isLocalDiffeomorphAt_of_mfderiv_eq (e := L) hpr.contMDiffOn isOpen_univ (mem_univ y₀) hy₀ hn
      hL
  let Ψ := hloc.localInverse
  have hu : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (fun k ↦ ν (Φ (Ψ k))) Ψ.source :=
    (ν.contMDiff.comp hΦ).comp_contMDiffOn hloc.contMDiffOn_localInverse
  obtain ⟨U, hUW, hU, hy₀U⟩ := mem_nhds_iff.mp hW
  refine ⟨(Ψ.target ∩ U) ∩ pr ⁻¹' Ψ.source, fun y hy ↦ hUW hy.1.2,
    (Ψ.open_target.inter hU).inter (Ψ.open_source.preimage hpr.continuous),
    ⟨⟨hloc.localInverse_mem_target, hy₀U⟩, hloc.localInverse_mem_source⟩, Ψ.source ∩ Ψ ⁻¹' U,
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage Ψ.open_source hU,
    fun k ↦ ν (Φ (Ψ k)), contMDiffOn_iff_contDiffOn.1 (hu.mono inter_subset_left),
    ⟨?_, ?_, fun y hy ↦ ?_⟩⟩
  · intro a ha b hb hab
    rw [← hloc.localInverse_left_inv ha.1.1, ← hloc.localInverse_left_inv hb.1.1]
    exact congrArg Ψ hab
  · refine Subset.antisymm ?_ fun k hk ↦ ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨hy.2, ?_⟩
      change Ψ (pr y) ∈ U
      rw [hloc.localInverse_left_inv hy.1.1]
      exact hy.1.2
    · have hk' : pr (Ψ k) = k := hloc.localInverse_right_inv hk.1
      refine ⟨Ψ k, ⟨⟨Ψ.toPartialEquiv.map_source hk.1, hk.2⟩, ?_⟩, hk'⟩
      change pr (Ψ k) ∈ Ψ.source
      rw [hk']
      exact hk.1
  · change (WithLp.ofLp (Φ y)).2 = ν (Φ (Ψ (pr y)))
    rw [hloc.localInverse_left_inv hy.1.1]
    rfl

/-- **Local graph presentation of a map out of a manifold.** Let `Φ : N → E × ℝ` be `C^n`,
`1 ≤ n`, and `y₀` an interior point of `N` at which the horizontal derivative
`v ↦ (dΦ_{y₀} v).1` is bijective. Then `Φ` maps an open neighbourhood `V` of `y₀` bijectively
onto the graph of a height `u`, `C^n` on the open image `D` of `V` in `E`. -/
theorem exists_isGraphPresentation_of_isInteriorPoint {Φ : N → WithLp 2 (E × ℝ)}
    (hn : 1 ≤ n) (hΦ : ContMDiff J 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ) {y₀ : N}
    (hy₀ : J.IsInteriorPoint y₀)
    (hbij : Bijective fun v : TangentSpace J y₀ ↦ (WithLp.ofLp (mvfderiv J Φ y₀ v)).1) :
    ∃ V : Set N, IsOpen V ∧ y₀ ∈ V ∧ ∃ D : Set E, IsOpen D ∧ ∃ u : E → ℝ,
      ContDiffOn ℝ n u D ∧ IsGraphPresentation Φ V D u := by
  obtain ⟨V, -, hV, hy₀V, D, hD, u, hu, hG⟩ :=
    exists_isGraphPresentation_subset_of_isInteriorPoint hn hΦ hy₀ hbij univ_mem
  exact ⟨V, hV, hy₀V, D, hD, u, hu, hG⟩

/-- **Local graph presentation of a map out of a boundaryless manifold.** Let `Φ : N → E × ℝ` be
`C^n`, `1 ≤ n`, with bijective horizontal derivative at `y₀`. Then `Φ` maps an open
neighbourhood `V` of `y₀` bijectively onto the graph of a height `u`, `C^n` on the open image `D`
of `V` in `E`. -/
theorem exists_isGraphPresentation_of_bijective [BoundarylessManifold J N]
    {Φ : N → WithLp 2 (E × ℝ)} (hn : 1 ≤ n) (hΦ : ContMDiff J 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ)
    {y₀ : N}
    (hbij : Bijective fun v : TangentSpace J y₀ ↦ (WithLp.ofLp (mvfderiv J Φ y₀ v)).1) :
    ∃ V : Set N, IsOpen V ∧ y₀ ∈ V ∧ ∃ D : Set E, IsOpen D ∧ ∃ u : E → ℝ,
      ContDiffOn ℝ n u D ∧ IsGraphPresentation Φ V D u :=
  exists_isGraphPresentation_of_isInteriorPoint hn hΦ BoundarylessManifold.isInteriorPoint hbij

end Single

section Common

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  {n : ℕ∞ω} [IsManifold J₁ n N₁] [IsManifold J₂ n N₂]

/-- **Common graph presentation of two touching maps out of manifolds.** Let `Φ₁ : N₁ → E × ℝ`
and `Φ₂ : N₂ → E × ℝ` be `C^n`, `1 ≤ n`, with bijective horizontal derivatives at interior points
`y₁` and `y₂`, and `Φ₁(y₁) = Φ₂(y₂)`. Suppose `ρ` is strictly differentiable at the contact
point with derivative positive on the vertical direction. Near `y₁`, `Φ₁` takes values in
`{ρ ≤ 0}`. Near `y₂`, `Φ₂` takes values in `{ρ ≥ 0}`. Then there is an open set `D` containing
the horizontal coordinate of the contact point, and open neighbourhoods `Vᵢ` of `yᵢ` on which
`Φᵢ` parametrizes the graph of a `C^n` height `uᵢ` over `D`, with `u₁ ≤ u₂` on `D`. -/
theorem exists_common_isGraphPresentation_of_le_of_isInteriorPoint
    {Φ₁ : N₁ → WithLp 2 (E × ℝ)} {Φ₂ : N₂ → WithLp 2 (E × ℝ)} {y₁ : N₁} {y₂ : N₂}
    (hn : 1 ≤ n) (hΦ₁ : ContMDiff J₁ 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ₁)
    (hΦ₂ : ContMDiff J₂ 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ₂) (hy₁ : J₁.IsInteriorPoint y₁)
    (hy₂ : J₂.IsInteriorPoint y₂)
    (hbij₁ : Bijective fun v : TangentSpace J₁ y₁ ↦ (WithLp.ofLp (mvfderiv J₁ Φ₁ y₁ v)).1)
    (hbij₂ : Bijective fun v : TangentSpace J₂ y₂ ↦ (WithLp.ofLp (mvfderiv J₂ Φ₂ y₂ v)).1)
    (hp : Φ₁ y₁ = Φ₂ y₂) {ρ : WithLp 2 (E × ℝ) → ℝ} {ρ' : WithLp 2 (E × ℝ) →L[ℝ] ℝ}
    (hρ : HasStrictFDerivAt ρ ρ' (Φ₁ y₁)) (hρv : 0 < ρ' (WithLp.toLp 2 (0, 1)))
    (hρ₁ : ∀ᶠ y in 𝓝 y₁, ρ (Φ₁ y) ≤ 0) (hρ₂ : ∀ᶠ y in 𝓝 y₂, 0 ≤ ρ (Φ₂ y)) :
    ∃ D : Set E, IsOpen D ∧ (WithLp.ofLp (Φ₁ y₁)).1 ∈ D ∧
      ∃ V₁ : Set N₁, IsOpen V₁ ∧ y₁ ∈ V₁ ∧ ∃ V₂ : Set N₂, IsOpen V₂ ∧ y₂ ∈ V₂ ∧
      ∃ u₁ u₂ : E → ℝ, ContDiffOn ℝ n u₁ D ∧ ContDiffOn ℝ n u₂ D ∧
        IsGraphPresentation Φ₁ V₁ D u₁ ∧ IsGraphPresentation Φ₂ V₂ D u₂ ∧
        ∀ y ∈ D, u₁ y ≤ u₂ y := by
  obtain ⟨W₁, hW₁ρ, hW₁, hy₁W₁⟩ := eventually_nhds_iff.mp hρ₁
  obtain ⟨W₂, hW₂ρ, hW₂, hy₂W₂⟩ := eventually_nhds_iff.mp hρ₂
  obtain ⟨V₁, hV₁W, hV₁, haV₁, D₁, hD₁, u₁, hu₁, hG₁⟩ :=
    exists_isGraphPresentation_subset_of_isInteriorPoint hn hΦ₁ hy₁ hbij₁ (hW₁.mem_nhds hy₁W₁)
  obtain ⟨V₂, hV₂W, hV₂, haV₂, D₂, hD₂, u₂, hu₂, hG₂⟩ :=
    exists_isGraphPresentation_subset_of_isInteriorPoint hn hΦ₂ hy₂ hbij₂ (hW₂.mem_nhds hy₂W₂)
  set x₀ : E := (WithLp.ofLp (Φ₁ y₁)).1 with hx₀
  set t₀ : ℝ := (WithLp.ofLp (Φ₁ y₁)).2 with ht₀
  have hx₀₂ : (WithLp.ofLp (Φ₂ y₂)).1 = x₀ := by rw [hx₀, hp]
  have hx₀D₁ : x₀ ∈ D₁ := hG₁.mapsTo haV₁
  have hx₀D₂ : x₀ ∈ D₂ := hx₀₂ ▸ hG₂.mapsTo haV₂
  have hu₁₀ : u₁ x₀ = t₀ := (hG₁.snd_eq y₁ haV₁).symm
  have hu₂₀ : u₂ x₀ = t₀ := by
    rw [← hx₀₂]
    change u₂ (Φ₂ y₂).fst = (Φ₁ y₁).snd
    rw [← hG₂.snd_eq y₂ haV₂, hp]
  have hD : IsOpen (D₁ ∩ D₂) := hD₁.inter hD₂
  have hx₀D : x₀ ∈ D₁ ∩ D₂ := ⟨hx₀D₁, hx₀D₂⟩
  have hρ₁' := hG₁.forall_graph_of_forall (P := fun z ↦ ρ z ≤ 0)
    fun x hx ↦ hW₁ρ x (hV₁W hx)
  have hρ₂' := hG₂.forall_graph_of_forall (P := fun z ↦ 0 ≤ ρ z)
    fun x hx ↦ hW₂ρ x (hV₂W hx)
  have hρp : HasStrictFDerivAt ρ ρ' (WithLp.toLp 2 (x₀, t₀)) := hρ
  have hle := eventually_le_of_hasStrictFDerivAt hρp hρv
    ((hu₁.continuousOn.continuousAt (hD₁.mem_nhds hx₀D₁)))
    ((hu₂.continuousOn.continuousAt (hD₂.mem_nhds hx₀D₂))) hu₁₀ hu₂₀
    (eventually_of_mem (hD₁.mem_nhds hx₀D₁) hρ₁') (eventually_of_mem (hD₂.mem_nhds hx₀D₂) hρ₂')
  obtain ⟨O, hOle, hO, hx₀O⟩ := eventually_nhds_iff.mp hle
  let D := (D₁ ∩ D₂) ∩ O
  have hDo : IsOpen D := hD.inter hO
  have hcont₁ := (WithLp.continuous_fst 2 E ℝ).comp hΦ₁.continuous
  have hcont₂ := (WithLp.continuous_fst 2 E ℝ).comp hΦ₂.continuous
  refine ⟨D, hDo, ⟨hx₀D, hx₀O⟩,
    V₁ ∩ (fun x ↦ (WithLp.ofLp (Φ₁ x)).1) ⁻¹' D, hV₁.inter (hDo.preimage hcont₁),
    ⟨haV₁, hx₀D, hx₀O⟩,
    V₂ ∩ (fun x ↦ (WithLp.ofLp (Φ₂ x)).1) ⁻¹' D, hV₂.inter (hDo.preimage hcont₂),
    ⟨haV₂, by rw [mem_preimage, hx₀₂]; exact ⟨hx₀D, hx₀O⟩⟩,
    u₁, u₂, hu₁.mono fun y hy ↦ hy.1.1, hu₂.mono fun y hy ↦ hy.1.2,
    hG₁.restrict fun y hy ↦ hy.1.1, hG₂.restrict fun y hy ↦ hy.1.2,
    fun y hy ↦ hOle y hy.2⟩

end Common

end TauCeti
