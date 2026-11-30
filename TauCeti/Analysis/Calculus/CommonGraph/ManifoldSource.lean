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
A map `Φ : N → E × ℝ`, `C^n` near `y₀` with `1 ≤ n`, whose horizontal derivative
`v ↦ (dΦ_{y₀} v).1` is bijective at an interior point `y₀`, is near `y₀` the graph of a `C^n`
height over an open set of `E`: by the inverse function theorem on manifolds, the horizontal
component of `Φ` is a local
diffeomorphism at `y₀`, and the height is the vertical component of `Φ` composed with its local
inverse. This is `TauCeti.exists_isGraphPresentation_of_isInteriorPoint`.

For two maps at a common contact point, a transverse defining function orders their graph
heights when one image lies locally on one side of the other.

## Main declarations

* `TauCeti.exists_isGraphPresentation_of_isInteriorPoint`: the local graph presentation of a
  map out of a manifold at an interior point with bijective horizontal derivative, inside a
  given open set on which the map is smooth.
* `TauCeti.exists_isGraphPresentation_of_bijective`: the same on a boundaryless manifold.
* `TauCeti.exists_common_isGraphPresentation_le_of_isInteriorPoint`: an ordered common graph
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

/-- **Local graph presentation of a map out of a manifold.** Let `Φ : N → E × ℝ` be `C^n`
on an open set `U`, `1 ≤ n`, and `y₀ ∈ U` an interior point of `N` at which the horizontal
derivative is bijective. Then `Φ` maps an open neighbourhood `V ⊆ U` of `y₀` bijectively onto
the graph of a height `u`, `C^n` on the open image `D` of `V` in `E`. -/
theorem exists_isGraphPresentation_of_isInteriorPoint {Φ : N → WithLp 2 (E × ℝ)}
    {U : Set N} {y₀ : N} (hn : 1 ≤ n) (hU : IsOpen U) (hy₀U : y₀ ∈ U)
    (hΦ : ContMDiffOn J 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ U) (hy₀ : J.IsInteriorPoint y₀)
    (hbij : Bijective fun v : TangentSpace J y₀ ↦ (WithLp.ofLp (mvfderiv J Φ y₀ v)).1) :
    ∃ V ⊆ U, IsOpen V ∧ y₀ ∈ V ∧ ∃ D : Set E, IsOpen D ∧ ∃ u : E → ℝ,
      ContDiffOn ℝ n u D ∧ IsGraphPresentation Φ V D u := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  let π := WithLp.fstL 2 ℝ E ℝ
  let ν := WithLp.sndL 2 ℝ E ℝ
  set pr : N → E := fun y ↦ (Φ y).fst with hpr_def
  have hpr : ContMDiffOn J 𝓘(ℝ, E) n pr U := π.contMDiff.comp_contMDiffOn hΦ
  have hd (v : TangentSpace J y₀) :
      mfderiv J 𝓘(ℝ, E) pr y₀ v = (WithLp.ofLp (mvfderiv J Φ y₀ v)).1 :=
    π.mvfderiv_comp_apply ((hΦ.contMDiffAt (hU.mem_nhds hy₀U)).mdifferentiableAt hn0) v
  have hbij' : Bijective (mfderiv J 𝓘(ℝ, E) pr y₀) := (funext hd).symm ▸ hbij
  let L : E' ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective (mfderiv J 𝓘(ℝ, E) pr y₀ : E' →L[ℝ] E)
      (LinearMap.ker_eq_bot.mpr hbij'.1) (LinearMap.range_eq_top.mpr hbij'.2)
  have hL : ((L : E' →L[ℝ] E) : TangentSpace J y₀ →L[ℝ] TangentSpace 𝓘(ℝ, E) (pr y₀)) =
      mfderiv J 𝓘(ℝ, E) pr y₀ :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hloc : IsLocalDiffeomorphAt J 𝓘(ℝ, E) n pr y₀ :=
    isLocalDiffeomorphAt_of_mfderiv_eq (e := L) hpr hU hy₀U hy₀ hn hL
  let Ψ := hloc.localInverse
  have hu : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (fun k ↦ ν (Φ (Ψ k)))
      (Ψ.source ∩ Ψ ⁻¹' U) :=
    (ν.contMDiff.comp_contMDiffOn hΦ).comp
      (hloc.contMDiffOn_localInverse.mono inter_subset_left) inter_subset_right
  refine ⟨(Ψ.target ∩ U) ∩ pr ⁻¹' Ψ.source, fun y hy ↦ hy.1.2,
    (hpr.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (Ψ.open_target.inter hU) Ψ.open_source,
    ⟨⟨hloc.localInverse_mem_target, hy₀U⟩, hloc.localInverse_mem_source⟩, Ψ.source ∩ Ψ ⁻¹' U,
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage Ψ.open_source hU,
    fun k ↦ ν (Φ (Ψ k)), contMDiffOn_iff_contDiffOn.1 hu,
    ⟨?_, ?_, fun y hy ↦ ?_⟩⟩
  · intro a ha b hb hab
    rw [← hloc.localInverse_left_inv ha.1.1, ← hloc.localInverse_left_inv hb.1.1]
    exact congrArg Ψ hab
  · refine Subset.antisymm ?_ fun k hk ↦ ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨hy.2, ?_⟩
      rw [mem_preimage, ← hpr_def, hloc.localInverse_left_inv hy.1.1]
      exact hy.1.2
    · have hk' : pr (Ψ k) = k := hloc.localInverse_right_inv hk.1
      refine ⟨Ψ k, ⟨⟨Ψ.toPartialEquiv.map_source hk.1, hk.2⟩, ?_⟩, hk'⟩
      rw [mem_preimage, hk']
      exact hk.1
  · rw [← congrFun hpr_def y, hloc.localInverse_left_inv hy.1.1]
    exact (WithLp.sndL_apply 2 ℝ E ℝ (Φ y)).symm

/-- **Local graph presentation on a boundaryless manifold.** A map which is `C^n`, `1 ≤ n`,
on an open set and has bijective horizontal derivative at a point of that set presents a graph
on a smaller open neighbourhood, with `C^n` height over an open base. -/
theorem exists_isGraphPresentation_of_bijective [BoundarylessManifold J N]
    {Φ : N → WithLp 2 (E × ℝ)} {U : Set N} {y₀ : N}
    (hn : 1 ≤ n) (hU : IsOpen U) (hy₀U : y₀ ∈ U)
    (hΦ : ContMDiffOn J 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ U)
    (hbij : Bijective fun v : TangentSpace J y₀ ↦ (WithLp.ofLp (mvfderiv J Φ y₀ v)).1) :
    ∃ V ⊆ U, IsOpen V ∧ y₀ ∈ V ∧ ∃ D : Set E, IsOpen D ∧ ∃ u : E → ℝ,
      ContDiffOn ℝ n u D ∧ IsGraphPresentation Φ V D u :=
  exists_isGraphPresentation_of_isInteriorPoint hn hU hy₀U hΦ
    BoundarylessManifold.isInteriorPoint hbij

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
and `Φ₂ : N₂ → E × ℝ` be `C^n` on open sets `Uᵢ`, `1 ≤ n`, with bijective horizontal derivatives
at interior points `yᵢ ∈ Uᵢ`, and `Φ₁(y₁) = Φ₂(y₂)`. Suppose `ρ` is strictly differentiable
at the contact
point with derivative positive on the vertical direction. Near `y₁`, `Φ₁` takes values in
`{ρ ≤ 0}`. Near `y₂`, `Φ₂` takes values in `{ρ ≥ 0}`. Then there is an open set `D` containing
the horizontal coordinate of the contact point, and open neighbourhoods `Vᵢ ⊆ Uᵢ` of `yᵢ`
on which `Φᵢ` parametrizes the graph of a `C^n` height `uᵢ` over `D`, with `u₁ ≤ u₂` on `D`. -/
theorem exists_common_isGraphPresentation_le_of_isInteriorPoint
    {Φ₁ : N₁ → WithLp 2 (E × ℝ)} {Φ₂ : N₂ → WithLp 2 (E × ℝ)} {y₁ : N₁} {y₂ : N₂}
    {U₁ : Set N₁} {U₂ : Set N₂} (hn : 1 ≤ n) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hy₁U : y₁ ∈ U₁) (hy₂U : y₂ ∈ U₂)
    (hΦ₁ : ContMDiffOn J₁ 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ₁ U₁)
    (hΦ₂ : ContMDiffOn J₂ 𝓘(ℝ, WithLp 2 (E × ℝ)) n Φ₂ U₂) (hy₁ : J₁.IsInteriorPoint y₁)
    (hy₂ : J₂.IsInteriorPoint y₂)
    (hbij₁ : Bijective fun v : TangentSpace J₁ y₁ ↦ (WithLp.ofLp (mvfderiv J₁ Φ₁ y₁ v)).1)
    (hbij₂ : Bijective fun v : TangentSpace J₂ y₂ ↦ (WithLp.ofLp (mvfderiv J₂ Φ₂ y₂ v)).1)
    (hp : Φ₁ y₁ = Φ₂ y₂) {ρ : WithLp 2 (E × ℝ) → ℝ} {ρ' : WithLp 2 (E × ℝ) →L[ℝ] ℝ}
    (hρ : HasStrictFDerivAt ρ ρ' (Φ₁ y₁)) (hρv : 0 < ρ' (WithLp.toLp 2 (0, 1)))
    (hρ₁ : ∀ᶠ y in 𝓝 y₁, ρ (Φ₁ y) ≤ 0) (hρ₂ : ∀ᶠ y in 𝓝 y₂, 0 ≤ ρ (Φ₂ y)) :
    ∃ D : Set E, IsOpen D ∧ (WithLp.ofLp (Φ₁ y₁)).1 ∈ D ∧
      ∃ V₁ ⊆ U₁, IsOpen V₁ ∧ y₁ ∈ V₁ ∧ ∃ V₂ ⊆ U₂, IsOpen V₂ ∧ y₂ ∈ V₂ ∧
      ∃ u₁ u₂ : E → ℝ, ContDiffOn ℝ n u₁ D ∧ ContDiffOn ℝ n u₂ D ∧
        IsGraphPresentation Φ₁ V₁ D u₁ ∧ IsGraphPresentation Φ₂ V₂ D u₂ ∧
        ∀ y ∈ D, u₁ y ≤ u₂ y := by
  obtain ⟨W₁, hW₁ρ, hW₁, hy₁W₁⟩ := eventually_nhds_iff.mp hρ₁
  obtain ⟨W₂, hW₂ρ, hW₂, hy₂W₂⟩ := eventually_nhds_iff.mp hρ₂
  obtain ⟨V₁, hV₁U, hV₁, haV₁, D₁, hD₁, u₁, hu₁, hG₁⟩ :=
    exists_isGraphPresentation_of_isInteriorPoint hn (hU₁.inter hW₁) ⟨hy₁U, hy₁W₁⟩
      (hΦ₁.mono inter_subset_left) hy₁ hbij₁
  obtain ⟨V₂, hV₂U, hV₂, haV₂, D₂, hD₂, u₂, hu₂, hG₂⟩ :=
    exists_isGraphPresentation_of_isInteriorPoint hn (hU₂.inter hW₂) ⟨hy₂U, hy₂W₂⟩
      (hΦ₂.mono inter_subset_left) hy₂ hbij₂
  obtain ⟨D, hDsub, hD, haD, O₁, hO₁V, hO₁, haO₁, O₂, hO₂V, hO₂, haO₂, hG₁', hG₂', hle⟩ :=
    hG₁.exists_common_le hG₂ hV₁ hV₂ hD₁ hD₂ hu₁.continuousOn hu₂.continuousOn
      ((WithLp.continuous_fst 2 E ℝ).comp_continuousOn
        (hΦ₁.continuousOn.mono fun x hx ↦ (hV₁U hx).1))
      ((WithLp.continuous_fst 2 E ℝ).comp_continuousOn
        (hΦ₂.continuousOn.mono fun x hx ↦ (hV₂U hx).1))
      haV₁ haV₂ hp hρ hρv
      (fun x hx ↦ hW₁ρ x (hV₁U hx).2) (fun x hx ↦ hW₂ρ x (hV₂U hx).2)
  exact ⟨D, hD, haD, O₁, fun x hx ↦ (hV₁U (hO₁V hx)).1, hO₁, haO₁,
    O₂, fun x hx ↦ (hV₂U (hO₂V hx)).1, hO₂, haO₂, u₁, u₂,
    hu₁.mono (hDsub.trans inter_subset_left), hu₂.mono (hDsub.trans inter_subset_right),
    hG₁', hG₂', hle⟩

end Common

end TauCeti
