/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.NormalForm.Relative
public import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Characterization
public import TauCeti.Examples.Analysis.Calculus.NormalForm.Theorem
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Checks of the relative normal form

These examples test the relative normal form `ContMDiffOn.exists_relativeNormalForm`.

* **The whole manifold.** For `P = N`, flattened by any chart onto `Z = ⊤` with complement
  `W = ⊥`, the transverse component of every derivative is a map into `⊥`, which has a
  generalized inverse. So every `C^n` map has a relative normal form with respect to `N`, in which
  the normal form part vanishes.
* **The graph of the square over a line.** For `t ↦ (t, t²)` from `ℝ` to `ℝ²`, the line
  `P = ℝ × {0}` flattened by the identity onto `Z = ℝ × {0}` with complement `W = {0} × ℝ`, and
  `t = 0`, the transverse component of the derivative is `0`. It has no continuous right inverse,
  so `t ↦ (t, t²)` is not transverse to `P` at `0`, but it has a generalized inverse, so the
  relative normal form applies. The preimage of `P` is `{0}`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Theorem 3.15.
-/

public section

noncomputable section

open Set Submodule ContinuousLinearMap TauCeti
open scoped Manifold

namespace TauCeti.RelativeNormalFormExample

/-! ### The whole manifold -/

section Top

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*}
  [TopologicalSpace H] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*}
  [TopologicalSpace G] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] {f : M → N} {s : Set M} {x : M}

/-- **The relative normal form with respect to the whole manifold.** Every `C^n` map, `1 ≤ n`,
has a relative normal form with respect to `P = N`, flattened by any chart `ψ` onto `Z = ⊤`. -/
theorem exists_relativeNormalForm_top [CompleteSpace E] (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) {ψ : PartialDiffeomorph J 𝓘(𝕜, E') N E' n}
    (hψx : f x ∈ ψ.source) :
    ∃ (κ : PartialDiffeomorph I 𝓘(𝕜, E) M E n) (ρ : PartialDiffeomorph J 𝓘(𝕜, E') N E' n)
      (A : AbstractNormalForm 𝕜 E (⊥ : Submodule 𝕜 E') n) (g : E → (⊤ : Submodule 𝕜 E')),
      x ∈ κ.source ∧ κ x = 0 ∧ HasMFDerivAt I 𝓘(𝕜, E) κ x (.id 𝕜 E) ∧ ρ (f x) = 0 ∧
      IsSliceChart ρ.toOpenPartialHomeomorph (⊤ : Submodule 𝕜 E') univ ∧
      MapsTo f κ.source ρ.source ∧ A.linear = 0 ∧ A.coimage = ⊥ ∧ A.cokernel = ⊤ ∧
      κ.target ⊆ A.source ∧ ContDiffOn 𝕜 n g κ.target ∧
      EqOn (ρ ∘ f ∘ κ.symm) (fun y ↦ (A y : E') + g y) κ.target := by
  -- Every chart is a slice chart of `N` onto `⊤`.
  have hψP : IsSliceChart ψ.toOpenPartialHomeomorph (⊤ : Submodule 𝕜 E') univ := by
    rw [top_coe, isSliceChart_univ_iff]
    exact subset_univ _
  -- The transverse component is a map into `⊥`, hence `0`.
  have hT : ((⊥ : Submodule 𝕜 E').projectionOntoL ⊤ isTopCompl_bot_top ∘L
      (mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x : E →L[𝕜] E')) = 0 :=
    Subsingleton.elim _ _
  have hC : ((⊥ : Submodule 𝕜 E').projectionOntoL ⊤ isTopCompl_bot_top ∘L
      (mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x : E →L[𝕜] E')).ker.IsTopCompl ⊥ := by
    rw [hT, toLinearMap_zero, LinearMap.ker_zero]
    exact isTopCompl_top_bot
  have hQ : (⊤ : Submodule 𝕜 (⊥ : Submodule 𝕜 E')).IsTopCompl
      ((⊥ : Submodule 𝕜 E').projectionOntoL ⊤ isTopCompl_bot_top ∘L
        (mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x : E →L[𝕜] E')).range := by
    rw [hT, toLinearMap_zero, LinearMap.range_zero]
    exact isTopCompl_top_bot
  obtain ⟨κ, ρ, A, g, hκx, hκ0, hκd, hρ0, hρP, hmaps, hA, hAC, hAQ, hκA, hg, heq⟩ :=
    hf.exists_relativeNormalForm hs hx hn (mem_univ (f x)) hψx isTopCompl_bot_top hψP
      (hT ▸ hasGeneralizedInverse_zero) hC hQ
  exact ⟨κ, ρ, A, g, hκx, hκ0, hκd, hρ0, hρP, hmaps, hA.trans hT, hAC, hAQ, hκA, hg, heq⟩

end Top

/-! ### The graph of the square over a line -/

section GraphSquare

open NormalFormTheoremExample

/-- The line `ℝ × {0}`, the range of `t ↦ (t, 0)`. -/
abbrev line : Submodule ℝ (ℝ × ℝ) := (inl ℝ ℝ ℝ).range

/-- The complementary line `{0} × ℝ`, the range of `t ↦ (0, t)`. -/
abbrev vline : Submodule ℝ (ℝ × ℝ) := (inr ℝ ℝ ℝ).range

/-- The identity of `ℝ²` as a chart. -/
def idChart (n : WithTop ℕ∞) : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) n :=
  (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toPartialDiffeomorph

variable {n : WithTop ℕ∞}

theorem coe_idChart : ⇑(idChart n) = id := by
  rw [idChart, ContinuousLinearEquiv.coe_toPartialDiffeomorph, ContinuousLinearEquiv.coe_refl']

theorem idChart_source : (idChart n).source = univ := by
  rw [idChart, ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv,
    Equiv.toPartialEquiv_source]

/-- The identity is a slice chart of the line `ℝ × {0}` onto itself. -/
theorem isSliceChart_idChart_line :
    IsSliceChart (idChart n).toOpenPartialHomeomorph (line : Set (ℝ × ℝ)) line := by
  refine isSliceChart_iff.2 fun y _ ↦ ?_
  rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_idChart, id]

/-- The derivative of `t ↦ (t, t²)` at `0`, read in the identity chart, is `t ↦ (t, 0)`. -/
theorem mfderiv_idChart_comp_graphSquare :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (idChart n ∘ fun t : ℝ ↦ (t, t ^ 2)) 0 = inl ℝ ℝ ℝ := by
  rw [coe_idChart, Function.id_comp]
  exact hasStrictFDerivAt_graphSquare.hasFDerivAt.hasMFDerivAt.mfderiv

/-- `t ↦ (t, 0)` takes values in `ℝ × {0}`, so its component in `{0} × ℝ` is `0`. -/
theorem projectionOntoL_comp_inl :
    vline.projectionOntoL line isTopCompl_range_inr_range_inl ∘L inl ℝ ℝ ℝ = 0 := by
  refine ContinuousLinearMap.ext fun t ↦ ?_
  rw [comp_apply, zero_apply, projectionOntoL_apply_eq_zero_iff]
  exact LinearMap.mem_range_self _ t

/-- The transverse component relative to `ℝ × {0}` of the derivative of `t ↦ (t, t²)` at `0` is
`0`. -/
theorem projectionOntoL_comp_mfderiv_graphSquare :
    vline.projectionOntoL line isTopCompl_range_inr_range_inl ∘L
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (idChart n ∘ fun t : ℝ ↦ (t, t ^ 2)) 0 = 0 := by
  rw [mfderiv_idChart_comp_graphSquare]
  exact projectionOntoL_comp_inl

/-- `t ↦ (t, t²)` is not transverse to `ℝ × {0}` at `0`: the transverse component of its
derivative has no continuous right inverse. -/
theorem not_hasRightInverse_projectionOntoL_comp_mfderiv_graphSquare :
    ¬ (vline.projectionOntoL line isTopCompl_range_inr_range_inl ∘L
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (idChart n ∘ fun t : ℝ ↦ (t, t ^ 2)) 0).HasRightInverse := by
  rw [projectionOntoL_comp_mfderiv_graphSquare]
  rintro ⟨S, hS⟩
  have h := congrArg Subtype.val (hS ⟨((0 : ℝ), (1 : ℝ)), LinearMap.mem_range_self _ 1⟩)
  rw [zero_apply, ZeroMemClass.coe_zero, Prod.ext_iff] at h
  exact one_ne_zero h.2.symm

/-- The preimage of `ℝ × {0}` under `t ↦ (t, t²)` is `{0}`. -/
theorem preimage_graphSquare_line :
    (fun t : ℝ ↦ (t, t ^ 2)) ⁻¹' (line : Set (ℝ × ℝ)) = {0} := by
  ext t
  rw [mem_preimage, SetLike.mem_coe, LinearMap.mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [coe_inl, LinearMap.inl_apply, Prod.ext_iff] at hu
    exact pow_eq_zero_iff (two_ne_zero) |>.1 hu.2.symm
  · rintro rfl
    exact ⟨0, by rw [map_zero, zero_pow two_ne_zero, Prod.zero_eq_mk]⟩

/-- **The relative normal form of `t ↦ (t, t²)` with respect to `ℝ × {0}`.** Although the map
is not transverse to the line at `0`, the transverse component of its derivative has a
generalized inverse, so it has a relative normal form there, whose normal form part has linear
part `0`. -/
theorem exists_relativeNormalForm_graphSquare (hn : 1 ≤ n) :
    ∃ (κ : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ n)
      (ρ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) n)
      (A : AbstractNormalForm ℝ ℝ vline n) (g : ℝ → line),
      (0 : ℝ) ∈ κ.source ∧ κ 0 = 0 ∧ HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) κ 0 (.id ℝ ℝ) ∧
      ρ (0, 0) = 0 ∧ IsSliceChart ρ.toOpenPartialHomeomorph (line : Set (ℝ × ℝ)) line ∧
      MapsTo (fun t : ℝ ↦ (t, t ^ 2)) κ.source ρ.source ∧ A.linear = 0 ∧ A.coimage = ⊥ ∧
      A.cokernel = ⊤ ∧ κ.target ⊆ A.source ∧ ContDiffOn ℝ n g κ.target ∧
      EqOn (ρ ∘ (fun t : ℝ ↦ (t, t ^ 2)) ∘ κ.symm) (fun y ↦ (A y : ℝ × ℝ) + g y) κ.target := by
  have hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) n (fun t : ℝ ↦ (t, t ^ 2)) univ :=
    (contDiff_id.prodMk (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hT := projectionOntoL_comp_mfderiv_graphSquare (n := n)
  have hC : (vline.projectionOntoL line isTopCompl_range_inr_range_inl ∘L
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (idChart n ∘ fun t : ℝ ↦ (t, t ^ 2)) 0).ker.IsTopCompl ⊥ := by
    rw [hT, toLinearMap_zero, LinearMap.ker_zero]
    exact isTopCompl_top_bot
  have hQ : (⊤ : Submodule ℝ vline).IsTopCompl (vline.projectionOntoL line
      isTopCompl_range_inr_range_inl ∘L
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (idChart n ∘ fun t : ℝ ↦ (t, t ^ 2)) 0).range := by
    rw [hT, toLinearMap_zero, LinearMap.range_zero]
    exact isTopCompl_top_bot
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ (t, t ^ 2)) ⁻¹' (line : Set (ℝ × ℝ)) := by
    rw [preimage_graphSquare_line]
    exact mem_singleton 0
  obtain ⟨κ, ρ, A, g, hκx, hκ0, hκd, hρ0, hρP, hmaps, hA, hAC, hAQ, hκA, hg, heq⟩ :=
    hf.exists_relativeNormalForm isOpen_univ (mem_univ 0) hn h0 (idChart_source ▸ mem_univ _)
      isTopCompl_range_inr_range_inl isSliceChart_idChart_line (hT ▸ hasGeneralizedInverse_zero)
      hC hQ
  refine ⟨κ, ρ, A, g, hκx, hκ0, hκd, ?_, hρP, hmaps, hA.trans hT, hAC, hAQ, hκA, hg, heq⟩
  rwa [zero_pow two_ne_zero] at hρ0

end GraphSquare

end TauCeti.RelativeNormalFormExample
