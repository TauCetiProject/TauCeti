/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pulling back group-level moment maps along equivariant maps

Let a Lie group `G` act on `(M, σ)` with a group-level moment map `μ : M → 𝔤*`. If `f : N → M` is
a smooth `G`-equivariant map, then `μ ∘ f` is a group-level moment map for the pulled-back form
`f^* σ` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`): an equivariant map sends
fundamental vector fields to fundamental vector fields
(`TauCeti.mfderiv_fundamentalVectorField_of_map_smul`), so the infinitesimal moment map condition
pulls back (`TauCeti.SmoothTwoForm.IsMomentMap.mpullback`), and the defect of `μ ∘ f` is the
defect of `μ` along `f` (`TauCeti.momentDefect_comp`). In particular an equivariant
symplectomorphism `f`, for which `f^* σ = τ`, carries group-level moment maps of `(M, σ)` to those
of `(N, τ)`.

Conversely, moment maps on two manifolds can be compared through an equivariant map `Φ : Y → M`
whose differential carries `σ` to a form `θ` on `Y` at every point of an open set `s`, such as an
equivariant symplectomorphism between invariant open sets. Moment maps `μ` of `(M, σ)` and `μ'`
of `(Y, θ)` then satisfy `d⟨μ ∘ Φ - μ', ξ⟩ = 0` on `s`
(`TauCeti.SmoothTwoForm.IsMomentMap.mfderiv_apply_comp_sub_eq_zero`), so if `μ (Φ y) = μ' y` at
some `y ∈ s` the two agree on a neighbourhood of `y`
(`TauCeti.SmoothTwoForm.IsMomentMap.eventually_apply_comp_eq`).

## Main results

* `TauCeti.momentDefect_comp`: the defect of `μ ∘ f` at `(g, y)` is the defect of `μ` at
  `(g, f y)`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`: pullback of a group-level moment map
  along a smooth equivariant map.
* `TauCeti.SmoothTwoForm.IsMomentMap.eventually_apply_comp_eq`: moment maps matched by an
  equivariant map whose differential carries one form to the other agree near every point where
  they agree.

## References

* V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26.
* Jerrold Marsden and Tudor Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  Chapters 11 and 12 (momentum maps and their equivariance).
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace TauCeti

section Defect

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G] {M : Type*} [MulAction G M] {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- **The defect along an equivariant map.** If `f : N → M` is `G`-equivariant, the defect of
`μ ∘ f` at `(g, y)` is the defect of `μ` at `(g, f y)`. -/
theorem momentDefect_comp {N : Type*} [MulAction G N] {f : N → M}
    (hf : ∀ (g : G) (y : N), f (g • y) = g • f y) (g : G) (y : N) :
    momentDefect (μ ∘ f) g y = momentDefect μ g (f y) := by
  simp only [momentDefect_def, Function.comp_apply, hf]

end Defect

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

-- The tangent adjoint maps only need `C¹` Lie groups; `lieGroupOne` lowers the smoothness.
attribute [local instance] lieGroupOne

namespace IsEquivariantMomentMap

/-- **Pullback of a group-level moment map along an equivariant map.** If `f : N → M` is a smooth
`G`-equivariant map and `μ` is a group-level moment map for `σ`, then `μ ∘ f` is a group-level
moment map for the pullback `f^* σ`. In particular, an equivariant symplectomorphism carries
group-level moment maps to group-level moment maps. -/
theorem mpullback {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
    (h : σ.IsEquivariantMomentMap μ) {f : N → M} (hf : ContMDiff IN I' ∞ f)
    (hfg : ∀ (g : G) (y : N), f (g • y) = g • f y) :
    IsEquivariantMomentMap (SmoothForm.mpullback f hf σ) (μ ∘ f) where
  toIsMomentMap := h.toIsMomentMap.mpullback hf fun ξ y ↦ by
    simpa only [InfinitesimalAction.fundamental_apply] using
      mfderiv_fundamentalVectorField_of_map_smul (hf.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero) (hfg · y) ξ
  apply_smul g y := by rw [Function.comp_apply, Function.comp_apply, hfg, h.apply_smul]

end IsEquivariantMomentMap

namespace IsMomentMap

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [CompleteSpace EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold J ∞ Y] [MulAction G Y] [ContMDiffSMul I J ∞ G Y]
  {θ : SmoothTwoForm J Y} {μ' : Y → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Moment maps matched by an equivariant map have the same differential.** Let `μ` be a moment
map of `(M, σ)` and `μ'` one of `(Y, θ)` for the actions of `G` by fundamental vector fields, and
let `Φ : Y → M` be differentiable at `y`, equivariant at `y`, with differential carrying `σ` to
`θ` there. Then `d⟨μ ∘ Φ - μ', ξ⟩_y = 0` for every `ξ ∈ 𝔤`. -/
theorem mfderiv_apply_comp_sub_eq_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h' : θ.IsMomentMap (InfinitesimalAction.fundamental I G J Y) μ') {Φ : Y → M} {y : Y}
    (hΦ : MDifferentiableAt J I' Φ y) (hΦG : ∀ g : G, Φ (g • y) = g • Φ y)
    (hΦσ : ∀ v w : TangentSpace J y,
      σ.eval₂ (Φ y) (mfderiv J I' Φ y v) (mfderiv J I' Φ y w) = θ.eval₂ y v w)
    (ξ : GroupLieAlgebra I G) :
    mfderiv J 𝓘(ℝ) (fun z ↦ μ (Φ z) ξ - μ' z ξ) y = 0 := by
  have hμΦ : MDifferentiableAt J 𝓘(ℝ) (fun z ↦ μ (Φ z) ξ) y :=
    (h.mdifferentiableAt ξ (Φ y)).comp y hΦ
  -- `Φ` carries the fundamental vector field of `ξ` on `Y` to the one on `M`.
  have hgen : mfderiv J I' Φ y (InfinitesimalAction.fundamental I G J Y ξ y) =
      InfinitesimalAction.fundamental I G I' M ξ (Φ y) := by
    simpa only [InfinitesimalAction.fundamental_apply] using
      mfderiv_fundamentalVectorField_of_map_smul hΦ
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero) hΦG ξ
  rw [← mvfderiv_eq_zero_iff, mvfderiv_fun_sub hμΦ (h'.mdifferentiableAt ξ y), sub_eq_zero]
  ext v
  rw [← h'.eval₂_apply, ← hΦσ, hgen, h.eval₂_apply]
  exact mvfderiv_comp_apply y (h.mdifferentiableAt ξ (Φ y)) hΦ v

/-- **Moment maps matched by an equivariant map agree near a point where they agree.** Let `μ` be
a moment map of `(M, σ)` and `μ'` one of `(Y, θ)` for the actions of `G` by fundamental vector
fields, and let `Φ : Y → M` be differentiable on an open set `s`, equivariant at its points, with
differential carrying `σ` to `θ` there. If `μ (Φ y) = μ' y` at a point `y ∈ s`, then
`μ (Φ z) = μ' z` for all `z` near `y`. -/
theorem eventually_apply_comp_eq [FiniteDimensional ℝ E]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h' : θ.IsMomentMap (InfinitesimalAction.fundamental I G J Y) μ') {Φ : Y → M} {s : Set Y}
    (hs : IsOpen s) (hΦ : MDifferentiableOn J I' Φ s)
    (hΦG : ∀ y ∈ s, ∀ g : G, Φ (g • y) = g • Φ y)
    (hΦσ : ∀ y ∈ s, ∀ v w : TangentSpace J y,
      σ.eval₂ (Φ y) (mfderiv J I' Φ y v) (mfderiv J I' Φ y w) = θ.eval₂ y v w)
    {y : Y} (hy : y ∈ s) (hμ : μ (Φ y) = μ' y) : ∀ᶠ z in 𝓝 y, μ (Φ z) = μ' z := by
  have hd (z : Y) (hz : z ∈ s) : MDifferentiableAt J I' Φ z := hΦ.mdifferentiableAt (hs.mem_nhds hz)
  -- Each component of `μ ∘ Φ - μ'` is locally constant on `s`; compare on a basis of `𝔤`.
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hb (i : Fin (Module.finrank ℝ (GroupLieAlgebra I G))) :
      ∀ᶠ z in 𝓝 y, μ (Φ z) (b i) - μ' z (b i) = 0 := by
    filter_upwards [MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
      (f := fun z ↦ μ (Φ z) (b i) - μ' z (b i))
      (fun z hz ↦ (((h.mdifferentiableAt (b i) (Φ z)).comp z (hd z hz)).sub
        (h'.mdifferentiableAt (b i) z)).mdifferentiableWithinAt) hs
      (fun z hz ↦ mfderiv_apply_comp_sub_eq_zero h h' (hd z hz) (hΦG z hz) (hΦσ z hz) (b i))
      hy] with z hz
    rw [hz, hμ, sub_self]
  filter_upwards [Filter.eventually_all.2 hb] with z hz
  exact b.ext fun i ↦ sub_eq_zero.1 (hz i)

end IsMomentMap

end SmoothTwoForm

end TauCeti
