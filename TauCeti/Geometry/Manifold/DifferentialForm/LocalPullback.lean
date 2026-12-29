/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Localized pullbacks of differential forms

Let `g : M → F` be a smooth map from a manifold to a normed space and `a` a smooth function on `M`.
This file studies the linear map `ζ ↦ a g^* ζ` from the forms on `F` to the forms on `M`
(`TauCeti.SmoothForm.localPullback`). Typically `g` is a globally defined smooth map which agrees
with a chart of `M` on the support of the cutoff `a`; then all forms supported in a small ball of
the chart are localized pullbacks, which reduces statements about them to forms on the vector space
`F`.

## Main definitions

* `TauCeti.SmoothForm.localPullback`: the linear map `ζ ↦ a g^* ζ`.

## Main results

* `TauCeti.SmoothForm.mextDerivₗ_localPullback`: `d (a g^* ζ) = a g^* dζ`, when near every point `a`
  is constant with value `0` or `1`, or `g^* ζ` vanishes.
* `TauCeti.SmoothForm.localPullback_mpullback`: localized pullbacks compose with pullbacks.
* `TauCeti.SmoothForm.exists_localPullback_eq`: a form on a compact manifold supported in a ball of
  a chart where `a = 1` is a localized pullback of a form supported in this ball.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The localized pullback `ζ ↦ a g^* ζ`, for a smooth function `a` and a smooth map `g` into a
normed space, as a linear map on smooth forms. -/
def localPullback (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯) (k : ℕ) :
    SmoothForm 𝓘(ℝ, F) F ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ k :=
  funSMulₗ a ∘ₗ mpullback g g.contMDiff

variable {a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯}

/-- The value of a localized pullback at a point. -/
theorem localPullback_apply (ζ : SmoothForm 𝓘(ℝ, F) F ℝ k) (y : M) :
    (localPullback a g k ζ).val y = a y • TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) g ζ.val y := by
  rw [localPullback, LinearMap.comp_apply, coe_funSMulₗ, coe_mpullback]

/-- A localized pullback is supported in the support of the cutoff. -/
theorem tsupport_localPullback_subset (ζ : SmoothForm 𝓘(ℝ, F) F ℝ k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (localPullback a g k ζ).val ⊆ tsupport a :=
  tsupport_funSMulₗ_subset_left a (mpullback g g.contMDiff ζ)

/-- **The exterior derivative of a localized pullback.** If near every point the function `a` is
constant with value `0` or `1`, or `ζ` vanishes near the image under `g`, then
`d (a g^* ζ) = a g^* dζ`. -/
theorem mextDerivₗ_localPullback {ζ : SmoothForm 𝓘(ℝ, F) F ℝ k}
    (h : ∀ y, a =ᶠ[𝓝 y] 0 ∨ a =ᶠ[𝓝 y] 1 ∨ ∀ᶠ z in 𝓝 (g y), ζ.val z = 0) :
    mextDerivₗ 𝓘(ℝ, E) k (localPullback a g k ζ) =
      localPullback a g (k + 1) (mextDerivₗ 𝓘(ℝ, F) k ζ) := by
  have hd : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) g (mextDeriv ζ.val) =
      mextDeriv (TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) g ζ.val) := by
    have h := congrArg Subtype.val (mextDerivₗ_mpullback g g.contMDiff k ζ)
    simpa only [mextDerivₗ_apply, coe_mpullback] using h.symm
  refine Subtype.ext <| funext fun y ↦ ?_
  rw [localPullback_apply, mextDerivₗ_apply, mextDerivₗ_apply, hd]
  rcases h y with h | h | h
  · rw [mextDeriv_congr_of_eventuallyEq (η := 0) (h.mono fun z hz ↦ by
      rw [localPullback_apply, hz]; simp), h.self_of_nhds]
    simp
  · rw [mextDeriv_congr_of_eventuallyEq (η := TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) g ζ.val)
      (h.mono fun z hz ↦ by rw [localPullback_apply, hz]; simp), h.self_of_nhds]
    simp
  · have h0 := (g.contMDiff.continuous.tendsto y).eventually h
    rw [mextDeriv_congr_of_eventuallyEq (η := 0) (h0.mono fun z hz ↦ by
      rw [localPullback_apply, mpullback_apply_eq_zero hz]; simp),
      mextDeriv_congr_of_eventuallyEq (φ := TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) g ζ.val) (η := 0)
        (h0.mono fun z hz ↦ mpullback_apply_eq_zero hz)]
    simp

/-- The localized pullback along `g` of a pullback along `ψ` is the localized pullback along
`ψ ∘ g`: `a g^* (ψ^* ζ) = a (ψ ∘ g)^* ζ`. -/
theorem localPullback_mpullback {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯) (ψ : F → G)
    (hψ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ ψ) (ζ : SmoothForm 𝓘(ℝ, G) G ℝ k) :
    localPullback a g k (mpullback ψ hψ ζ) =
      localPullback a (ContMDiffMap.comp (⟨ψ, hψ⟩ : C^∞⟮𝓘(ℝ, F), F; 𝓘(ℝ, G), G⟯) g) k ζ := by
  refine Subtype.ext <| funext fun y ↦ ?_
  rw [localPullback_apply, localPullback_apply, coe_mpullback]
  congr 1
  exact (mpullback_comp_at (g.contMDiff.mdifferentiable (by simp) y)
    (hψ.mdifferentiable (by simp) _) ζ.val).symm

/-- **Transporting a form to a chart.** A form on a compact manifold supported in the source of the
chart `e` is read by `e` as a form on the model space, extended by zero off the image of the
support. -/
private theorem exists_eq_mpullback_symm [CompactSpace M] {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (hθ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val ⊆ e.source) :
    ∃ ζ : SmoothForm 𝓘(ℝ, E) E ℝ k,
      (∀ z ∈ e.target, ζ.val z = TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm θ.val z) ∧
      ∀ z ∉ e '' _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val, ζ.val z = 0 := by
  classical
  set T : Set M := _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val
  have heT : IsClosed (e '' T) :=
    ((isClosed_tsupport _).isCompact.image_of_continuousOn (e.continuousOn.mono hθ)).isClosed
  set ζ : RoughForm 𝓘(ℝ, E) E ℝ k := fun z ↦
    if z ∈ e.target then TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm θ.val z else 0
  have hζ1 (z : E) (hz : z ∈ e.target) :
      ζ z = TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm θ.val z := ite_eq_left hz
  have hζ0 (z : E) (hz : z ∉ e '' T) : ζ z = 0 := by
    by_cases hzt : z ∈ e.target
    · rw [hζ1 z hzt]
      exact mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport
        (α := E [⋀^Fin k]→L[ℝ] ℝ) fun h ↦ hz ⟨_, h, e.right_inv hzt⟩)
    · exact ite_eq_right hzt
  have hζ : IsSmoothForm 𝓘(ℝ, E) ∞ ζ := by
    refine isSmoothForm_modelSpace_iff.2 (contDiff_iff_contDiffAt.2 fun z ↦ ?_)
    by_cases hz : z ∈ e '' T
    · obtain ⟨y, hy, rfl⟩ := hz
      have hzt := e.map_source (hθ hy)
      refine ContDiffAt.congr_of_eventuallyEq (θ.isSmoothForm.contDiffAt_mpullback
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hzt))) ?_
      exact (e.open_target.eventually_mem hzt).mono hζ1
    · exact contDiffAt_const (c := (0 : E [⋀^Fin k]→L[ℝ] ℝ)) |>.congr_of_eventuallyEq
        ((heT.isOpen_compl.eventually_mem hz).mono hζ0)
  exact ⟨⟨ζ, hζ.mem_smoothBundleForms⟩, hζ1, hζ0⟩

/-- **Forms supported in a chart are localized pullbacks.** Let `g` agree with the chart `e` near
the points where `a` does not vanish. A form on a compact manifold supported in the ball of radius
`ρ` of the chart, where `a = 1`, is `a g^* ζ` for a form `ζ` which vanishes off the ball of radius
`ρ`. -/
theorem exists_localPullback_eq [CompactSpace M] {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), E⟯}
    (hg : ∀ y, a y ≠ 0 → y ∈ e.source ∧ g =ᶠ[𝓝 y] e) {ρ : ℝ} (θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (hθ : ∀ y ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val,
      y ∈ e.source ∧ ‖e y‖ ≤ ρ ∧ a y = 1) :
    ∃ ζ : SmoothForm 𝓘(ℝ, E) E ℝ k, (∀ z, ρ < ‖z‖ → ζ.val z = 0) ∧
      localPullback a g k ζ = θ := by
  have hθ0 (y : M) (hy : y ∉ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val) : θ.val y = 0 :=
    image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) hy
  obtain ⟨ζ, hζ1, hζ0⟩ := exists_eq_mpullback_symm he θ fun y hy ↦ (hθ y hy).1
  refine ⟨ζ, fun z hz ↦ hζ0 z ?_, Subtype.ext <| funext fun y ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact absurd (hθ y hy).2.1 (not_le.2 hz)
  rw [localPullback_apply]
  by_cases hy0 : a y = 0
  · rw [hy0, zero_smul, hθ0 y fun hy ↦ by simp [(hθ y hy).2.2] at hy0]
  obtain ⟨hye, hgy⟩ := hg y hy0
  have key : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) g ζ.val y = θ.val y := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e y :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt (by simp)
    have h3 : e.symm ∘ e =ᶠ[𝓝 y] id :=
      (e.open_source.eventually_mem hye).mono fun z hz ↦ e.left_inv hz
    rw [hgy.mpullback_eq, mpullback_apply_congr (hζ1 _ (e.map_source hye)),
      ← mpullback_comp_at h1 h2, h3.mpullback_eq, TauCeti.mpullback_id]
  by_cases hyT : y ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val
  · rw [(hθ y hyT).2.2, one_smul]
    exact key
  · refine (congrArg (a y • ·) key).trans ?_
    rw [hθ0 y hyT]
    simp

end TauCeti.SmoothForm
