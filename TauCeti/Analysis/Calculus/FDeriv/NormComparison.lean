/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Norm comparisons passing to derivatives

If two differentiable maps `f` and `g` satisfy a local norm comparison
`‖f y - f x‖ ≤ A * ‖g y - g x‖` near `x` (within a set `s`), then their derivatives at `x`
satisfy the same comparison `‖f' k‖ ≤ A * ‖g' k‖` on every vector `k` in the tangent cone to `s`
at `x`. In particular, for Fréchet derivatives at `x`:

* `‖f'‖ ≤ A * ‖g'‖`, even without assuming differentiability of `f` when stated with `fderiv`;
* if `f'` is injective (with `F` a normed space), then so is `g'`;
* postcomposition by a map `g` that is `C`-Lipschitz on a set visited by `f` near `x` multiplies
  the norm of the derivative by at most `C`, without assuming differentiability of `g`;
* local norm preservation of increments passes to the derivative.

Conversely, a continuous linear map `M` within `r` of a derivative `φ'` at `x` approximates the
increments of `φ` near `x` (away from `x`) to within `r` times their length.

## Main results

* `HasFDerivWithinAt.norm_apply_le_mul_norm_apply`, `HasFDerivAt.norm_apply_le_mul_norm_apply`:
  a norm comparison of increments passes to the derivatives.
* `HasFDerivAt.injective_of_eventually_norm_sub_le`: a local norm bound
  `‖g y - g x‖ ≤ A * ‖f y - f x‖` transfers injectivity from `g'` to `f'`.
* `HasFDerivWithinAt.norm_apply_eq_of_eventually_norm_sub_eq`,
  `HasFDerivAt.norm_apply_eq_of_eventually_norm_sub_eq`,
  `DifferentiableAt.norm_fderiv_apply_eq_of_eventually_norm_sub_eq`: local norm preservation of
  increments passes to the derivative.
* `HasFDerivAt.norm_le_mul_norm`, `DifferentiableAt.norm_fderiv_le_mul_norm_fderiv`: a local norm
  comparison passes to operator norms of derivatives.
* `LipschitzOnWith.norm_fderiv_comp_le`, `LipschitzWith.norm_fderiv_comp_le`: postcomposition by a
  Lipschitz map.
* `HasFDerivWithinAt.eventually_norm_sub_sub_apply_lt`,
  `HasFDerivAt.eventually_norm_sub_sub_apply_lt`: conversely, a continuous linear map `M` within
  `r` of the derivative approximates the increments of `φ` near `x` to within `r` times their
  length.
-/

public section

open Filter Topology
open scoped NNReal

section TVS

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A norm comparison `‖f y - f x‖ ≤ A * ‖g y - g x‖` near `x` within `s` passes to the
derivatives `f'` and `g'` at `x` along every vector in the tangent cone to `s` at `x`. -/
theorem HasFDerivWithinAt.norm_apply_le_mul_norm_apply {f : E → F} {f' : E →L[𝕜] F}
    {g : E → G} {g' : E →L[𝕜] G} {s : Set E} {x : E}
    (hf : HasFDerivWithinAt f f' s x) (hg : HasFDerivWithinAt g g' s x) {A : ℝ}
    (h : ∀ᶠ y in 𝓝[s] x, ‖f y - f x‖ ≤ A * ‖g y - g x‖) {k : E}
    (hk : k ∈ tangentConeAt 𝕜 s x) :
    ‖f' k‖ ≤ A * ‖g' k‖ := by
  obtain ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hk
  have hlim : Tendsto (fun n ↦ x + d n) l (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  refine le_of_tendsto_of_tendsto (hf.lim hd₀ hds hcd).norm ((hg.lim hd₀ hds hcd).norm.const_mul A)
    ?_
  filter_upwards [hlim.eventually h] with n hn
  rw [norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

/-- A norm comparison `‖f y - f x‖ ≤ A * ‖g y - g x‖` near `x` passes to the derivatives `f'` and
`g'` at `x`. -/
theorem HasFDerivAt.norm_apply_le_mul_norm_apply {f : E → F} {f' : E →L[𝕜] F}
    {g : E → G} {g' : E →L[𝕜] G} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) {A : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ A * ‖g y - g x‖) (k : E) :
    ‖f' k‖ ≤ A * ‖g' k‖ :=
  hf.hasFDerivWithinAt.norm_apply_le_mul_norm_apply hg.hasFDerivWithinAt
    (by rwa [nhdsWithin_univ]) (by simp)

/-- If `‖g y - g x‖ ≤ A * ‖f y - f x‖` near `x` and `g` has injective derivative `g'` at `x`, then
the derivative `f'` of `f` at `x` is also injective. -/
theorem HasFDerivAt.injective_of_eventually_norm_sub_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f : E → F} {f' : E →L[𝕜] F} {g : E → G} {g' : E →L[𝕜] G} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg' : Function.Injective g') {A : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖g y - g x‖ ≤ A * ‖f y - f x‖) :
    Function.Injective f' := by
  refine (injective_iff_map_eq_zero _).2 fun k hk ↦ hg' ?_
  have h0 := hg.norm_apply_le_mul_norm_apply hf h k
  rw [hk, norm_zero, mul_zero, norm_le_zero_iff] at h0
  rw [h0, map_zero]

end TVS

section Seminormed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If the increments of `φ` from `x` within `s` preserve norms near `x`, so does its derivative
`φ'` at `x` along every vector in the tangent cone to `s` at `x`. -/
theorem HasFDerivWithinAt.norm_apply_eq_of_eventually_norm_sub_eq {φ : E → F} {φ' : E →L[𝕜] F}
    {s : Set E} {x : E} (hφ : HasFDerivWithinAt φ φ' s x)
    (h : ∀ᶠ y in 𝓝[s] x, ‖φ y - φ x‖ = ‖y - x‖) {k : E} (hk : k ∈ tangentConeAt 𝕜 s x) :
    ‖φ' k‖ = ‖k‖ := by
  refine le_antisymm ?_ ?_
  · simpa using hφ.norm_apply_le_mul_norm_apply (hasFDerivWithinAt_id x s) (A := 1)
      (h.mono fun y hy ↦ by simp [hy]) hk
  · simpa using (hasFDerivWithinAt_id x s).norm_apply_le_mul_norm_apply hφ (A := 1)
      (h.mono fun y hy ↦ by simp [hy]) hk

/-- If the increments of `φ` from `x` preserve norms near `x`, so does its derivative `φ'` at
`x`. -/
theorem HasFDerivAt.norm_apply_eq_of_eventually_norm_sub_eq {φ : E → F} {φ' : E →L[𝕜] F} {x : E}
    (hφ : HasFDerivAt φ φ' x) (h : ∀ᶠ y in 𝓝 x, ‖φ y - φ x‖ = ‖y - x‖) (k : E) :
    ‖φ' k‖ = ‖k‖ :=
  hφ.hasFDerivWithinAt.norm_apply_eq_of_eventually_norm_sub_eq (by rwa [nhdsWithin_univ]) (by simp)

/-- If `φ` is differentiable at `x` and its increments from `x` preserve norms near `x`, its
Fréchet derivative at `x` preserves norms. -/
theorem DifferentiableAt.norm_fderiv_apply_eq_of_eventually_norm_sub_eq {φ : E → F} {x : E}
    (hφ : DifferentiableAt 𝕜 φ x) (h : ∀ᶠ y in 𝓝 x, ‖φ y - φ x‖ = ‖y - x‖) (k : E) :
    ‖fderiv 𝕜 φ x k‖ = ‖k‖ :=
  hφ.hasFDerivAt.norm_apply_eq_of_eventually_norm_sub_eq h k

/-- A norm comparison `‖f y - f x‖ ≤ A * ‖g y - g x‖` near `x` passes to the operator norms of
the derivatives `f'` and `g'` at `x`. -/
theorem HasFDerivAt.norm_le_mul_norm {f : E → F} {f' : E →L[𝕜] F} {g : E → G} {g' : E →L[𝕜] G}
    {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) {A : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ A * ‖g y - g x‖) :
    ‖f'‖ ≤ A * ‖g'‖ := by
  rcases le_or_gt 0 A with hA | hA
  · exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA (norm_nonneg _)) fun v ↦
      (hf.norm_apply_le_mul_norm_apply hg h v).trans <| by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (g'.le_opNorm v) hA
  · have hzero (v : E) : ‖f' v‖ = 0 ∧ ‖g' v‖ = 0 := by
      have hv := hf.norm_apply_le_mul_norm_apply hg h v
      have hgv : ‖g' v‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖g' v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have : A * ‖g' v‖ < 0 := mul_neg_of_neg_of_pos hA hpos
        exact not_lt_of_ge ((norm_nonneg _).trans hv) this
      have hfv : ‖f' v‖ = 0 := le_antisymm (by simpa [hgv] using hv) (norm_nonneg _)
      exact ⟨hfv, hgv⟩
    have hf'0 : ‖f'‖ = 0 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by simp [(hzero v).1]) (norm_nonneg _)
    have hg'0 : ‖g'‖ = 0 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by simp [(hzero v).2]) (norm_nonneg _)
    simp [hf'0, hg'0]

/-- A norm comparison `‖f y - f x‖ ≤ A * ‖g y - g x‖` near `x` passes to the operator norms of the
Fréchet derivatives at `x`, without assuming differentiability of `f`. -/
theorem DifferentiableAt.norm_fderiv_le_mul_norm_fderiv {f : E → F} {g : E → G} {x : E}
    (hg : DifferentiableAt 𝕜 g x) {A : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ A * ‖g y - g x‖) :
    ‖fderiv 𝕜 f x‖ ≤ A * ‖fderiv 𝕜 g x‖ := by
  by_cases hf : DifferentiableAt 𝕜 f x
  · exact hf.hasFDerivAt.norm_le_mul_norm hg.hasFDerivAt h
  · rw [fderiv_zero_of_not_differentiableAt hf, norm_zero]
    rcases le_or_gt 0 A with hA | hA
    · exact mul_nonneg hA (norm_nonneg _)
    · have hg0 : ∀ᶠ y in 𝓝 x, ‖g y - g x‖ ≤ 0 * ‖g y - g x‖ := h.mono fun y hy ↦ by
        simp only [zero_mul]
        by_contra hlt
        exact not_lt_of_ge ((norm_nonneg _).trans hy) (mul_neg_of_neg_of_pos hA (lt_of_not_ge hlt))
      have hng0 : ‖fderiv 𝕜 g x‖ = 0 := le_antisymm
        (by simpa using hg.hasFDerivAt.norm_le_mul_norm hg.hasFDerivAt hg0) (norm_nonneg _)
      simp [hng0]

/-- Postcomposition by a map `g` that is `C`-Lipschitz on a set `s` visited by `f` near `x`
multiplies the norm of the derivative at `x` by at most `C`. The outer map `g` need not be
differentiable, even at `f x`. -/
theorem LipschitzOnWith.norm_fderiv_comp_le {f : E → F} {g : F → G} {s : Set F} {C : ℝ≥0}
    (hg : LipschitzOnWith C g s) {x : E} (hf : DifferentiableAt 𝕜 f x)
    (hs : ∀ᶠ y in 𝓝 x, f y ∈ s) :
    ‖fderiv 𝕜 (g ∘ f) x‖ ≤ C * ‖fderiv 𝕜 f x‖ :=
  hf.norm_fderiv_le_mul_norm_fderiv <| hs.mono fun _ hy ↦ hg.norm_sub_le hy hs.self_of_nhds

/-- Postcomposition by a `C`-Lipschitz map multiplies the norm of the derivative by at most `C`.
The outer map need not be differentiable, even at the value of the inner map. -/
theorem LipschitzWith.norm_fderiv_comp_le {f : E → F} {g : F → G} {C : ℝ≥0}
    (hg : LipschitzWith C g) {x : E} (hf : DifferentiableAt 𝕜 f x) :
    ‖fderiv 𝕜 (g ∘ f) x‖ ≤ C * ‖fderiv 𝕜 f x‖ :=
  (lipschitzOnWith_univ.2 hg).norm_fderiv_comp_le hf (.of_forall fun _ ↦ trivial)

end Seminormed

section NormedDomain

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a continuous linear map `M` is within `r` of the derivative `φ'` of `φ` at `x` within `s`
in operator norm, then near `x` in `s \ {x}` it approximates the increments of `φ` to within `r`
times their length. -/
theorem HasFDerivWithinAt.eventually_norm_sub_sub_apply_lt {φ : E → F} {φ' : E →L[𝕜] F}
    {s : Set E} {x : E} (hφ : HasFDerivWithinAt φ φ' s x) {M : E →L[𝕜] F} {r : ℝ}
    (h : ‖φ' - M‖ < r) :
    ∀ᶠ y in 𝓝[s \ {x}] x, ‖φ y - φ x - M (y - x)‖ < r * ‖y - x‖ := by
  have hε : 0 < (r - ‖φ' - M‖) / 2 := half_pos (sub_pos.2 h)
  filter_upwards [nhdsWithin_mono x Set.sdiff_subset (hφ.isLittleO.def hε),
    self_mem_nhdsWithin] with y hy hyx
  have hy₀ : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.2)
  calc ‖φ y - φ x - M (y - x)‖ = ‖(φ y - φ x - φ' (y - x)) + (φ' - M) (y - x)‖ := by
        rw [sub_apply, sub_add_sub_cancel]
    _ ≤ (r - ‖φ' - M‖) / 2 * ‖y - x‖ + ‖φ' - M‖ * ‖y - x‖ :=
        norm_add_le_of_le hy ((φ' - M).le_opNorm _)
    _ = ((r + ‖φ' - M‖) / 2) * ‖y - x‖ := by ring
    _ < r * ‖y - x‖ := mul_lt_mul_of_pos_right (by linarith) hy₀

/-- If a continuous linear map `M` is within `r` of the derivative `φ'` of `φ` at `x` in operator
norm, then near `x`, but not at `x`, it approximates the increments of `φ` to within `r` times
their length. -/
theorem HasFDerivAt.eventually_norm_sub_sub_apply_lt {φ : E → F} {φ' : E →L[𝕜] F} {x : E}
    (hφ : HasFDerivAt φ φ' x) {M : E →L[𝕜] F} {r : ℝ} (h : ‖φ' - M‖ < r) :
    ∀ᶠ y in 𝓝[≠] x, ‖φ y - φ x - M (y - x)‖ < r * ‖y - x‖ := by
  simpa [Set.compl_eq_univ_sdiff] using hφ.hasFDerivWithinAt.eventually_norm_sub_sub_apply_lt h

end NormedDomain
