/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Topology.Algebra.Indicator

/-!
# The derivative of an indicator function

If a differentiable function `f` and its derivative vanish on the frontier of a set `s`, then the
indicator `s.indicator f` is differentiable, with derivative `s.indicator (fderiv 𝕜 f)`
(`Differentiable.hasFDerivAt_indicator`), and it is `C¹` when `f` is
(`ContDiff.indicator_of_fderiv_eq_zero`). For example the square of a `C¹` function vanishing on
the frontier of `s` can be cut off along `s`.

When the topological support of `f` misses the frontier of `s`, every order of smoothness is kept:
see `ContDiff.indicator_of_disjoint_frontier`.
-/

public section

open Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F}

/-- If `f` is differentiable and `f` and its derivative vanish on the frontier of `s`, then the
derivative of `s.indicator f` is `s.indicator (fderiv 𝕜 f)`. -/
theorem Differentiable.hasFDerivAt_indicator (hf : Differentiable 𝕜 f)
    (h₀ : ∀ x ∈ frontier s, f x = 0) (h₁ : ∀ x ∈ frontier s, fderiv 𝕜 f x = 0) (x : E) :
    HasFDerivAt (s.indicator f) (s.indicator (fderiv 𝕜 f) x) x := by
  by_cases hx : x ∈ frontier s
  · -- On the frontier `f y = o(y - x)`, and the indicator is smaller.
    have h := (hf x).hasFDerivAt
    rw [h₁ x hx, hasFDerivAt_iff_isLittleO, h₀ x hx] at h
    rw [indicator_apply_eq_zero.2 fun _ ↦ h₁ x hx, hasFDerivAt_iff_isLittleO,
      indicator_apply_eq_zero.2 fun _ ↦ h₀ x hx]
    simp only [sub_zero, zero_apply] at h ⊢
    exact (Asymptotics.isBigO_of_le _ fun y ↦ norm_indicator_le_norm_self f y).trans_isLittleO h
  by_cases hs : x ∈ s
  · have hnhds : s ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.1 (by_contra fun h ↦ hx ⟨subset_closure hs, h⟩)
    rw [indicator_of_mem hs]
    refine (hf x).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy using indicator_of_mem hy f
  · have hnhds : (closure s)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds
      fun h ↦ hx ⟨h, fun hi ↦ hs (interior_subset hi)⟩
    rw [indicator_of_notMem hs]
    refine (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy using indicator_of_notMem (fun h ↦ hy (subset_closure h)) f

/-- If `f` is `C¹` and `f` and its derivative vanish on the frontier of `s`, then `s.indicator f` is
`C¹`. -/
theorem ContDiff.indicator_of_fderiv_eq_zero (hf : ContDiff 𝕜 1 f)
    (h₀ : ∀ x ∈ frontier s, f x = 0) (h₁ : ∀ x ∈ frontier s, fderiv 𝕜 f x = 0) :
    ContDiff 𝕜 1 (s.indicator f) := by
  have h := (hf.differentiable one_ne_zero).hasFDerivAt_indicator h₀ h₁
  refine contDiff_one_iff_fderiv.2 ⟨fun x ↦ (h x).differentiableAt, ?_⟩
  rw [show fderiv 𝕜 (s.indicator f) = s.indicator (fderiv 𝕜 f) from funext fun x ↦ (h x).fderiv]
  exact (hf.continuous_fderiv one_ne_zero).indicator h₁
