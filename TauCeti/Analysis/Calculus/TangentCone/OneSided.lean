/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Deriv
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Unique differentiability on one side of a level set

Let `f` be a real function with nonzero derivative at `x`. Then `x` lies in the closure of
`{f x < f}`, and a set which contains all points of `{f x < f}` near `x` has unique derivatives at
`x`: its tangent cone contains the open half-space of the directions in which `f` increases.

## Main results

* `HasFDerivAt.mem_closure_setOf_lt`: `x` lies in the closure of `{y | f x < f y}`.
* `HasFDerivAt.mem_tangentConeAt_of_eventually_lt`: the tangent cone at `x` of a set which contains
  `{y | f x < f y}` near `x` contains the directions `w` with `0 < f' w`.
* `HasFDerivAt.uniqueDiffWithinAt_of_eventually_lt`: unique differentiability at `x` of the sets
  which contain `{y | f x < f y}` near `x`.
-/

public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ}
  {s : Set E} {x : E}

/-- A point where the derivative of a real function `f` is nonzero is a limit of points where `f` is
larger. -/
theorem HasFDerivAt.mem_closure_setOf_lt (hf : HasFDerivAt f f' x) (h₀ : f' ≠ 0) :
    x ∈ closure {y | f x < f y} := by
  rw [mem_closure_iff_frequently]
  intro h
  have hmax : IsLocalMax f x := h.mono fun y hy ↦ not_lt.1 hy
  exact h₀ (hmax.hasFDerivAt_eq_zero hf)

/-- If `s` contains the points of `{y | f x < f y}` near `x`, then every direction `w` with
`0 < f' w` lies in the tangent cone of `s` at `x`. -/
theorem HasFDerivAt.mem_tangentConeAt_of_eventually_lt (hf : HasFDerivAt f f' x)
    (hs : ∀ᶠ y in 𝓝 x, f x < f y → y ∈ s) {w : E} (hw : 0 < f' w) :
    w ∈ tangentConeAt ℝ s x := by
  have hray : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hx : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have hlt := (hf.comp_hasDerivAt_of_eq 0 hray hx.symm).hasDerivWithinAt.eventually_nhdsGT_lt_of_pos
    hw
  have ht : Tendsto (fun τ : ℝ ↦ x + τ • w) (𝓝 0) (𝓝 x) := by
    simpa only [hx] using hray.continuousAt.tendsto
  refine tangentConeAt_mono_field (hray.mem_posTangentConeAt hx ?_)
  filter_upwards [hlt, mem_nhdsWithin_of_mem_nhds (ht.eventually hs)] with τ h₁ h₂
  exact h₂ (by simpa only [Function.comp_apply, hx] using h₁)

/-- **Unique differentiability on one side of a level set.** If the derivative of `f` at `x` is
nonzero and `s` contains the points of `{y | f x < f y}` near `x`, then derivatives within `s` at
`x` are unique. -/
theorem HasFDerivAt.uniqueDiffWithinAt_of_eventually_lt (hf : HasFDerivAt f f' x) (h₀ : f' ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, f x < f y → y ∈ s) : UniqueDiffWithinAt ℝ s x := by
  refine ⟨?_, ?_⟩
  · -- The span of the tangent cone contains the nonempty open half-space `{0 < f'}`.
    obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero h₀
    have hsub : {w | 0 < f' w} ⊆ (Submodule.span ℝ (tangentConeAt ℝ s x) : Set E) :=
      fun w hw ↦ Submodule.subset_span (hf.mem_tangentConeAt_of_eventually_lt hs hw)
    have hopen : IsOpen {w | 0 < f' w} := isOpen_lt continuous_const f'.continuous
    have hmem : f' u • u ∈ {w | 0 < f' w} := by
      rw [mem_ofPred_eq, map_smul, smul_eq_mul]
      exact mul_self_pos.2 hu
    rw [Submodule.eq_top_of_nonempty_interior' _ ⟨_, interior_maximal hsub hopen hmem⟩]
    exact dense_univ
  · refine mem_closure_iff_frequently.2 ?_
    exact ((mem_closure_iff_frequently.1 (hf.mem_closure_setOf_lt h₀)).and_eventually hs).mono
      fun y hy ↦ hy.2 hy.1
