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
import TauCeti.Topology.Order.LocalExtr

/-!
# Unique differentiability on one side of a level set

Let `f` be a real function with nonzero derivative at `x`. Then `x` lies in the closure of
`{f x < f}`, and a set which contains all points of `{f x < f}` near `x` has unique derivatives at
`x`: its tangent cone contains the open half-space of the directions in which `f` increases.

The same holds at a corner. If `f` and `g` both increase in some common direction, then a set which
contains all points of `{f x < f} ∩ {g x < g}` near `x` has unique derivatives at `x`.

## Main results

* `HasFDerivAt.mem_closure_setOf_lt`: `x` lies in the closure of `{y | f x < f y}`.
* `HasFDerivAt.mem_tangentConeAt_of_eventually_lt_of_lt`: the tangent cone at `x` of a set which
  contains `{y | f x < f y ∧ g x < g y}` near `x` contains the directions `w` with `0 < f' w` and
  `0 < g' w`.
* `HasFDerivAt.uniqueDiffWithinAt_of_eventually_lt_of_lt`: unique differentiability at `x` of the
  sets which contain `{y | f x < f y ∧ g x < g y}` near `x`, if there is such a direction.
* `HasFDerivAt.mem_tangentConeAt_of_eventually_lt`: the tangent cone at `x` of a set which contains
  `{y | f x < f y}` near `x` contains the directions `w` with `0 < f' w`.
* `HasFDerivAt.uniqueDiffWithinAt_of_eventually_lt`: unique differentiability at `x` of the sets
  which contain `{y | f x < f y}` near `x`.
-/

public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
  {f' g' : E →L[ℝ] ℝ} {s : Set E} {x : E}

/-- A point where the derivative of a real function `f` is nonzero is a limit of points where `f` is
larger. -/
theorem HasFDerivAt.mem_closure_setOf_lt (hf : HasFDerivAt f f' x) (h₀ : f' ≠ 0) :
    x ∈ closure {y | f x < f y} :=
  TauCeti.mem_closure_setOfPred_lt_iff_not_isLocalMax.2 fun hmax ↦ h₀ (hmax.hasFDerivAt_eq_zero hf)

/-- If `s` contains the points of `{y | f x < f y ∧ g x < g y}` near `x`, then every direction `w`
with `0 < f' w` and `0 < g' w` lies in the tangent cone of `s` at `x`. -/
theorem HasFDerivAt.mem_tangentConeAt_of_eventually_lt_of_lt (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hs : ∀ᶠ y in 𝓝 x, f x < f y → g x < g y → y ∈ s) {w : E}
    (hfw : 0 < f' w) (hgw : 0 < g' w) : w ∈ tangentConeAt ℝ s x := by
  have hray : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hx : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have hlt {h : E → ℝ} {h' : E →L[ℝ] ℝ} (hh : HasFDerivAt h h' x) (hw : 0 < h' w) :
      ∀ᶠ τ : ℝ in 𝓝[>] 0, h x < h (x + τ • w) := by
    simpa only [Function.comp_apply, hx] using
      (hh.comp_hasDerivAt_of_eq 0 hray hx.symm).hasDerivWithinAt.eventually_nhdsGT_lt_of_pos hw
  have ht : Tendsto (fun τ : ℝ ↦ x + τ • w) (𝓝 0) (𝓝 x) := by
    simpa only [hx] using hray.continuousAt.tendsto
  refine tangentConeAt_mono_field (hray.mem_posTangentConeAt hx ?_)
  filter_upwards [hlt hf hfw, hlt hg hgw, mem_nhdsWithin_of_mem_nhds (ht.eventually hs)]
    with τ h₁ h₂ h₃ using h₃ h₁ h₂

/-- **Unique differentiability at a corner.** If some direction `w` satisfies `0 < f' w` and
`0 < g' w`, and `s` contains the points of `{y | f x < f y ∧ g x < g y}` near `x`, then derivatives
within `s` at `x` are unique. -/
theorem HasFDerivAt.uniqueDiffWithinAt_of_eventually_lt_of_lt (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (h₀ : ∃ w, 0 < f' w ∧ 0 < g' w)
    (hs : ∀ᶠ y in 𝓝 x, f x < f y → g x < g y → y ∈ s) : UniqueDiffWithinAt ℝ s x := by
  have hcone : {w | 0 < f' w ∧ 0 < g' w} ⊆ tangentConeAt ℝ s x := fun w hw ↦
    hf.mem_tangentConeAt_of_eventually_lt_of_lt hg hs hw.1 hw.2
  have hne : {w | 0 < f' w ∧ 0 < g' w}.Nonempty := h₀
  refine ⟨?_, mem_closure_of_nonempty_tangentConeAt (hne.mono hcone)⟩
  -- The span of the tangent cone contains the nonempty open cone `{0 < f'} ∩ {0 < g'}`.
  have hopen : IsOpen {w | 0 < f' w ∧ 0 < g' w} :=
    (isOpen_lt continuous_const f'.continuous).inter (isOpen_lt continuous_const g'.continuous)
  rw [Submodule.eq_top_of_nonempty_interior' _
    (hne.mono (interior_maximal (hcone.trans Submodule.subset_span) hopen))]
  exact dense_univ

/-- If `s` contains the points of `{y | f x < f y}` near `x`, then every direction `w` with
`0 < f' w` lies in the tangent cone of `s` at `x`. -/
theorem HasFDerivAt.mem_tangentConeAt_of_eventually_lt (hf : HasFDerivAt f f' x)
    (hs : ∀ᶠ y in 𝓝 x, f x < f y → y ∈ s) {w : E} (hw : 0 < f' w) :
    w ∈ tangentConeAt ℝ s x :=
  hf.mem_tangentConeAt_of_eventually_lt_of_lt hf (hs.mono fun _ h h' _ ↦ h h') hw hw

/-- **Unique differentiability on one side of a level set.** If the derivative of `f` at `x` is
nonzero and `s` contains the points of `{y | f x < f y}` near `x`, then derivatives within `s` at
`x` are unique. -/
theorem HasFDerivAt.uniqueDiffWithinAt_of_eventually_lt (hf : HasFDerivAt f f' x) (h₀ : f' ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, f x < f y → y ∈ s) : UniqueDiffWithinAt ℝ s x := by
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero h₀
  have hpos : 0 < f' (f' u • u) := by
    rw [map_smul, smul_eq_mul]
    exact mul_self_pos.2 hu
  exact hf.uniqueDiffWithinAt_of_eventually_lt_of_lt hf ⟨_, hpos, hpos⟩
    (hs.mono fun _ h h' _ ↦ h h')
