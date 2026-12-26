/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Derivatives of indicator functions

If `f` has derivative `f'` at `x` and, in case `x` lies on the frontier of `s`, both `f x` and `f'`
vanish, then the indicator `s.indicator f` is differentiable at `x`, with derivative `f'` if `x ∈ s`
and `0` otherwise (`HasFDerivAt.indicator`). So if a differentiable function `f` and its derivative
vanish on the whole frontier, `s.indicator f` has derivative `s.indicator (fderiv 𝕜 f)`
(`Differentiable.hasFDerivAt_indicator`). For a power `u ^ m` with `m > 1` it is enough that `u`
vanishes on the frontier (`HasFDerivAt.indicator_pow`).

The corresponding statements for `C¹` functions are `ContDiff.indicator_of_fderiv_eq_zero` and
`ContDiff.indicator_pow`.

The indicator may also be taken over the indices of a family. Let `f i` be a family of maps with
derivatives `f' i y` at every point `y`. Replacing both the maps and their derivatives by `0` for
the indices `i` outside a set `s` keeps the derivatives (`TauCeti.hasFDerivAt_indicator_apply`): for
`i ∈ s` nothing changes, and for `i ∉ s` the map is the constant `0`, with derivative `0`. This is
how data controlled only over `s` are extended to data controlled for every index.
-/

public section

open Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F}

/-- If `f` has derivative `f'` at `x`, and `f x` and `f'` vanish in case `x` is on the frontier of
`s`, then `s.indicator f` has derivative `f'` at `x` if `x ∈ s`, and `0` otherwise. -/
theorem HasFDerivAt.indicator {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x)
    (hx : x ∈ frontier s → f x = 0 ∧ f' = 0) :
    HasFDerivAt (s.indicator f) (s.indicator (fun _ ↦ f') x) x := by
  by_cases hxs : x ∈ frontier s
  · -- On the frontier `f y = o(y - x)`, and the indicator is smaller.
    obtain ⟨h₀, rfl⟩ := hx hxs
    rw [hasFDerivAt_iff_isLittleO, h₀] at hf
    rw [indicator_zero, hasFDerivAt_iff_isLittleO,
      indicator_apply_eq_zero.2 fun _ ↦ h₀]
    simp only [sub_zero, zero_apply] at hf ⊢
    exact (Asymptotics.isBigO_of_le _ fun y ↦ norm_indicator_le_norm_self f y).trans_isLittleO hf
  by_cases hs : x ∈ s
  · have hnhds : s ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.1 (by_contra fun h ↦ hxs ⟨subset_closure hs, h⟩)
    rw [indicator_of_mem hs]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy using indicator_of_mem hy f
  · have hnhds : (closure s)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds
      fun h ↦ hxs ⟨h, fun hi ↦ hs (interior_subset hi)⟩
    rw [indicator_of_notMem hs]
    refine (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy using indicator_of_notMem (fun h ↦ hy (subset_closure h)) f

/-- If `u` has derivative `u'` at `x`, and `u x = 0` in case `x` is on the frontier of `s`, then for
`m > 1` the function `u ^ m` cut off along `s` has derivative `m u(x) ^ (m - 1) u'` at `x` if
`x ∈ s`, and `0` otherwise. -/
theorem HasFDerivAt.indicator_pow {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {u : E → 𝔸}
    {u' : E →L[𝕜] 𝔸} {x : E} {m : ℕ} (hu : HasFDerivAt u u' x) (hm : 1 < m)
    (hx : x ∈ frontier s → u x = 0) :
    HasFDerivAt (s.indicator fun y ↦ u y ^ m)
      (s.indicator (fun _ ↦ (m • u x ^ (m - 1)) • u') x) x :=
  (hu.pow m).indicator fun h ↦ by
    refine ⟨by simp [hx h, (zero_lt_one.trans hm).ne'], ?_⟩
    ext v
    simp [hx h, Nat.sub_ne_zero_of_lt hm]

/-- If `f` is differentiable and `f` and its derivative vanish on the frontier of `s`, then the
derivative of `s.indicator f` is `s.indicator (fderiv 𝕜 f)`. -/
theorem Differentiable.hasFDerivAt_indicator (hf : Differentiable 𝕜 f)
    (h₀ : ∀ x ∈ frontier s, f x = 0) (h₁ : ∀ x ∈ frontier s, fderiv 𝕜 f x = 0) (x : E) :
    HasFDerivAt (s.indicator f) (s.indicator (fderiv 𝕜 f) x) x := by
  have h := (hf x).hasFDerivAt.indicator (s := s) fun hx ↦ ⟨h₀ x hx, h₁ x hx⟩
  by_cases hs : x ∈ s <;> simpa [hs] using h

namespace TauCeti

/-- Replacing a family of maps `f i` and their derivatives `f' i y` by `0` for the indices `i ∉ s`
keeps the derivatives: if `f i` has derivative `f' i y` at `y` whenever `i ∈ s`, then
`s.indicator f i` has derivative `s.indicator f' i y` at `y`. -/
theorem hasFDerivAt_indicator_apply {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set ι}
    {f : ι → E → F} {f' : ι → E → E →L[𝕜] F} {i : ι} {y : E}
    (hf : i ∈ s → HasFDerivAt (f i) (f' i y) y) :
    HasFDerivAt (s.indicator f i) (s.indicator f' i y) y := by
  by_cases hi : i ∈ s
  · simpa only [indicator_of_mem hi] using hf hi
  · rw [indicator_of_notMem hi, indicator_of_notMem hi]
    exact hasFDerivAt_const 0 y

end TauCeti
