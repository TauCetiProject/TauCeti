/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-!
# Directional derivatives

If a map on a topological module with separately continuous addition and continuous scalar
multiplication has Fréchet derivative `L` at `x`, then its restriction `t ↦ f (x + t • v)` to the
line through `x` in the direction `v` has derivative `L v` at `0`
(`HasFDerivAt.hasDerivAt_add_smul_zero`). When the codomain is normed, this says that `f` has line
derivative `L v` at `x` along `v` (`HasFDerivAt.hasLineDerivAt'`).

For a function `f : 𝕜 → F` of one variable, the directional derivative in the direction `1` is
the ordinary derivative. This identifies the weak directional derivatives of
`TauCeti.HasWeakLineDerivOn` on the real line with one-variable derivatives.

Outside the topological support of a function on a topological module with separately continuous
addition and continuous scalar multiplication, its directional derivatives vanish. This is the
directional counterpart of Mathlib's `fderiv_of_notMem_tsupport`. Both results require no
differentiability hypothesis, which matters for Lipschitz functions.

Multiplying a function by a constant from a division semiring (acting continuously and commuting
with the base field), negating it, or composing it with a continuous linear equivalence acts in
the same way on its directional derivatives, again with no differentiability hypothesis
(`TauCeti.lineDeriv_const_smul`, `TauCeti.lineDeriv_neg_left`,
`ContinuousLinearEquiv.comp_lineDeriv`). Negation, composition with a continuous linear
equivalence and multiplication by a nonzero constant do not change which restrictions to lines are
differentiable; multiplication by `0` gives `0` on both sides. Where directional derivatives
exist, they add (`HasLineDerivAt.add`) and commute with every continuous linear map
(`ContinuousLinearMap.comp_hasLineDerivAt`).

A map with Fréchet derivative `L` at `w` that is affine near `0` along a line `s ↦ w + s • d`
satisfies `L d = y`, where `y` is the slope of that line (`HasFDerivAt.apply_eq_of_add_smul`,
`DifferentiableAt.fderiv_apply_eq_of_add_smul`); this needs only continuous scalar multiplication
and a `T₁` topology on the codomain. More generally, if a map with Fréchet derivative `L` at `x`
agrees near `0` along `t ↦ x + t • v` with a translate of a one-variable function having
derivative `g'` at `c`, then `L v = g'` in any Hausdorff codomain with separately continuous
addition and continuous scalar multiplication (`HasFDerivAt.apply_eq_of_hasDerivAt_add_smul`,
`DifferentiableAt.fderiv_apply_eq_of_hasDerivAt_add_smul`).

The derivative of the restriction of any function to a line is its directional derivative along
the line (`TauCeti.deriv_comp_add_smul_eq_lineDeriv`); where that directional derivative exists,
it is the derivative of the restriction (`HasLineDerivAt.hasDerivAt_add_smul`, and
`HasLineDerivWithinAt.hasDerivWithinAt_add_smul` for derivatives within a set). For a coordinate
line, `HasLineDerivAt.hasDerivAt_update` gives the derivative of the coordinate slice. A function
whose restriction to a line is a translate of a differentiable function of one variable has the
derivative of that function as its directional derivative (`HasDerivAt.hasLineDerivAt_of_add_smul`).

For a continuous function `g` with values in a real Banach space, the integral
`y ↦ ∫ₐᵇ g (y - t h) dt` of its translates has directional derivative `g (y - a h) - g (y - b h)` in
the direction `h`, by the fundamental theorem of calculus. On `[0, 1]` this is the segment average
`y ↦ ∫₀¹ g (y - t h) dt`, with directional derivative `g y - g (y - h)`.
-/

public section

open Filter Topology

namespace TauCeti

section TVS

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
  [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F]

/-- If `f` has Fréchet derivative `L` at `x`, then its restriction `t ↦ f (x + t • v)` to the
line through `x` in direction `v` has derivative `L v` at `0`. -/
theorem _root_.HasFDerivAt.hasDerivAt_add_smul_zero {f : E → F} {L : E →L[𝕜] F} {x : E}
    (hf : HasFDerivAt f L x) (v : E) :
    HasDerivAt (fun t : 𝕜 ↦ f (x + t • v)) (L v) 0 := by
  have ht : Tendsto (fun t : 𝕜 ↦ x + t • v) (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) 0 x (by simp)
  have h1 : (fun t : 𝕜 ↦ f (x + t • v) - f x - t • L v) =o[𝕜; 𝓝 0] (fun t : 𝕜 ↦ t • v) := by
    simpa [Function.comp_def, add_sub_cancel_left, map_smul] using hf.isLittleOTVS.comp_tendsto ht
  have h2 : (fun t : 𝕜 ↦ t • v) =O[𝕜; 𝓝 (0 : 𝕜)] (fun t : 𝕜 ↦ t) :=
    (ContinuousLinearMap.toSpanSingleton 𝕜 v).isBigOTVS_comp
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_iff_isLittleOTVS.2 ?_)
  simpa [sub_zero, zero_smul, add_zero] using h1.trans_isBigOTVS h2

/-- If `f` has Fréchet derivative `L` at `x`, `f (x + t • v) = g (c + t)` for every scalar `t`
near `0`, and `g` has derivative `g'` at `c`, then `L v = g'`. -/
theorem _root_.HasFDerivAt.apply_eq_of_hasDerivAt_add_smul [SeparatelyContinuousAdd F] [T2Space F]
    {f : E → F} {L : E →L[𝕜] F} {x v : E} {g : 𝕜 → F} {g' : F} {c : 𝕜}
    (hf : HasFDerivAt f L x) (hg : HasDerivAt g g' c)
    (h : ∀ᶠ t in 𝓝 (0 : 𝕜), f (x + t • v) = g (c + t)) : L v = g' := by
  -- `HasDerivAt` and `𝓝[≠] x` are by definition the filter forms used by `tendsto_slope`.
  have hL : Tendsto (slope (fun t : 𝕜 ↦ f (x + t • v)) 0) (𝓝[≠] 0) (𝓝 (L v)) :=
    HasDerivAtFilter.tendsto_slope (hf.hasDerivAt_add_smul_zero v)
  have hshift : Tendsto (fun t : 𝕜 ↦ c + t) (𝓝[≠] 0) (𝓝[≠] c) :=
    tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 0 c (by simp)).mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun t ht ↦ by simpa using ht⟩
  have hg' : Tendsto (slope (fun t : 𝕜 ↦ f (x + t • v)) 0) (𝓝[≠] 0) (𝓝 g') := by
    -- As above, `HasDerivAt` and `𝓝[≠] c` are definitionally the filter forms for `tendsto_slope`.
    refine ((HasDerivAtFilter.tendsto_slope hg).comp hshift).congr' ?_
    have h0 : f x = g c := by simpa using h.self_of_nhds
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    simp [slope_def_module, ht, h0]
  exact tendsto_nhds_unique hL hg'

/-- If `f` is differentiable at `x`, `f (x + t • v) = g (c + t)` for every scalar `t` near `0` and
`g` has derivative `g'` at `c`, then the derivative of `f` at `x` sends `v` to `g'`. -/
theorem _root_.DifferentiableAt.fderiv_apply_eq_of_hasDerivAt_add_smul
    [SeparatelyContinuousAdd F] [T2Space F]
    {f : E → F} {x v : E} {g : 𝕜 → F} {g' : F} {c : 𝕜}
    (hf : DifferentiableAt 𝕜 f x) (hg : HasDerivAt g g' c)
    (h : ∀ᶠ t in 𝓝 (0 : 𝕜), f (x + t • v) = g (c + t)) : fderiv 𝕜 f x v = g' :=
  hf.hasFDerivAt.apply_eq_of_hasDerivAt_add_smul hg h

/-- **A map that is affine along a line has the slope of that line as its derivative there.** If
`g` has Fréchet derivative `L` at `w` and `g (w + s • d) = g w + s • y` for every scalar `s` near
`0`, then `L d = y`. -/
theorem _root_.HasFDerivAt.apply_eq_of_add_smul [T1Space F]
    {g : E → F} {L : E →L[𝕜] F} {w d : E} {y : F} (hg : HasFDerivAt g L w)
    (h : ∀ᶠ s in 𝓝 (0 : 𝕜), g (w + s • d) = g w + s • y) : L d = y := by
  have hlim := ((hg.hasDerivAt_add_smul_zero d).hasFDerivAt.isLittleOTVS.tendsto_inv_smul).mono_left
    (nhdsWithin_le_nhds (s := {(0 : 𝕜)}ᶜ))
  have hconst : Tendsto (fun _ : 𝕜 ↦ y - L d) (𝓝[≠] (0 : 𝕜)) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with s hs hs0
    simp only [sub_zero, zero_smul, add_zero, ContinuousLinearMap.toSpanSingleton_apply, hs,
      add_sub_cancel_left, ← smul_sub, inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 hs0)]
  exact (sub_eq_zero.1 (tendsto_const_nhds_iff.1 hconst)).symm

/-- **A map that is affine along a line has the slope of that line as its derivative there.** If
`g` is differentiable at `w` and `g (w + s • d) = g w + s • y` for every scalar `s` near `0`, then
the derivative of `g` at `w` sends `d` to `y`. -/
theorem _root_.DifferentiableAt.fderiv_apply_eq_of_add_smul [T1Space F]
    {g : E → F} {w d : E} {y : F} (hg : DifferentiableAt 𝕜 g w)
    (h : ∀ᶠ s in 𝓝 (0 : 𝕜), g (w + s • d) = g w + s • y) : fderiv 𝕜 g w d = y :=
  hg.hasFDerivAt.apply_eq_of_add_smul h

end TVS

section LineDeriv

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The line `t ↦ x + t • v` has the derivative `v` at every point. -/
theorem hasDerivAt_add_smul (x v : F) (t : 𝕜) : HasDerivAt (fun t : 𝕜 ↦ x + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

/-- The directional derivative of a function of one variable in the direction `1` is its
derivative. No differentiability hypothesis is needed. -/
@[simp]
theorem lineDeriv_one {f : 𝕜 → F} {x : 𝕜} : lineDeriv 𝕜 f x 1 = deriv f x := by
  simp [lineDeriv, deriv_comp_const_add]

/-- Outside the topological support of `f`, every directional derivative of `f` vanishes. No
differentiability hypothesis is needed. -/
@[simp]
theorem lineDeriv_of_notMem_tsupport {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [SeparatelyContinuousAdd E] [ContinuousSMul 𝕜 E]
    {f : E → F} {x : E} (h : x ∉ tsupport f) (v : E) : lineDeriv 𝕜 f x v = 0 := by
  -- Near `t = 0`, the point `x + t • v` lies outside `tsupport f`, where `f` vanishes.
  have hzero : (fun t : 𝕜 => f (x + t • v)) =ᶠ[𝓝 0] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 h).comp_tendsto
      (Continuous.tendsto' (by fun_prop) 0 x (by simp))
  rw [lineDeriv, hzero.deriv_eq, deriv_const]

/-- If `f` has Fréchet derivative `L` at `x`, its derivative along `v` is `L v`.
This extends Mathlib's `HasFDerivAt.hasLineDerivAt` to domains without a norm. -/
theorem _root_.HasFDerivAt.hasLineDerivAt' {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [SeparatelyContinuousAdd E] [ContinuousSMul 𝕜 E]
    {f : E → F} {L : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f L x) (v : E) :
    HasLineDerivAt 𝕜 f (L v) x v :=
  -- `HasLineDerivAt` is by definition the derivative at `0` of the restriction to the line.
  hf.hasDerivAt_add_smul_zero v

/-- If `f (x + t • v) = g (c + t)` for every scalar `t` near `0` and `g` has derivative `g'` at `c`,
then `f` has derivative `g'` at `x` in the direction `v`. -/
theorem _root_.HasDerivAt.hasLineDerivAt_of_add_smul {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    {f : E → F} {x v : E} {g : 𝕜 → F} {g' : F} {c : 𝕜} (hg : HasDerivAt g g' c)
    (hf : ∀ᶠ t in 𝓝 (0 : 𝕜), f (x + t • v) = g (c + t)) : HasLineDerivAt 𝕜 f g' x v := by
  unfold HasLineDerivAt
  rw [← add_zero c] at hg
  exact (hg.comp_const_add c 0).congr_of_eventuallyEq hf

/-- The directional derivative along coordinate `i` differentiates the slice obtained by
varying only that coordinate. -/
theorem _root_.HasLineDerivAt.hasDerivAt_update {ι : Type*} [DecidableEq ι]
    {f : (ι → 𝕜) → F} {f' : F} {x : ι → 𝕜} {i : ι}
    (h : HasLineDerivAt 𝕜 f f' x (Pi.single i 1)) :
    HasDerivAt (fun t ↦ f (Function.update x i t)) f' (x i) := by
  have hslice (t : 𝕜) : x + (t - x i) • Pi.single i 1 = Function.update x i t := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hd : HasDerivAt (fun s : 𝕜 ↦ f (x + s • Pi.single i 1)) f' (x i - x i) := by
    rwa [sub_self]
  simpa only [hslice] using HasDerivAt.comp_sub_const (x i) (x i) hd

/-- The sum of two functions with directional derivatives `f'` and `g'` at `x` along `v` has
directional derivative `f' + g'` there. -/
@[to_fun]
theorem _root_.HasLineDerivAt.add {E : Type*} [AddCommGroup E] [Module 𝕜 E] {f g : E → F}
    {f' g' : F} {x v : E} (hf : HasLineDerivAt 𝕜 f f' x v) (hg : HasLineDerivAt 𝕜 g g' x v) :
    HasLineDerivAt 𝕜 (f + g) (f' + g') x v :=
  -- `HasLineDerivAt` is by definition the derivative at `0` of the restriction to the line.
  HasDerivAt.fun_add hf hg

/-- If `f` has directional derivative `f'` at `x` along `v`, then `L ∘ f`, for a continuous linear
map `L`, has directional derivative `L f'` there. -/
theorem _root_.ContinuousLinearMap.comp_hasLineDerivAt {E F' : Type*} [AddCommGroup E]
    [Module 𝕜 E] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] (L : F →L[𝕜] F') {f : E → F} {f' : F}
    {x v : E} (hf : HasLineDerivAt 𝕜 f f' x v) : HasLineDerivAt 𝕜 (L ∘ f) (L f') x v :=
  -- `HasLineDerivAt` is by definition the derivative at `0` of the restriction to the line.
  L.hasFDerivAt.comp_hasDerivAt (0 : 𝕜) hf

/-- The derivative at `t` of the restriction `s ↦ f (x + s • v)` of a function to a line is the
directional derivative of `f` at `x + t • v` along `v`. No differentiability hypothesis is needed:
both sides are `0` where `f` is not differentiable along the line. -/
theorem deriv_comp_add_smul_eq_lineDeriv {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : E → F)
    (x v : E) (t : 𝕜) :
    deriv (fun s : 𝕜 ↦ f (x + s • v)) t = lineDeriv 𝕜 f (x + t • v) v := by
  have h : (fun s : 𝕜 ↦ f (x + s • v)) =
      fun s ↦ (fun u : 𝕜 ↦ f ((x + t • v) + u • v)) (s - t) := by
    funext s
    simp [sub_smul]
  rw [h, deriv_comp_sub_const (f := fun u : 𝕜 ↦ f ((x + t • v) + u • v)), sub_self, lineDeriv]

/-- If `f` has directional derivative `f'` along `v` within `s` at the point `x + t • v`, then its
restriction `u ↦ f (x + u • v)` to the line through `x` in the direction `v` has derivative `f'` at
`t` within the set of parameters `u` with `x + u • v ∈ s`. -/
theorem _root_.HasLineDerivWithinAt.hasDerivWithinAt_add_smul {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] {f : E → F} {f' : F} {s : Set E} {x v : E} {t : 𝕜}
    (h : HasLineDerivWithinAt 𝕜 f f' s (x + t • v) v) :
    HasDerivWithinAt (fun u : 𝕜 ↦ f (x + u • v)) f' ((fun u : 𝕜 ↦ x + u • v) ⁻¹' s) t := by
  -- `HasLineDerivWithinAt` is by definition the derivative at `0` of `u ↦ f (x + t • v + u • v)`
  -- within the parameters for which the point lies in `s`; shift `u` by `t`.
  have hline (u : 𝕜) : x + t • v + (u - t) • v = x + u • v := by module
  simpa [Function.comp_def, hline] using HasDerivWithinAt.scomp_of_eq t h
    ((hasDerivWithinAt_id t _).sub_const t) (fun u hu ↦ by simpa [hline] using hu) (sub_self t).symm

/-- If `f` has directional derivative `f'` along `v` at the point `x + t • v`, then its restriction
`s ↦ f (x + s • v)` to the line through `x` in the direction `v` has derivative `f'` at `t`. -/
theorem _root_.HasLineDerivAt.hasDerivAt_add_smul {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    {f : E → F} {f' : F} {x v : E} {t : 𝕜} (h : HasLineDerivAt 𝕜 f f' (x + t • v) v) :
    HasDerivAt (fun s : 𝕜 ↦ f (x + s • v)) f' t := by
  simpa using (h.hasLineDerivWithinAt Set.univ).hasDerivWithinAt_add_smul

/-- The directional derivative of `c • f` is `c` times that of `f`, for every constant `c` of a
division semiring acting continuously and commuting with the base field, whether or not the
directional derivative of `f` exists. -/
@[to_fun (attr := simp) lineDeriv_fun_const_smul]
theorem lineDeriv_const_smul {E 𝕝 : Type*} [AddCommGroup E] [Module 𝕜 E]
    [DivisionSemiring 𝕝] [Module 𝕝 F] [SMulCommClass 𝕜 𝕝 F] [ContinuousConstSMul 𝕝 F]
    (c : 𝕝) (f : E → F) (x v : E) : lineDeriv 𝕜 (c • f) x v = c • lineDeriv 𝕜 f x v := by
  simp only [lineDeriv, Pi.smul_apply]
  exact deriv_fun_const_smul_field c _

/-- The directional derivative of `-f` is minus that of `f`, whether or not the latter exists. -/
@[to_fun (attr := simp) lineDeriv_fun_neg_left]
theorem lineDeriv_neg_left {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : E → F) (x v : E) :
    lineDeriv 𝕜 (-f) x v = -lineDeriv 𝕜 f x v := by
  simp only [lineDeriv, Pi.neg_apply]
  exact deriv.fun_neg

-- Allow `to_fun` to eta-expand `L ∘ f`, as Mathlib does for `fderiv_comp`.
attribute [local push ←] Function.comp_def in
/-- The directional derivative of `L ∘ f`, for a continuous linear equivalence `L`, is `L` applied
to that of `f`, whether or not the latter exists. -/
@[to_fun (attr := simp)]
theorem _root_.ContinuousLinearEquiv.comp_lineDeriv {E F' : Type*} [AddCommGroup E] [Module 𝕜 E]
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] (L : F ≃L[𝕜] F') (f : E → F) (x v : E) :
    lineDeriv 𝕜 (L ∘ f) x v = L (lineDeriv 𝕜 f x v) := by
  simp only [lineDeriv]
  exact L.comp_deriv _ _

end LineDeriv

section IntervalIntegral

/-- The function `y ↦ ∫ₐᵇ g (y - t h) dt` of a continuous `g` has directional derivative
`g (y - a h) - g (y - b h)` in the direction `h`. -/
theorem _root_.Continuous.hasLineDerivAt_intervalIntegral_comp_sub {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousSMul ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {h : E}
    {g : E → G} (hg : Continuous g) (a b : ℝ) (y : E) :
    HasLineDerivAt ℝ (fun y => ∫ t in a..b, g (y - t • h)) (g (y - a • h) - g (y - b • h))
      y h := by
  -- `s ↦ Φ (y + s h)` differentiates by the fundamental theorem of calculus, as
  -- `Φ (y + s h) = ∫_{a-s}^{b-s} g (y - t h) dt`.
  set f : ℝ → G := fun t => g (y - t • h)
  have hf : Continuous f := by
    simp only [f, sub_eq_add_neg, ← neg_smul]
    fun_prop
  have hline : (fun s : ℝ => ∫ t in a..b, g (y + s • h - t • h)) =
      fun s => ∫ t in a - s..b - s, f t := by
    funext s
    rw [← intervalIntegral.integral_comp_sub_right]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [f, sub_smul]
    congr 1
    abel
  -- `HasLineDerivAt` is by definition the derivative at `0` of `s ↦ Φ (y + s • h)`.
  unfold HasLineDerivAt
  rw [hline]
  have hF := intervalIntegral.integral_hasStrictFDerivAt (hf.intervalIntegrable a b)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt hf.continuousAt
  have hγ : HasDerivAt (fun s : ℝ => (a - s, b - s)) (-1, -1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub a).prodMk ((hasDerivAt_id (0 : ℝ)).const_sub b)
  refine (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)).congr_deriv ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', neg_smul, one_smul, f]
  abel

end IntervalIntegral

end TauCeti
