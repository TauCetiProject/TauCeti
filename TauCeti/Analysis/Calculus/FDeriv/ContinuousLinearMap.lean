/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# Derivatives of continuous-linear-map applications

This file records a zero-value rule for differentiating the pointwise application of a varying
continuous linear map. At a zero of the vector-valued argument, the variation of the operator
contributes nothing to the derivative, so the operator-valued map need only be continuous; so a
field pulled back by a local inverse pair of `C¹` maps has, at a zero, a derivative conjugate to the
original one, with the same determinant. It also
records the derivative of the pairing `(x, φ) ↦ φ x` of a space with its continuous linear maps
(in particular with its continuous dual), the derivative of `y ↦ c y y` for a varying continuous
linear map `c`, the derivative of the application of a varying continuous
linear map to a fixed vector (or of a varying bilinear map to two fixed vectors, together with the
second derivative of the latter), the product rule for a varying bilinear map applied to two varying
vectors, and the fact that the derivative of a field of bilinear maps symmetric on a pair of vectors
preserves that symmetry. If an endomorphism field has locally constant square on a fixed vector, its
derivative anticommutes with its value on that vector; in particular each derivative of a family
squaring to `-1` anticommutes with it. A continuous linear map vanishing on a function near a point
(within a set of unique differentiability, or in a neighborhood) vanishes on its derivative there.
Finally, a family of continuous linear maps out of a finite-dimensional space has a derivative along
a filter, is differentiable within a set or at a point, or has a given scalar derivative within a
set or at a point, exactly when each of its evaluations does; this is how derivatives of families of
linear and bilinear maps are tested on vectors. Composing a family of continuous linear maps on the
left with a fixed one, or pulling back a family of bilinear maps along fixed trial maps, commutes
with scalar derivatives along any filter on seminormed spaces. An injective operator also recovers a
vanishing vector derivative when the position derivative and the derivative of the corresponding
affine expression vanish.

## Main declarations

* `HasFDerivWithinAt.clm_apply_of_eq_zero`: the derivative of `y ↦ c y (u y)` at a zero of
  `u`, assuming only continuity of `c`, on seminormed spaces.
* `TauCeti.det_fderiv_eq_of_eventuallyEq_fderiv_apply_comp`: at a zero of `U`, the field
  `y ↦ DΘ (U y)` pulled back by a local inverse `Ψ` of a `C¹` map `Θ` has a derivative conjugate to
  that of `U`, so with the same determinant.
* `TauCeti.hasFDerivAt_pairing`: the derivative of the evaluation pairing `(x, φ) ↦ φ x` of a
  seminormed space with its continuous linear maps, in particular with its continuous dual.
* `HasFDerivAt.clm_apply_id`: the derivative of `y ↦ c y y`.
* `TauCeti.fderiv_clm_apply_const_apply`: the derivative of `y ↦ c y v` in the direction `w` is
  `Dc(w) v`, so its norm is at most `‖Dc‖ ‖v‖` (`TauCeti.norm_fderiv_clm_apply_const_le`);
  `TauCeti.fderiv_clm_apply_const_apply₂` is the form for fields of bilinear maps,
  `HasFDerivAt.clm_apply_const₂` its `HasFDerivAt` version, `HasFDerivAt.clm_apply_const` the
  `HasFDerivAt` form for fields of linear maps and `HasDerivAt.clm_apply_const` its scalar version,
  and `TauCeti.fderiv_fderiv_clm_apply_const_apply₂` is its second-derivative analogue.
* `ContinuousLinearMap.fderiv_comp_left_apply_apply`: the derivative of `y ↦ R (θ y)` for a fixed
  operator `R` with values in operators, evaluated at two vectors.
* `TauCeti.fderiv_bilin_apply`: the product rule for `y ↦ c y (A y) (B y)`.
* `HasDerivWithinAt.clm_apply_self`, `HasDerivAt.clm_apply_self`: the derivative of a
  time-dependent bilinear map evaluated along the diagonal of a curve when it is symmetric on the
  curve value and velocity.
* `TauCeti.clm_apply_fderivWithin_eq_zero`, `TauCeti.clm_apply_fderiv_eq_zero`: a continuous linear
  map that vanishes on `g` near a point (within a set of unique differentiability, or in a
  neighborhood) vanishes on the derivative of `g` there.
* `TauCeti.fderivWithin_apply_apply_comm`, `TauCeti.fderiv_apply_apply_comm`: the derivative,
  within a set of unique differentiability or not, of a field of bilinear maps that commutes on a
  pair of vectors near a point commutes on that pair there.
* `TauCeti.fderiv_apply_apply_eq_neg_of_eventually_const`,
  `TauCeti.fderiv_apply_apply_eq_neg_of_eventually_sq`: each derivative of a family of continuous
  linear maps whose square is locally constant on a vector (in particular, squaring to `-1`)
  anticommutes with its value there.
* `TauCeti.hasFDerivAtFilter_clm_apply`: a family of continuous linear maps out of a
  finite-dimensional space has a Fréchet derivative along a filter exactly when each evaluation
  does.
* `TauCeti.differentiableWithinAt_clm_apply`, `TauCeti.differentiableAt_clm_apply`,
  `TauCeti.hasDerivAtFilter_clm_apply`, `TauCeti.hasDerivWithinAt_clm_apply`,
  `TauCeti.hasDerivAt_clm_apply`, and their bilinear forms
  `TauCeti.differentiableWithinAt_clm_apply₂`, `TauCeti.differentiableAt_clm_apply₂`,
  `TauCeti.hasDerivWithinAt_clm_apply₂`, `TauCeti.hasDerivAt_clm_apply₂`: differentiability and
  scalar derivative criteria for families of linear and bilinear maps out of finite-dimensional
  spaces, tested on fixed vectors.
* `HasDerivAtFilter.const_clm_comp`, `HasDerivWithinAt.const_clm_comp`,
  `HasDerivAt.const_clm_comp`: composing a family of continuous linear maps on the left with a
  fixed continuous linear map composes its derivative with that map, on seminormed spaces.
* `HasDerivAtFilter.bilinearComp`, `HasDerivWithinAt.bilinearComp`, `HasDerivAt.bilinearComp`:
  pulling back a family of bilinear maps along fixed trial maps pulls back its derivative,
  including when the spaces are only seminormed.
* `TauCeti.deriv_eq_zero_of_injective_of_deriv_clm_apply_add_eq_zero`,
  `TauCeti.deriv_eq_zero_of_injective_of_deriv_clm_apply_eq_zero`,
  `TauCeti.deriv_eq_zero_of_apply_self_ne_zero_of_deriv_clm_apply_add_eq_zero`: recover a zero
  derivative through an injective (or diagonally nonvanishing) operator when its parameter
  derivative vanishes.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.30.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Asymptotics Filter Set
open scoped Topology

/-- The derivative of `y ↦ c y y`, the contraction of the one-form `c` with the position vector
field. -/
theorem HasFDerivAt.clm_apply_id {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {c : E → E →L[𝕜] F}
    {c' : E →L[𝕜] E →L[𝕜] F} {x : E} (hc : HasFDerivAt c c' x) :
    HasFDerivAt (fun y ↦ c y y) (c x + c'.flip x) x := by
  simpa using hc.clm_apply (hasFDerivAt_id x)

section Seminormed

variable {𝕜 E F G F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- At a zero of `u`, the variation of `c` is multiplied by `u y = O(y - z)`, so it contributes
nothing to the derivative. All spaces need only seminorms. -/
theorem HasFDerivWithinAt.clm_apply_of_eq_zero {c : E → F →L[𝕜] F'} {u : E → F}
    {u' : E →L[𝕜] F} {s : Set E} {z : E}
    (hc : ContinuousWithinAt c s z) (hu : HasFDerivWithinAt u u' s z) (hu0 : u z = 0) :
    HasFDerivWithinAt (fun y ↦ c y (u y)) ((c z).comp u') s z := by
  have hrem : HasFDerivWithinAt (fun y ↦ (c y - c z) (u y)) (0 : E →L[𝕜] F') s z := by
    refine .of_isLittleO ?_
    simp only [hu0, map_zero, sub_self, sub_zero, zero_apply]
    refine (isBoundedBilinearMap_apply (𝕜 := 𝕜) (E := F) (F := F')).isBigO_comp.trans_isLittleO ?_
    have hc' : (fun y ↦ ‖c y - c z‖) =o[𝓝[s] z] (fun _ ↦ (1 : ℝ)) :=
      ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc)).norm_left
    have hu' : (fun y ↦ ‖u y‖) =O[𝓝[s] z] (fun y ↦ ‖y - z‖) := by
      simpa only [hu0, sub_zero] using (hu.isBigOTVS_sub.isBigO (𝕜 := 𝕜)).norm_norm
    exact isLittleO_norm_right.1 (by simpa only [one_mul] using hc'.mul_isBigO hu')
  refine HasFDerivWithinAt.of_isLittleOTVS <|
    (((c z).comp_hasFDerivWithinAt hu).isLittleOTVS.add hrem.isLittleOTVS).congr_left fun y ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    sub_zero, sub_apply, hu0, map_zero]
  abel

/-- The derivative of the evaluation pairing `(x, φ) ↦ φ x` between a seminormed space and its
continuous linear maps into `F` at `(x, φ)` is `(δx, δφ) ↦ φ δx + δφ x`. For `F = 𝕜` this is the
pairing of a space with its continuous dual. -/
theorem TauCeti.hasFDerivAt_pairing (z : E × (E →L[𝕜] F)) :
    HasFDerivAt (fun z : E × (E →L[𝕜] F) ↦ z.2 z.1)
      (z.2.comp (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] F)) +
        (ContinuousLinearMap.apply 𝕜 F z.1).comp
          (ContinuousLinearMap.snd 𝕜 E (E →L[𝕜] F))) z := by
  have hu : HasFDerivWithinAt (fun w : E × (E →L[𝕜] F) ↦ w.1 - z.1)
      (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] F)) univ z :=
    HasFDerivWithinAt.of_isLittleOTVS <| (IsLittleOTVS.zero _ _).congr_left fun w ↦ by
      simp only [ContinuousLinearMap.coe_fst', Prod.fst_sub, sub_self, sub_zero, Pi.zero_apply]
  have hrem : HasFDerivAt (fun w : E × (E →L[𝕜] F) ↦ (w.2 - z.2) (w.1 - z.1))
      (0 : E × (E →L[𝕜] F) →L[𝕜] F) z := by
    have hc : ContinuousWithinAt (fun w : E × (E →L[𝕜] F) ↦ w.2 - z.2) univ z :=
      (continuous_snd.sub continuous_const).continuousWithinAt
    simpa only [sub_self, ContinuousLinearMap.zero_comp, hasFDerivWithinAt_univ] using
      hu.clm_apply_of_eq_zero hc (sub_self z.1)
  refine HasFDerivAt.of_isLittleOTVS <| hrem.isLittleOTVS.congr_left fun w ↦ ?_
  simp only [sub_self, map_zero, sub_zero, zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    map_sub, sub_apply]
  abel

/-- Evaluating a differentiable field `c` of continuous linear maps on a fixed vector `u` evaluates
its derivative on `u`. All spaces need only seminorms. -/
theorem HasFDerivAt.clm_apply_const {c : E → F →L[𝕜] G} {c' : E →L[𝕜] F →L[𝕜] G} {x : E}
    (hc : HasFDerivAt c c' x) (u : F) : HasFDerivAt (fun y ↦ c y u) (c'.flip u) x :=
  (ContinuousLinearMap.apply 𝕜 G u).comp_hasFDerivAt hc

/-- Evaluating a differentiable field `c` of bilinear maps on two fixed vectors `v` and `w`
evaluates its derivative on them: the `HasFDerivAt` form of `TauCeti.fderiv_clm_apply_const_apply₂`.
All spaces need only seminorms. -/
theorem HasFDerivAt.clm_apply_const₂ {c : E → F →L[𝕜] G →L[𝕜] F'}
    {c' : E →L[𝕜] F →L[𝕜] G →L[𝕜] F'} {x : E} (hc : HasFDerivAt c c' x) (v : F) (w : G) :
    HasFDerivAt (fun y ↦ c y v w) ((c'.flip v).flip w) x :=
  ((ContinuousLinearMap.apply 𝕜 F' w).comp
    (ContinuousLinearMap.apply 𝕜 (G →L[𝕜] F') v)).comp_hasFDerivAt hc

/-- Evaluating a differentiable family `c` of continuous linear maps of a scalar on a fixed vector
`u` evaluates its derivative on `u`. All spaces need only seminorms. -/
theorem HasDerivAt.clm_apply_const {c : 𝕜 → F →L[𝕜] G} {c' : F →L[𝕜] G} {t : 𝕜}
    (hc : HasDerivAt c c' t) (u : F) : HasDerivAt (fun s ↦ c s u) (c' u) t := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply 𝕜 G u).comp_hasFDerivAt hc.hasFDerivAt).hasDerivAt

/-- Composing a family of continuous linear maps on the left with a fixed continuous linear map `g`
composes its derivative with `g` along any filter. All spaces need only seminorms. -/
theorem HasDerivAtFilter.const_clm_comp {c : 𝕜 → E →L[𝕜] F} {c' : E →L[𝕜] F} {l : Filter (𝕜 × 𝕜)}
    (hc : HasDerivAtFilter c c' l) (g : F →L[𝕜] G) :
    HasDerivAtFilter (fun r ↦ g.comp (c r)) (g.comp c') l := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.compL 𝕜 E F G g).comp_hasFDerivAtFilter
      hc.hasFDerivAtFilter).hasDerivAtFilter

/-- Composing a family of continuous linear maps on the left with a fixed continuous linear map `g`
composes its derivative with `g` within a set. All spaces need only seminorms. -/
theorem HasDerivWithinAt.const_clm_comp {c : 𝕜 → E →L[𝕜] F} {c' : E →L[𝕜] F} {s : Set 𝕜} {t : 𝕜}
    (hc : HasDerivWithinAt c c' s t) (g : F →L[𝕜] G) :
    HasDerivWithinAt (fun r ↦ g.comp (c r)) (g.comp c') s t :=
  HasDerivAtFilter.const_clm_comp hc g

/-- Composing a family of continuous linear maps on the left with a fixed continuous linear map
`g` composes its derivative with `g`: the derivative form of `Continuous.const_clm_comp`. All
spaces need only seminorms. -/
theorem HasDerivAt.const_clm_comp {c : 𝕜 → E →L[𝕜] F} {c' : E →L[𝕜] F} {t : 𝕜}
    (hc : HasDerivAt c c' t) (g : F →L[𝕜] G) :
    HasDerivAt (fun s ↦ g.comp (c s)) (g.comp c') t :=
  HasDerivAtFilter.const_clm_comp hc g

section BilinearComp

variable {V W : Type*}
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  {c : 𝕜 → V →L[𝕜] W →L[𝕜] F'} {c' : V →L[𝕜] W →L[𝕜] F'}

/-- Pulling back a differentiable family of bilinear maps along fixed trial maps pulls back
its derivative along any filter. All spaces need only seminorms. -/
theorem HasDerivAtFilter.bilinearComp {l : Filter (𝕜 × 𝕜)} (hc : HasDerivAtFilter c c' l)
    (e : F →L[𝕜] V) (f : G →L[𝕜] W) :
    HasDerivAtFilter (fun r ↦ (c r).bilinearComp e f) (c'.bilinearComp e f) l := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.bilinearCompL (G := F') e f).comp_hasFDerivAtFilter
      hc.hasFDerivAtFilter).hasDerivAtFilter

/-- Pulling back a differentiable family of bilinear maps along fixed trial maps pulls back
its derivative within a set. All spaces need only seminorms. -/
theorem HasDerivWithinAt.bilinearComp {s : Set 𝕜} {t : 𝕜}
    (hc : HasDerivWithinAt c c' s t) (e : F →L[𝕜] V) (f : G →L[𝕜] W) :
    HasDerivWithinAt (fun r ↦ (c r).bilinearComp e f) (c'.bilinearComp e f) s t :=
  HasDerivAtFilter.bilinearComp hc e f

/-- Pulling back a differentiable family of bilinear maps along fixed trial maps pulls back
its derivative at a point. All spaces need only seminorms. -/
theorem HasDerivAt.bilinearComp {t : 𝕜}
    (hc : HasDerivAt c c' t) (e : F →L[𝕜] V) (f : G →L[𝕜] W) :
    HasDerivAt (fun r ↦ (c r).bilinearComp e f) (c'.bilinearComp e f) t :=
  HasDerivAtFilter.bilinearComp hc e f

end BilinearComp

end Seminormed

namespace TauCeti

section TVS

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul 𝕜 G]
  [T2Space G]

/-- If a continuous linear map `L` vanishes on `g` within `s` near `x`, where `s` has unique
derivatives at `x`, then `L` vanishes on every directional derivative of `g` within `s` at `x`. -/
theorem clm_apply_fderivWithin_eq_zero {L : F →L[𝕜] G} {g : E → F} {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hL : ∀ᶠ y in 𝓝[s] x, L (g y) = 0) (w : E) :
    L (fderivWithin 𝕜 g s x w) = 0 := by
  by_cases hmem : x ∈ closure s
  swap
  · simp [fderivWithin_zero_of_notMem_closure hmem]
  by_cases hg : DifferentiableWithinAt 𝕜 g s x
  swap
  · simp [fderivWithin_zero_of_not_differentiableWithinAt hg]
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have h1 : HasFDerivWithinAt (L ∘ g) (L.comp (fderivWithin 𝕜 g s x)) s x :=
    L.comp_hasFDerivWithinAt hg.hasFDerivWithinAt
  have hLx : L (g x) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq h1.continuousWithinAt tendsto_const_nhds hL
  have h2 : HasFDerivWithinAt (L ∘ g) 0 s x :=
    (hasFDerivWithinAt_const (𝕜 := 𝕜) (0 : G) x s).congr_of_eventuallyEq hL hLx
  simpa using congrArg (· w) (hs.eq h1 h2)

/-- If a continuous linear map `L` vanishes on `g` near `x`, then `L` vanishes on every directional
derivative of `g` at `x`. -/
theorem clm_apply_fderiv_eq_zero {L : F →L[𝕜] G} {g : E → F} {x : E}
    (hL : ∀ᶠ y in 𝓝 x, L (g y) = 0) (w : E) : L (fderiv 𝕜 g x w) = 0 := by
  rw [← fderivWithin_univ]
  exact clm_apply_fderivWithin_eq_zero uniqueDiffWithinAt_univ (by rwa [nhdsWithin_univ]) w

end TVS

section TVSDomain

variable {𝕜 E F F' G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Differentiating `y ↦ c y v` for a fixed vector `v` in the direction `w` gives the derivative
of `c` in the direction `w`, applied to `v`. -/
theorem fderiv_clm_apply_const_apply {c : E → F →L[𝕜] G} {x : E} (hc : DifferentiableAt 𝕜 c x)
    (v : F) (w : E) :
    fderiv 𝕜 (fun y ↦ c y v) x w = fderiv 𝕜 c x w v := by
  simpa [Function.comp_def] using
    congrArg (· w) ((ContinuousLinearMap.apply 𝕜 G v).fderiv_comp_left hc)

/-- Differentiating `y ↦ c y v w` for a field `c` of bilinear maps and fixed vectors `v` and `w`
in the direction `u` gives the derivative of `c` in the direction `u`, applied to `v` and `w`. -/
theorem fderiv_clm_apply_const_apply₂ {c : E → F →L[𝕜] F' →L[𝕜] G} {x : E}
    (hc : DifferentiableAt 𝕜 c x) (v : F) (w : F') (u : E) :
    fderiv 𝕜 (fun y ↦ c y v w) x u = fderiv 𝕜 c x u v w := by
  let L := (ContinuousLinearMap.apply 𝕜 G w).comp (ContinuousLinearMap.apply 𝕜 (F' →L[𝕜] G) v)
  simpa [L, Function.comp_def] using congrArg (· u) (L.fderiv_comp_left hc)

/-- `ContinuousLinearMap.fderiv_comp_left` for a fixed operator `R` with values in operators,
evaluated at two vectors: the derivative of `y ↦ R (θ y)` in the direction `u`, applied to `v`, is
`R` applied to the derivative of `θ` and to `v`. Stating it for general spaces also avoids, for
operators between function spaces, an expensive search for the instances on `F' →L[𝕜] G`. -/
theorem _root_.ContinuousLinearMap.fderiv_comp_left_apply_apply (R : F →L[𝕜] F' →L[𝕜] G)
    {θ : E → F} {x : E} (hθ : DifferentiableAt 𝕜 θ x) (u : E) (v : F') :
    fderiv 𝕜 (fun y ↦ R (θ y)) x u v = R (fderiv 𝕜 θ x u) v :=
  DFunLike.congr_fun (DFunLike.congr_fun (R.fderiv_comp_left hθ) u) v

/-- If a field `c` of bilinear maps commutes on fixed vectors `v, w` on a set `s` near a point `x`
at which `s` has unique derivatives, then so does each directional derivative of `c` within `s` at
`x`. -/
theorem fderivWithin_apply_apply_comm {c : E → F →L[𝕜] F →L[𝕜] G} {s : Set E} {x : E} {v w : F}
    (hs : UniqueDiffWithinAt 𝕜 s x)
    (hc : ∀ᶠ y in 𝓝[s] x, c y v w = c y w v) (u : E) :
    fderivWithin 𝕜 c s x u v w = fderivWithin 𝕜 c s x u w v := by
  let L : (F →L[𝕜] F →L[𝕜] G) →L[𝕜] G :=
    (ContinuousLinearMap.apply 𝕜 G w).comp (ContinuousLinearMap.apply 𝕜 (F →L[𝕜] G) v) -
      (ContinuousLinearMap.apply 𝕜 G v).comp (ContinuousLinearMap.apply 𝕜 (F →L[𝕜] G) w)
  have hL : ∀ᶠ y in 𝓝[s] x, L (c y) = 0 := hc.mono fun y hy ↦ sub_eq_zero.mpr hy
  exact sub_eq_zero.mp (by simpa [L] using clm_apply_fderivWithin_eq_zero hs hL u)

/-- If a field `c` of bilinear maps commutes on fixed vectors `v, w` near `x`, then so does each
directional derivative of `c` at `x`. -/
theorem fderiv_apply_apply_comm {c : E → F →L[𝕜] F →L[𝕜] G} {x : E} {v w : F}
    (hc : ∀ᶠ y in 𝓝 x, c y v w = c y w v) (u : E) :
    fderiv 𝕜 c x u v w = fderiv 𝕜 c x u w v := by
  rw [← fderivWithin_univ]
  exact fderivWithin_apply_apply_comm uniqueDiffWithinAt_univ (by rwa [nhdsWithin_univ]) u

end TVSDomain

section SeminormedDomain

variable {𝕜 E F F' G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The derivative of `y ↦ c y v` for a fixed vector `v` has norm at most `‖D c(x)‖ ‖v‖`. -/
theorem norm_fderiv_clm_apply_const_le {c : E → F →L[𝕜] G} {x : E}
    (hc : DifferentiableAt 𝕜 c x) (v : F) :
    ‖fderiv 𝕜 (fun y ↦ c y v) x‖ ≤ ‖fderiv 𝕜 c x‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [fderiv_clm_apply_const_apply hc v w, mul_right_comm]
  exact ((fderiv 𝕜 c x w).le_opNorm v).trans (by gcongr; exact (fderiv 𝕜 c x).le_opNorm w)

/-- The second derivative of `y ↦ c y v w`, for a field `c` of bilinear maps and fixed vectors `v`
and `w`, is the second derivative of `c` applied to `v` and `w`. -/
theorem fderiv_fderiv_clm_apply_const_apply₂ {c : E → F →L[𝕜] F' →L[𝕜] G} {x : E}
    (hc : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 c y) (hdc : DifferentiableAt 𝕜 (fderiv 𝕜 c) x)
    (v : F) (w : F') (a b : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ c y v w) x a b = fderiv 𝕜 (fderiv 𝕜 c) x a b v w := by
  -- Near `x`, the derivative of `y ↦ c y v w` is the derivative of `c` followed by the fixed
  -- continuous linear evaluation at `v` and `w`.
  let L := (ContinuousLinearMap.apply 𝕜 G w).comp (ContinuousLinearMap.apply 𝕜 (F' →L[𝕜] G) v)
  have heq : fderiv 𝕜 (fun y ↦ c y v w) =ᶠ[𝓝 x]
      (ContinuousLinearMap.compL 𝕜 E (F →L[𝕜] F' →L[𝕜] G) G L) ∘ fderiv 𝕜 c :=
    hc.mono fun y hy ↦ ContinuousLinearMap.ext fun u ↦ fderiv_clm_apply_const_apply₂ hy v w u
  rw [heq.fderiv_eq, (ContinuousLinearMap.compL 𝕜 E (F →L[𝕜] F' →L[𝕜] G) G L).fderiv_comp_left hdc]
  simp [L]

end SeminormedDomain

section Normed

variable {𝕜 E F G F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The derivative of `y ↦ c y (A y) (B y)` for a field `c` of bilinear maps: the product rule. -/
theorem fderiv_bilin_apply {c : E → F →L[𝕜] G →L[𝕜] F'} {A : E → F} {B : E → G} {x : E}
    (hc : DifferentiableAt 𝕜 c x) (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x)
    (u : E) :
    fderiv 𝕜 (fun y ↦ c y (A y) (B y)) x u =
      fderiv 𝕜 c x u (A x) (B x) + c x (fderiv 𝕜 A x u) (B x) + c x (A x) (fderiv 𝕜 B x u) := by
  rw [((hc.hasFDerivAt.clm_apply hA.hasFDerivAt).clm_apply hB.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

/-- Differentiating a time-dependent bilinear map along the diagonal of a curve, within a set.
Symmetry is needed only on the curve value and velocity at the point of differentiation. -/
theorem _root_.HasDerivWithinAt.clm_apply_self {c : 𝕜 → F →L[𝕜] F →L[𝕜] G}
    {c' : F →L[𝕜] F →L[𝕜] G} {u : 𝕜 → F} {u' : F} {s : Set 𝕜} {t : 𝕜}
    (hc : HasDerivWithinAt c c' s t) (hu : HasDerivWithinAt u u' s t)
    (hsym : c t u' (u t) = c t (u t) u') :
    HasDerivWithinAt (fun r ↦ c r (u r) (u r))
      (c' (u t) (u t) + 2 • c t (u t) u') s t := by
  convert (hc.clm_apply hu).clm_apply hu using 1
  simp only [add_apply, hsym, two_nsmul]
  abel

/-- Differentiating a time-dependent bilinear map along the diagonal of a curve. Symmetry is needed
only on the curve value and velocity at the point of differentiation. -/
theorem _root_.HasDerivAt.clm_apply_self {c : 𝕜 → F →L[𝕜] F →L[𝕜] G}
    {c' : F →L[𝕜] F →L[𝕜] G} {u : 𝕜 → F} {u' : F} {t : 𝕜}
    (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t)
    (hsym : c t u' (u t) = c t (u t) u') :
    HasDerivAt (fun r ↦ c r (u r) (u r)) (c' (u t) (u t) + 2 • c t (u t) u') t := by
  convert (hc.clm_apply hu).clm_apply hu using 1
  simp only [add_apply, hsym, two_nsmul]
  abel

/-- If the square of an endomorphism field is locally constant on a fixed vector, its
derivative anticommutes with its value on that vector, including for totalized derivatives. -/
theorem fderiv_apply_apply_eq_neg_of_eventually_const
    {J : E → F →L[𝕜] F} {p : E} {v c : F}
    (hJ : ∀ᶠ y in 𝓝 p, J y (J y v) = c) (w : E) :
    fderiv 𝕜 J p w (J p v) = -J p (fderiv 𝕜 J p w v) := by
  by_cases hd : DifferentiableAt 𝕜 J p
  · have hder := hd.hasFDerivAt.clm_apply
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (x := p) v))
    have hzero := congrArg (fun L : E →L[𝕜] F ↦ L w)
      (hder.unique ((hasFDerivAt_const c p).congr_of_eventuallyEq hJ))
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **Derivatives of a square-minus-one family anticommute with it.** If `J y` squares to `-1` for
`y` near `x`, differentiating `J ∘ J = -1` gives `J' u (J v) = -J (J' u v)` for the derivative
`J'` of `J` at `x`. Where `J` is not differentiable its derivative is zero, and the identity is
trivial. -/
theorem fderiv_apply_apply_eq_neg_of_eventually_sq {J : E → F →L[𝕜] F} {x : E}
    (hJsq : ∀ᶠ y in 𝓝 x, ∀ w, J y (J y w) = -w) (u : E) (v : F) :
    fderiv 𝕜 J x u (J x v) = -J x (fderiv 𝕜 J x u v) :=
  fderiv_apply_apply_eq_neg_of_eventually_const (hJsq.mono fun _ hy ↦ hy v) u

section DerivEqZero

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- If the position derivative and the derivative of the affine expression
`G (a ·) (ξ ·) + P (a ·)` vanish, injectivity of `G (a t)` forces `deriv ξ t = 0`.
The position `a` and vector `ξ` may take values in different normed spaces. Where `ξ` is not
differentiable at `t`, `deriv ξ t = 0` holds trivially. -/
theorem deriv_eq_zero_of_injective_of_deriv_clm_apply_add_eq_zero
    {a : 𝕜 → F} {ξ : 𝕜 → E} {G : F → E →L[𝕜] H}
    {P : F → H} {t : 𝕜}
    (ha : DifferentiableAt 𝕜 a t)
    (hG : DifferentiableAt 𝕜 G (a t)) (hP : DifferentiableAt 𝕜 P (a t))
    (hGinj : Function.Injective (G (a t))) (ha0 : deriv a t = 0)
    (hzero : deriv (fun r ↦ G (a r) (ξ r) + P (a r)) t = 0) : deriv ξ t = 0 := by
  by_cases hξ : DifferentiableAt 𝕜 ξ t
  swap
  · exact deriv_zero_of_not_differentiableAt hξ
  have hGa : HasDerivAt (fun r ↦ G (a r)) 0 t := by
    have h : HasDerivAt (fun r ↦ G (a r)) (fderiv 𝕜 G (a t) (deriv a t)) t :=
      HasFDerivAt.comp_hasDerivAt (𝕜 := 𝕜) (F := F)
        (E := E →L[𝕜] H) (l := G) t hG.hasFDerivAt ha.hasDerivAt
    simpa only [ha0, map_zero] using h
  have hPa : HasDerivAt (fun r ↦ P (a r)) 0 t := by
    have h : HasDerivAt (fun r ↦ P (a r)) (fderiv 𝕜 P (a t) (deriv a t)) t :=
      HasFDerivAt.comp_hasDerivAt (𝕜 := 𝕜) (F := F)
        (E := H) (l := P) t hP.hasFDerivAt ha.hasDerivAt
    simpa only [ha0, map_zero] using h
  have hRP : HasDerivAt (fun r ↦ G (a r) (ξ r) + P (a r))
      (G (a t) (deriv ξ t)) t := by
    simpa only [zero_apply, zero_add, add_zero] using
      (hGa.clm_apply hξ.hasDerivAt).fun_add hPa
  apply hGinj
  rw [map_zero, ← hRP.deriv, hzero]

/-- The unshifted version for `G (a ·) (ξ ·)`, assuming `G (a t)` is injective. -/
theorem deriv_eq_zero_of_injective_of_deriv_clm_apply_eq_zero
    {a : 𝕜 → F} {ξ : 𝕜 → E} {G : F → E →L[𝕜] H} {t : 𝕜}
    (ha : DifferentiableAt 𝕜 a t)
    (hG : DifferentiableAt 𝕜 G (a t)) (hGinj : Function.Injective (G (a t)))
    (ha0 : deriv a t = 0) (hzero : deriv (fun r ↦ G (a r) (ξ r)) t = 0) :
    deriv ξ t = 0 := by
  apply deriv_eq_zero_of_injective_of_deriv_clm_apply_add_eq_zero
    (P := fun _ ↦ 0) ha hG (differentiableAt_const _) hGinj ha0
  simpa only [add_zero] using hzero

/-- Nonvanishing diagonal values of `G (a t)` suffice to recover the zero vector derivative
from the zero derivative of the affine expression `G (a ·) (ξ ·) + P (a ·)`. -/
theorem deriv_eq_zero_of_apply_self_ne_zero_of_deriv_clm_apply_add_eq_zero
    {a : 𝕜 → F} {ξ : 𝕜 → E} {G : F → E →L[𝕜] E →L[𝕜] H}
    {P : F → E →L[𝕜] H} {t : 𝕜}
    (ha : DifferentiableAt 𝕜 a t)
    (hG : DifferentiableAt 𝕜 G (a t)) (hP : DifferentiableAt 𝕜 P (a t))
    (hdiag : ∀ v : E, v ≠ 0 → G (a t) v v ≠ 0) (ha0 : deriv a t = 0)
    (hzero : deriv (fun r ↦ G (a r) (ξ r) + P (a r)) t = 0) : deriv ξ t = 0 := by
  refine deriv_eq_zero_of_injective_of_deriv_clm_apply_add_eq_zero ha hG hP ?_ ha0 hzero
  refine (injective_iff_map_eq_zero (G (a t))).mpr fun v hv ↦ ?_
  by_contra hne
  exact hdiag v hne (by simp only [hv, zero_apply])

end DerivEqZero

end Normed

section FiniteDimensional

variable {𝕜 F F' G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The `i`-th basis vector of `F` induced by `ContinuousLinearEquiv.ofFinrankEq`. -/
private noncomputable def clmBasisVec (𝕜 F : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (i : Fin (Module.finrank 𝕜 F)) : F :=
  (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun 𝕜).symm).symm (Pi.single i 1)

/-- Continuous linear equivalence identifying `F →L[𝕜] G` with `Fin (finrank 𝕜 F) → G` by
evaluating at the basis vectors `clmBasisVec`, as in Mathlib's `contDiffWithinAt_clm_apply`. -/
private noncomputable def clmEquivPi [FiniteDimensional 𝕜 F] :
    (F →L[𝕜] G) ≃L[𝕜] Fin (Module.finrank 𝕜 F) → G :=
  ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun 𝕜).symm).arrowCongr
    (ContinuousLinearEquiv.refl 𝕜 G)).trans
    (ContinuousLinearEquiv.piRing (Fin (Module.finrank 𝕜 F)))

@[simp]
private theorem clmEquivPi_apply [FiniteDimensional 𝕜 F] (A : F →L[𝕜] G)
    (i : Fin (Module.finrank 𝕜 F)) :
    clmEquivPi A i = A (clmBasisVec 𝕜 F i) := by
  simp [clmEquivPi, clmBasisVec, ContinuousLinearEquiv.piRing]

private theorem hasFDerivAtFilter_clmEquivPi_iff {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [FiniteDimensional 𝕜 F]
    {c : E → F →L[𝕜] G} {c' : E →L[𝕜] F →L[𝕜] G} {L : Filter (E × E)} :
    HasFDerivAtFilter c c' L ↔
      ∀ i, HasFDerivAtFilter (fun y ↦ c y (clmBasisVec 𝕜 F i))
        ((ContinuousLinearMap.apply 𝕜 G (clmBasisVec 𝕜 F i)).comp c') L := by
  refine ⟨fun h i ↦ (ContinuousLinearMap.apply 𝕜 G (clmBasisVec 𝕜 F i)).comp_hasFDerivAtFilter h,
    fun h ↦ ?_⟩
  let e : (F →L[𝕜] G) ≃L[𝕜] Fin (Module.finrank 𝕜 F) → G := clmEquivPi
  have he : HasFDerivAtFilter (e ∘ c) (e.toContinuousLinearMap.comp c') L := by
    rw [hasFDerivAtFilter_iff_isLittleOTVS, isLittleOTVS_pi]
    intro i
    simpa [e, clmEquivPi_apply, Function.comp_def] using (h i).isLittleOTVS
  simpa [Function.comp_def, ← ContinuousLinearMap.comp_assoc] using
    e.symm.toContinuousLinearMap.comp_hasFDerivAtFilter he

/-- A family of continuous linear maps out of a finite-dimensional space has derivative `c'` along
a filter `L` exactly when its evaluation at each fixed vector `v` has derivative
`(ContinuousLinearMap.apply 𝕜 G v).comp c'` along `L`. -/
theorem hasFDerivAtFilter_clm_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [FiniteDimensional 𝕜 F]
    {c : E → F →L[𝕜] G} {c' : E →L[𝕜] F →L[𝕜] G} {L : Filter (E × E)} :
    HasFDerivAtFilter c c' L ↔
      ∀ v, HasFDerivAtFilter (fun y ↦ c y v) ((ContinuousLinearMap.apply 𝕜 G v).comp c') L :=
  ⟨fun h v ↦ (ContinuousLinearMap.apply 𝕜 G v).comp_hasFDerivAtFilter h,
    fun h ↦ hasFDerivAtFilter_clmEquivPi_iff.mpr fun i ↦ h (clmBasisVec 𝕜 F i)⟩

/-- A family of continuous linear maps out of a finite-dimensional space is differentiable within
a set exactly when its evaluation at each fixed vector is differentiable within that set. -/
theorem differentiableWithinAt_clm_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [FiniteDimensional 𝕜 F]
    {c : E → F →L[𝕜] G} {s : Set E} {x : E} :
    DifferentiableWithinAt 𝕜 c s x ↔ ∀ v, DifferentiableWithinAt 𝕜 (fun y ↦ c y v) s x := by
  refine ⟨fun h v ↦ (ContinuousLinearMap.apply 𝕜 G v).comp_differentiableWithinAt h, fun h ↦ ?_⟩
  let c' : E →L[𝕜] F →L[𝕜] G :=
    (clmEquivPi (𝕜 := 𝕜) (F := F) (G := G)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ fderivWithin 𝕜 (fun y ↦ c y (clmBasisVec 𝕜 F i)) s x)
  refine ⟨c', hasFDerivAtFilter_clmEquivPi_iff.mpr fun i ↦ ?_⟩
  have hcoord : (ContinuousLinearMap.apply 𝕜 G (clmBasisVec 𝕜 F i)).comp c' =
      fderivWithin 𝕜 (fun y ↦ c y (clmBasisVec 𝕜 F i)) s x := by
    ext u
    simp only [c', ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearEquiv.coe_coe, ← clmEquivPi_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.pi_apply]
  rw [hcoord]
  exact (h (clmBasisVec 𝕜 F i)).hasFDerivWithinAt

/-- A family of continuous linear maps out of a finite-dimensional space is differentiable
exactly when its evaluation at each fixed vector is differentiable. -/
theorem differentiableAt_clm_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [FiniteDimensional 𝕜 F] {c : E → F →L[𝕜] G} {x : E} :
    DifferentiableAt 𝕜 c x ↔ ∀ v, DifferentiableAt 𝕜 (fun y ↦ c y v) x := by
  simpa only [differentiableWithinAt_univ] using
    differentiableWithinAt_clm_apply (c := c) (s := univ) (x := x)

/-- A family of continuous linear maps out of a finite-dimensional space, depending on a scalar,
has derivative `c'` along a filter `L` exactly when its evaluation at each fixed vector `v` has
derivative `c' v` along `L`. -/
theorem hasDerivAtFilter_clm_apply [FiniteDimensional 𝕜 F]
    {c : 𝕜 → F →L[𝕜] G} {c' : F →L[𝕜] G} {L : Filter (𝕜 × 𝕜)} :
    HasDerivAtFilter c c' L ↔ ∀ v, HasDerivAtFilter (fun r ↦ c r v) (c' v) L := by
  have hcomp (v : F) :
      (ContinuousLinearMap.apply 𝕜 G v).comp (ContinuousLinearMap.toSpanSingleton 𝕜 c') =
        ContinuousLinearMap.toSpanSingleton 𝕜 (c' v) := by
    ext
    simp
  simp only [hasDerivAtFilter_iff_hasFDerivAtFilter, ← hcomp]
  exact hasFDerivAtFilter_clm_apply

/-- A family of continuous linear maps out of a finite-dimensional space, depending on a scalar,
has derivative `c'` within a set exactly when its evaluation at each fixed vector `v` has
derivative `c' v` within that set. -/
theorem hasDerivWithinAt_clm_apply [FiniteDimensional 𝕜 F]
    {c : 𝕜 → F →L[𝕜] G} {c' : F →L[𝕜] G} {s : Set 𝕜} {t : 𝕜} :
    HasDerivWithinAt c c' s t ↔ ∀ v, HasDerivWithinAt (fun r ↦ c r v) (c' v) s t :=
  hasDerivAtFilter_clm_apply

/-- A family of continuous linear maps out of a finite-dimensional space, depending on a scalar,
has derivative `c'` exactly when its evaluation at each fixed vector `v` has derivative `c' v`. -/
theorem hasDerivAt_clm_apply [FiniteDimensional 𝕜 F] {c : 𝕜 → F →L[𝕜] G}
    {c' : F →L[𝕜] G} {t : 𝕜} :
    HasDerivAt c c' t ↔ ∀ v, HasDerivAt (fun s ↦ c s v) (c' v) t :=
  hasDerivAtFilter_clm_apply

/-- A family of continuous bilinear maps on finite-dimensional spaces is differentiable within a
set exactly when its evaluation at each fixed pair of vectors is differentiable within that set. -/
theorem differentiableWithinAt_clm_apply₂ {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 F'] {c : E → F →L[𝕜] F' →L[𝕜] G} {s : Set E} {x : E} :
    DifferentiableWithinAt 𝕜 c s x ↔ ∀ v w, DifferentiableWithinAt 𝕜 (fun y ↦ c y v w) s x :=
  differentiableWithinAt_clm_apply.trans
    (forall_congr' fun _ ↦ differentiableWithinAt_clm_apply)

/-- A family of continuous bilinear maps on finite-dimensional spaces is differentiable exactly
when its evaluation at each fixed pair of vectors is differentiable. -/
theorem differentiableAt_clm_apply₂ {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 F'] {c : E → F →L[𝕜] F' →L[𝕜] G} {x : E} :
    DifferentiableAt 𝕜 c x ↔ ∀ v w, DifferentiableAt 𝕜 (fun y ↦ c y v w) x :=
  differentiableAt_clm_apply.trans (forall_congr' fun _ ↦ differentiableAt_clm_apply)

/-- A family of continuous bilinear maps on finite-dimensional spaces, depending on a scalar, has
derivative `c'` within a set exactly when its evaluation at each fixed pair `(v, w)` has
derivative `c' v w` within that set. -/
theorem hasDerivWithinAt_clm_apply₂ [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 F'] {c : 𝕜 → F →L[𝕜] F' →L[𝕜] G} {c' : F →L[𝕜] F' →L[𝕜] G}
    {s : Set 𝕜} {t : 𝕜} :
    HasDerivWithinAt c c' s t ↔ ∀ v w, HasDerivWithinAt (fun r ↦ c r v w) (c' v w) s t :=
  hasDerivWithinAt_clm_apply.trans (forall_congr' fun _ ↦ hasDerivWithinAt_clm_apply)

/-- A family of continuous bilinear maps on finite-dimensional spaces, depending on a scalar, has
derivative `c'` exactly when its evaluation at each fixed pair `(v, w)` has derivative
`c' v w`. -/
theorem hasDerivAt_clm_apply₂ [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 F'] {c : 𝕜 → F →L[𝕜] F' →L[𝕜] G} {c' : F →L[𝕜] F' →L[𝕜] G} {t : 𝕜} :
    HasDerivAt c c' t ↔ ∀ v w, HasDerivAt (fun s ↦ c s v w) (c' v w) t :=
  hasDerivAt_clm_apply.trans (forall_congr' fun _ ↦ hasDerivAt_clm_apply)

end FiniteDimensional

section PullbackZero

variable {𝕜 E E' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

/-- **The determinant of a pulled-back field at a zero.** Let `Ψ` and `Θ` be inverse to each other
near `z` and `y = Ψ z`, with `Θ` of class `C¹` at `y`, and let `U` vanish at `y`. The field
`W = DΘ (U) ∘ Ψ` near `z`, the pullback of `U` by `Ψ`, has at `z` a derivative conjugate to that of
`U` at `y`, since at a zero of `U` only the derivative of `U` contributes. So the two derivatives
have the same determinant. -/
theorem det_fderiv_eq_of_eventuallyEq_fderiv_apply_comp {U : E → E} {W : E' → E'} {Ψ : E' → E}
    {Θ : E → E'} {z : E'} {y : E} (hy : Ψ z = y) (hΘ : ContDiffAt 𝕜 1 Θ y)
    (hΨ : DifferentiableAt 𝕜 Ψ z) (hΘΨ : Θ ∘ Ψ =ᶠ[𝓝 z] id) (hΨΘ : Ψ ∘ Θ =ᶠ[𝓝 y] id)
    (hU : DifferentiableAt 𝕜 U y) (hU₀ : U y = 0)
    (hW : W =ᶠ[𝓝 z] (fun y ↦ fderiv 𝕜 Θ y (U y)) ∘ Ψ) :
    LinearMap.det (fderiv 𝕜 W z : E' →ₗ[𝕜] E') = LinearMap.det (fderiv 𝕜 U y : E →ₗ[𝕜] E) := by
  subst hy
  have hΘ' : ContinuousAt (fderiv 𝕜 Θ) (Ψ z) :=
    (hΘ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hD := (HasFDerivWithinAt.clm_apply_of_eq_zero hΘ'.continuousWithinAt
    hU.hasFDerivAt.hasFDerivWithinAt hU₀).hasFDerivAt univ_mem
  have hΘd := (hΘ.differentiableAt one_ne_zero).hasFDerivAt
  -- The derivatives of `Θ` and `Ψ` are inverse to each other.
  have h₁ : fderiv 𝕜 Θ (Ψ z) ∘L fderiv 𝕜 Ψ z = .id 𝕜 E' :=
    (hΘd.comp z hΨ.hasFDerivAt).unique ((hasFDerivAt_id z).congr_of_eventuallyEq hΘΨ)
  have hΘz : Θ (Ψ z) = z := hΘΨ.eq_of_nhds
  have h₂ : fderiv 𝕜 Ψ z ∘L fderiv 𝕜 Θ (Ψ z) = .id 𝕜 E := by
    refine HasFDerivAt.unique ?_ ((hasFDerivAt_id (Ψ z)).congr_of_eventuallyEq hΨΘ)
    refine HasFDerivAt.comp _ ?_ hΘd
    rw [hΘz]
    exact hΨ.hasFDerivAt
  let e : E ≃ₗ[𝕜] E' := LinearEquiv.ofLinearMap (f := (fderiv 𝕜 Θ (Ψ z) : E →ₗ[𝕜] E'))
    (g := (fderiv 𝕜 Ψ z : E' →ₗ[𝕜] E))
    (LinearMap.ext fun v ↦ congrArg (· v) h₁) (LinearMap.ext fun v ↦ congrArg (· v) h₂)
  rw [((hD.comp z hΨ.hasFDerivAt).congr_of_eventuallyEq hW).fderiv]
  exact LinearMap.det_conj _ e

end PullbackZero

end TauCeti

end
