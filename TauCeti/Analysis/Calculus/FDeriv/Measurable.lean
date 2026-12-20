/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Joint measurability of the applied derivative

Mathlib proves that the derivative `fderiv 𝕜 f` of an arbitrary function is measurable
(`measurable_fderiv`), and that so is `x ↦ fderiv 𝕜 f x y` for a fixed vector `y`
(`measurable_fderiv_apply_const`). This file adds the joint statement in the point and the
vector, so that `fun_prop` can prove the measurability of expressions such as
`x ↦ fderiv 𝕜 f x (g x)` for a measurable `g`. It composes `measurable_fderiv` with the joint
measurability of evaluation, `ContinuousLinearMap.measurable_apply₂`, under the same
second-countability assumption. For a fixed vector, the applied derivative into a complete
second-countable space is almost everywhere strongly measurable for every measure, with no
measurable structure on the target.

For a self-map of a finite-dimensional space the Jacobian determinant `x ↦ det (fderiv 𝕜 f x)` is
measurable as well, being a continuous function of the derivative. So is the geometric Jacobian
`x ↦ (fderiv ℝ f x).normDet` of a map between finite-dimensional real inner product spaces, in
any codimension.

An arbitrary function is continuous on its regular set `{x | fderiv 𝕜 f x ≠ 0}`, which is
measurable, so the regular part of the preimage of a measurable set is measurable.

The derivative in a parameter, `x ↦ deriv (fun t ↦ f t x) θ`, of a family of almost everywhere
strongly measurable functions `f t` is almost everywhere strongly measurable where the family is
almost everywhere differentiable at `θ`: it is the almost everywhere limit of the difference
quotients along a sequence `θ + rⁿ`. Conversely, the derivative `t ↦ fderiv 𝕜 (f t) x` at a fixed
point of a family of functions on a finite-dimensional space is almost everywhere strongly
measurable in the parameter `t` whenever the values `f t y` are and almost every `f t` is
differentiable at that point: its values on a basis are such derivatives in a parameter.

## Main results

* `TauCeti.measurable_fderiv_apply`: the map `(x, y) ↦ fderiv 𝕜 f x y` is measurable.
* `TauCeti.aestronglyMeasurable_fderiv_apply_const`: for a fixed vector `y`, the map
  `x ↦ fderiv 𝕜 f x y` is almost everywhere strongly measurable for every measure.
* `TauCeti.measurable_det_fderiv`: the Jacobian determinant `x ↦ det (fderiv 𝕜 f x)` is
  measurable.
* `TauCeti.measurable_normDet_fderiv`: the geometric Jacobian `x ↦ (fderiv ℝ f x).normDet` is
  measurable.
* `TauCeti.measurableSet_preimage_inter_setOf_fderiv_ne_zero`: the regular part
  `f⁻¹(I) ∩ {Df ≠ 0}` of the preimage of a measurable set is measurable.
* `TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt`: the derivative in a parameter of
  an almost everywhere differentiable family of measurable functions is measurable.
* `TauCeti.aestronglyMeasurable_of_hasDerivAt_Ioi` gives the corresponding result on moving
  open rays, assuming measurability only for nearby parameter values on their own rays.
* `TauCeti.aestronglyMeasurable_fderiv_of_ae_differentiableAt`: the derivative at a fixed point
  of a family of functions on a finite-dimensional space, measurable in the parameter, is
  measurable in the parameter when almost every member is differentiable at that point.
* `TauCeti.aestronglyMeasurable_fderiv_apply_prod`: the derivative in a fixed direction of a
  jointly measurable family `f · ω` on an open set is measurable jointly in the point and `ω`.
* `LipschitzOnWith.ae_norm_fderiv_le` and `LipschitzOnWith.ae_norm_fderiv_apply_le`: a Lipschitz
  constant bounds the derivative and its evaluation in a fixed direction almost everywhere
  on an open set.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The derivative `x ↦ deriv (fun t ↦ f t x) θ` in a parameter of a family of almost everywhere
strongly measurable functions `f t` is almost everywhere strongly measurable, when the family is
almost everywhere differentiable in the parameter at `θ`. -/
theorem aestronglyMeasurable_deriv_of_ae_differentiableAt {𝕜 α F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace α]
    {μ : Measure α} {f : 𝕜 → α → F} {θ : 𝕜} (hf : ∀ t, AEStronglyMeasurable (f t) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt 𝕜 (fun t ↦ f t x) θ) :
    AEStronglyMeasurable (fun x ↦ deriv (fun t ↦ f t x) θ) μ := by
  obtain ⟨r, hr₀, hr₁⟩ := NormedField.exists_norm_lt_one 𝕜
  have hr : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₁,
      Filter.Eventually.of_forall fun n ↦ pow_ne_zero n (norm_pos_iff.1 hr₀)⟩
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun (n : ℕ) x ↦ (r ^ n)⁻¹ • (f (θ + r ^ n) x - f θ x))
    (fun n ↦ ((hf _).sub (hf θ)).const_smul _) ?_
  filter_upwards [hd] with x hx
  exact (hasDerivAt_iff_tendsto_slope_zero.1 hx.hasDerivAt).comp hr

open Filter Set in
open scoped Topology in
/-- A derivative in the parameter at `x` is almost everywhere strongly measurable on
`(x, ∞)` if, for `s` near `x`, the slice `f s` is almost everywhere strongly
measurable on `(s, ∞)`. Extend each slice by zero. For fixed `v > x` this leaves a whole
neighbourhood of `x` unchanged. -/
theorem aestronglyMeasurable_of_hasDerivAt_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {x : ℝ} {f : ℝ → ℝ → E} {g : ℝ → E}
    (hm : ∀ᶠ s in 𝓝 x, AEStronglyMeasurable (f s) (μ.restrict (Ioi s)))
    (hd : ∀ᵐ v ∂μ.restrict (Ioi x), HasDerivAt (fun y ↦ f y v) (g v) x) :
    AEStronglyMeasurable g (μ.restrict (Ioi x)) := by
  obtain ⟨t, ht, htm⟩ := eventually_iff_exists_mem.1 hm
  let G := t.indicator fun s ↦ (Ioi s).indicator (f s)
  have hG (s : ℝ) : AEStronglyMeasurable (G s) μ := by
    by_cases hs : s ∈ t
    · simp only [G, indicator_of_mem hs]
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 (htm s hs)
    · simp only [G, indicator_of_notMem hs]
      exact aestronglyMeasurable_zero
  have hD : ∀ᵐ v ∂μ.restrict (Ioi x), HasDerivAt (fun y ↦ G y v) (g v) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hd] with v hv hdv
    refine hdv.congr_of_eventuallyEq ?_
    filter_upwards [ht, gt_mem_nhds hv] with s hs hsv
    simp only [G, indicator_of_mem hs, indicator_of_mem (mem_Ioi.2 hsv)]
  refine (aestronglyMeasurable_deriv_of_ae_differentiableAt (f := G)
    (fun s ↦ (hG s).restrict) (hD.mono fun _ h ↦ h.differentiableAt)).congr ?_
  exact hD.mono fun _ h ↦ h.deriv

/-- The derivative `t ↦ fderiv 𝕜 (f t) x` at a fixed point `x` of a family of functions on a
finite-dimensional space is almost everywhere strongly measurable in the parameter, when every
`t ↦ f t y` is and almost every `f t` is differentiable at `x`. No regularity in the parameter
is assumed. -/
theorem aestronglyMeasurable_fderiv_of_ae_differentiableAt {𝕜 α E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace α]
    {μ : Measure α} {f : α → E → F} {x : E} (hf : ∀ y, AEStronglyMeasurable (fun t ↦ f t y) μ)
    (hd : ∀ᵐ t ∂μ, DifferentiableAt 𝕜 (f t) x) :
    AEStronglyMeasurable (fun t ↦ fderiv 𝕜 (f t) x) μ := by
  -- Each directional derivative is the derivative in `s` of `f t (x + s v)` at `0`.
  have happ (v : E) : AEStronglyMeasurable (fun t ↦ fderiv 𝕜 (f t) x v) μ := by
    have hl : HasDerivAt (fun s : 𝕜 ↦ x + s • v) v 0 := by
      simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : 𝕜)) v)
    have h : ∀ᵐ t ∂μ, HasDerivAt (fun s : 𝕜 ↦ f t (x + s • v)) (fderiv 𝕜 (f t) x v) 0 := by
      filter_upwards [hd] with t ht
      exact HasFDerivAt.comp_hasDerivAt (0 : 𝕜) (by simpa using ht.hasFDerivAt) hl
    refine (aestronglyMeasurable_deriv_of_ae_differentiableAt (f := fun s t ↦ f t (x + s • v))
      (θ := 0) (fun s ↦ hf _) (h.mono fun t ht ↦ ht.differentiableAt)).congr ?_
    filter_upwards [h] with t ht
    exact ht.deriv
  -- A linear map on a finite-dimensional space is determined by its values on a basis.
  let b := Module.finBasis 𝕜 E
  have hsum : (fun t ↦ fderiv 𝕜 (f t) x) = fun t ↦ ∑ i,
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (fderiv 𝕜 (f t) x (b i)) := by
    funext t
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', b.coord_apply]
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 E F
      (LinearMap.toContinuousLinearMap (b.coord i))).continuous.comp_aestronglyMeasurable
      (happ (b i))

open Set in
/-- For a family of functions `f · ω` that is jointly measurable on `U × Ω`, the derivative
`(x, ω) ↦ fderiv 𝕜 (f · ω) x v` in a fixed direction `v` is almost everywhere strongly measurable
on `U × Ω`, when `U` is open and almost every member of the family is differentiable on `U`. -/
theorem aestronglyMeasurable_fderiv_apply_prod {𝕜 E F Ω : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace Ω] {μ : Measure E}
    [μ.IsAddRightInvariant] [SFinite μ] {P : Measure Ω} [SFinite P] {f : E → Ω → F} {U : Set E}
    (hU : IsOpen U) (hf : AEStronglyMeasurable (Function.uncurry f) ((μ.restrict U).prod P))
    (hd : ∀ᵐ ω ∂P, DifferentiableOn 𝕜 (f · ω) U) (v : E) :
    AEStronglyMeasurable (fun p : E × Ω ↦ fderiv 𝕜 (f · p.2) p.1 v) ((μ.restrict U).prod P) := by
  have hprod : (μ.restrict U).prod P = (μ.prod P).restrict (U ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  -- Extend the family by zero outside `U`, so that it can be translated along `v`.
  let G (p : E × Ω) : F := (U ×ˢ univ).indicator (Function.uncurry f) p
  have hG : AEStronglyMeasurable G (μ.prod P) := by
    rw [hprod] at hf
    exact (aestronglyMeasurable_indicator_iff (hU.measurableSet.prod .univ)).2 hf
  have hshift (s : 𝕜) : AEStronglyMeasurable (fun p : E × Ω ↦ G (p.1 + s • v, p.2))
      ((μ.restrict U).prod P) := by
    rw [hprod]
    exact (hG.comp_measurePreserving
      ((measurePreserving_add_right μ (s • v)).prod (MeasurePreserving.id P))).restrict
  have hderiv : ∀ᵐ p ∂(μ.restrict U).prod P,
      HasDerivAt (fun s : 𝕜 ↦ G (p.1 + s • v, p.2)) (fderiv 𝕜 (f · p.2) p.1 v) 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hU.measurableSet),
      Measure.quasiMeasurePreserving_snd.ae hd] with p hpU hp
    have hloc : (fun y ↦ G (y, p.2)) =ᶠ[nhds p.1] (f · p.2) :=
      (hU.eventually_mem hpU).mono fun y hy ↦ indicator_of_mem (mk_mem_prod hy (mem_univ p.2)) _
    exact ((hp.differentiableAt (hU.mem_nhds hpU)).hasFDerivAt.congr_of_eventuallyEq
      hloc).hasLineDerivAt v
  refine (aestronglyMeasurable_deriv_of_ae_differentiableAt hshift
    (hderiv.mono fun p hp ↦ hp.differentiableAt)).congr ?_
  exact hderiv.mono fun p hp ↦ hp.deriv

/-- The derivative of an arbitrary function, applied to a fixed vector `y`, is almost everywhere
strongly measurable for every measure. Unlike `measurable_fderiv_apply_const`, this needs no
measurable structure on the target. No differentiability is assumed, the derivative being `0`
where `f` is not differentiable. -/
theorem aestronglyMeasurable_fderiv_apply_const (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [SecondCountableTopology F] {μ : Measure E} (f : E → F) (y : E) :
    AEStronglyMeasurable (fun x ↦ fderiv 𝕜 f x y) μ := by
  borelize F
  exact (measurable_fderiv_apply_const 𝕜 f y).aestronglyMeasurable

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopologyEither (E →L[𝕜] F) E]

/-- The derivative of an arbitrary function, applied to a vector, is jointly measurable in the
point and the vector. No differentiability is assumed, the derivative being `0` where `f` is not
differentiable. -/
@[fun_prop]
theorem measurable_fderiv_apply (f : E → F) : Measurable fun p : E × E ↦ fderiv 𝕜 f p.1 p.2 := by
  borelize (E →L[𝕜] F)
  exact ContinuousLinearMap.measurable_apply₂.comp ((measurable_fderiv 𝕜 f).prodMap measurable_id)

/-- The Jacobian determinant of an arbitrary self-map of a finite-dimensional space is measurable.
No differentiability is assumed, the derivative being `0` where `f` is not differentiable. -/
@[fun_prop]
theorem measurable_det_fderiv [CompleteSpace 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [FiniteDimensional 𝕜 E] (f : E → E) : Measurable fun x ↦ (fderiv 𝕜 f x).det := by
  have := FiniteDimensional.completeSpace 𝕜 E
  borelize (E →L[𝕜] E)
  exact ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv 𝕜 f)

/-- The geometric Jacobian `x ↦ (fderiv ℝ f x).normDet` of an arbitrary map between
finite-dimensional real inner product spaces is measurable, in any codimension. No
differentiability is assumed, the derivative being `0` where `f` is not differentiable. -/
@[fun_prop]
theorem measurable_normDet_fderiv {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : U → V) :
    Measurable fun x ↦ (fderiv ℝ f x).normDet :=
  ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ f)

variable {𝕜}

omit [SecondCountableTopologyEither (E →L[𝕜] F) E] in
/-- The regular part `f⁻¹(I) ∩ {Df ≠ 0}` of the preimage of a measurable set is measurable, for
every function `f`: the function is continuous on its regular set, which is measurable. -/
theorem measurableSet_preimage_inter_setOf_fderiv_ne_zero {f : E → F} {I : Set F}
    (hI : MeasurableSet I) : MeasurableSet (f ⁻¹' I ∩ {x | fderiv 𝕜 f x ≠ 0}) := by
  classical
  have hR : MeasurableSet {x | fderiv 𝕜 f x ≠ 0} :=
    (measurableSet_singleton 0).compl.preimage (measurable_fderiv 𝕜 f)
  have hk : Measurable ({x | fderiv 𝕜 f x ≠ 0}.piecewise f 0) :=
    ContinuousOn.measurable_piecewise
      (fun x hx ↦ (differentiableAt_of_fderiv_ne_zero hx).continuousAt.continuousWithinAt)
      continuousOn_const hR
  convert (hk hI).inter hR using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_left_iff]
  intro hx
  rw [Set.piecewise_eq_of_mem _ _ _ hx]

end TauCeti

namespace LipschitzOnWith

open scoped NNReal

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {s : Set E} {u : E → F} {L : ℝ≥0}

/-- The Fréchet derivative on an open set is almost everywhere bounded by the Lipschitz
constant. -/
theorem ae_norm_fderiv_le (hu : LipschitzOnWith L u s) (hs : IsOpen s) :
    ∀ᵐ x ∂μ.restrict s, ‖fderiv 𝕜 u x‖ ≤ L := by
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact norm_fderiv_le_of_lipschitzOn 𝕜 (hs.mem_nhds hx) hu

/-- The derivative in a given direction on an open set is almost everywhere bounded by the
Lipschitz constant times the norm of that direction. -/
theorem ae_norm_fderiv_apply_le (hu : LipschitzOnWith L u s) (hs : IsOpen s) (w : E) :
    ∀ᵐ x ∂μ.restrict s, ‖fderiv 𝕜 u x w‖ ≤ (L : ℝ) * ‖w‖ :=
  (hu.ae_norm_fderiv_le 𝕜 (μ := μ) hs).mono fun x hx ↦
    ((fderiv 𝕜 u x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg w))

end LipschitzOnWith
