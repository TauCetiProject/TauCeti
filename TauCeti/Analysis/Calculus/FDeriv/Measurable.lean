/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.MeasureTheory.Measure.Prod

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

The derivative in a parameter, `x ↦ deriv (fun t ↦ f t x) θ`, of a family of functions `f t` that
is almost everywhere differentiable at `θ` is almost everywhere strongly measurable as soon as
`f t` is for parameters `t ≠ θ` arbitrarily close to `θ`: it is the almost everywhere limit of the
difference quotients along a sequence of such parameters. Conversely, the derivative
`t ↦ fderiv 𝕜 (f t) x` at a fixed point of a family of functions on a finite-dimensional space is
almost everywhere strongly measurable in the parameter `t` whenever the values `f t y` are for `y`
near `x` and almost every `f t` is differentiable at `x`: its values on a basis are such
derivatives in a parameter. The derivative in one direction needs no finite dimension.
Applied to translates, this makes the derivative `(t, x) ↦ fderiv 𝕜 (f t) x` jointly almost
everywhere strongly measurable for every measure on the product, when `(t, x) ↦ f t x` is
strongly measurable.

## Main results

* `TauCeti.measurable_fderiv_apply`: the map `(x, y) ↦ fderiv 𝕜 f x y` is measurable.
* `TauCeti.aestronglyMeasurable_fderiv_apply_const`: for a fixed vector `y`, the map
  `x ↦ fderiv 𝕜 f x y` is almost everywhere strongly measurable for every measure.
* `TauCeti.measurable_fderiv_fderiv_apply_const`: for fixed vectors `v` and `w`, the second
  derivative `x ↦ D²f(x) v w` is measurable.
* `TauCeti.measurable_det_fderiv`: the Jacobian determinant `x ↦ det (fderiv 𝕜 f x)` is
  measurable.
* `TauCeti.measurable_normDet_fderiv`: the geometric Jacobian `x ↦ (fderiv ℝ f x).normDet` is
  measurable.
* `TauCeti.measurableSet_preimage_inter_setOf_fderiv_ne_zero`: the regular part
  `f⁻¹(I) ∩ {Df ≠ 0}` of the preimage of a measurable set is measurable.
* `TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt`: the derivative in a parameter of
  an almost everywhere differentiable family is measurable, if the functions of the family are for
  parameters arbitrarily close to the point.
* `TauCeti.aestronglyMeasurable_of_hasDerivAt_Ioi` gives the corresponding result on moving
  open rays, assuming measurability only for parameters arbitrarily close to the point, each slice
  on its own ray.
* `TauCeti.aestronglyMeasurable_fderiv_apply_of_ae_differentiableAt`: a directional derivative at a
  fixed point of a family of functions on a normed space is measurable in the parameter when the
  values near that point are and almost every member is differentiable there.
* `TauCeti.aestronglyMeasurable_fderiv_of_ae_differentiableAt`: the derivative at a fixed point
  of a family of functions on a finite-dimensional space is measurable in the parameter when the
  values near that point are and almost every member is differentiable there.
* `TauCeti.aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt`: the derivative
  `(t, x) ↦ fderiv 𝕜 (f t) x` of a strongly measurable family of functions on a
  finite-dimensional space is almost everywhere strongly measurable for every measure on the
  product under which `f t` is almost everywhere differentiable at `x`.
* `TauCeti.aestronglyMeasurable_fderiv_left_of_ae_differentiableAt`: the same with the parameter in
  the second variable.
* `TauCeti.ae_prod_differentiableAt_left`: if almost every member of a family is differentiable at
  the points of a set, then the family is differentiable in the first variable at almost every pair
  of a point of the set and a parameter.
* `TauCeti.aemeasurable_ofReal_abs_det_fderiv_left_of_ae_differentiableAt`: the absolute Jacobian
  determinant of a measurable family of self-maps is almost everywhere measurable jointly in the
  point and the parameter.
* `LipschitzOnWith.ae_norm_fderiv_le` and `LipschitzOnWith.ae_norm_fderiv_apply_le`: a Lipschitz
  constant bounds the derivative and its evaluation in a fixed direction almost everywhere
  on an open set.

## References

`TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt` and
`TauCeti.aestronglyMeasurable_fderiv_of_ae_differentiableAt` need measurability only near the
point, as in LML (https://github.com/anhhuyalex/LML at commit
93778672ff3007b90105bd134be23350752feb30, Apache 2.0), file
`LeanMachineLearning/ForMathlib/MeasureTheory/Function/AEStronglyMeasurableDeriv.lean`
(`MeasureTheory.aestronglyMeasurable_of_hasDerivAt_param_of_eventually`,
`MeasureTheory.aestronglyMeasurable_of_hasFDerivAt_param_of_eventually`); the first one asks for
it only at parameters arbitrarily close to the point.
-/

public section

open MeasureTheory

namespace TauCeti

open Filter in
open scoped Topology in
/-- The derivative `x ↦ deriv (fun t ↦ f t x) θ` in a parameter of a family of functions `f t` is
almost everywhere strongly measurable, when the family is almost everywhere differentiable in the
parameter at `θ` and `f t` is almost everywhere strongly measurable for parameters `t ≠ θ`
arbitrarily close to `θ`. Nothing is assumed on the other functions `f t`, nor on `f θ`. -/
theorem aestronglyMeasurable_deriv_of_ae_differentiableAt {𝕜 α F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace α]
    {μ : Measure α} {f : 𝕜 → α → F} {θ : 𝕜} (hf : ∃ᶠ t in 𝓝[≠] θ, AEStronglyMeasurable (f t) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt 𝕜 (fun t ↦ f t x) θ) :
    AEStronglyMeasurable (fun x ↦ deriv (fun t ↦ f t x) θ) μ := by
  obtain ⟨u, hu, hfu⟩ := exists_seq_forall_of_frequently hf
  have hθ : AEStronglyMeasurable (f θ) μ := aestronglyMeasurable_of_tendsto_ae atTop hfu <|
    hd.mono fun x hx ↦ hx.continuousAt.tendsto.comp (hu.mono_right nhdsWithin_le_nhds)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ ((hfu n).sub hθ).const_smul (u n - θ)⁻¹)
    (hd.mono fun x hx ↦ hx.hasDerivAt.tendsto_slope.comp hu)

open Filter Set in
open scoped Topology in
/-- A derivative in the parameter at `x` is almost everywhere strongly measurable on
`(x, ∞)` if, for parameters `s ≠ x` arbitrarily close to `x`, the slice `f s` is almost
everywhere strongly measurable on `(s, ∞)`. Nothing is assumed on the other slices. -/
theorem aestronglyMeasurable_of_hasDerivAt_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {x : ℝ} {f : ℝ → ℝ → E} {g : ℝ → E}
    (hm : ∃ᶠ s in 𝓝[≠] x, AEStronglyMeasurable (f s) (μ.restrict (Ioi s)))
    (hd : ∀ᵐ v ∂μ.restrict (Ioi x), HasDerivAt (fun y ↦ f y v) (g v) x) :
    AEStronglyMeasurable g (μ.restrict (Ioi x)) := by
  -- Extend each slice by zero. For fixed `v > x` this changes no slice with parameter near `x`.
  let G := fun s ↦ (Ioi s).indicator (f s)
  have hG : ∃ᶠ s in 𝓝[≠] x, AEStronglyMeasurable (G s) (μ.restrict (Ioi x)) := hm.mono fun s hs ↦
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hs).restrict
  have hD : ∀ᵐ v ∂μ.restrict (Ioi x), HasDerivAt (fun y ↦ G y v) (g v) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hd] with v hv hdv
    refine hdv.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hv] with s hsv
    exact indicator_of_mem (mem_Ioi.2 hsv) _
  refine (aestronglyMeasurable_deriv_of_ae_differentiableAt (f := G) hG
    (hD.mono fun _ h ↦ h.differentiableAt)).congr ?_
  exact hD.mono fun _ h ↦ h.deriv

open Filter in
open scoped Topology in
/-- The directional derivative `t ↦ fderiv 𝕜 (f t) x v` at a fixed point `x` of a family of
functions on a normed space is almost everywhere strongly measurable in the parameter, when
`t ↦ f t y` is for every `y` near `x` and almost every `f t` is differentiable at `x`. -/
theorem aestronglyMeasurable_fderiv_apply_of_ae_differentiableAt {𝕜 α E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [MeasurableSpace α] {μ : Measure α} {f : α → E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t ↦ f t y) μ)
    (hd : ∀ᵐ t ∂μ, DifferentiableAt 𝕜 (f t) x) (v : E) :
    AEStronglyMeasurable (fun t ↦ fderiv 𝕜 (f t) x v) μ := by
  -- This is the derivative in `s` of `f t (x + s v)` at `0`.
  have hl : HasDerivAt (fun s : 𝕜 ↦ x + s • v) v 0 := by
    simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : 𝕜)) v)
  have hline : Tendsto (fun s : 𝕜 ↦ x + s • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa using hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h : ∀ᵐ t ∂μ, HasDerivAt (fun s : 𝕜 ↦ f t (x + s • v)) (fderiv 𝕜 (f t) x v) 0 := by
    filter_upwards [hd] with t ht
    exact HasFDerivAt.comp_hasDerivAt (0 : 𝕜) (by simpa using ht.hasFDerivAt) hl
  refine (aestronglyMeasurable_deriv_of_ae_differentiableAt (f := fun s t ↦ f t (x + s • v))
    (θ := 0) (hline.eventually hf).frequently (h.mono fun t ht ↦ ht.differentiableAt)).congr ?_
  filter_upwards [h] with t ht
  exact ht.deriv

open Filter in
open scoped Topology in
/-- The derivative `t ↦ fderiv 𝕜 (f t) x` at a fixed point `x` of a family of functions on a
finite-dimensional space is almost everywhere strongly measurable in the parameter, when
`t ↦ f t y` is for every `y` near `x` and almost every `f t` is differentiable at `x`. No
regularity in the parameter is assumed. -/
theorem aestronglyMeasurable_fderiv_of_ae_differentiableAt {𝕜 α E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace α]
    {μ : Measure α} {f : α → E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t ↦ f t y) μ)
    (hd : ∀ᵐ t ∂μ, DifferentiableAt 𝕜 (f t) x) :
    AEStronglyMeasurable (fun t ↦ fderiv 𝕜 (f t) x) μ := by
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
      (aestronglyMeasurable_fderiv_apply_of_ae_differentiableAt hf hd (b i))

/-- The derivative `(t, x) ↦ fderiv 𝕜 (f t) x` of a family of functions on a finite-dimensional
space is almost everywhere strongly measurable jointly in the parameter and the point, for every
measure on the product, when `(t, x) ↦ f t x` is strongly measurable and `f t` is differentiable
at `x` for almost every `(t, x)`. No regularity in the parameter is assumed. -/
theorem aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt {𝕜 α E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [MeasurableSpace α] {μ : Measure (α × E)} {f : α → E → F}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hd : ∀ᵐ p ∂μ, DifferentiableAt 𝕜 (f p.1) p.2) :
    AEStronglyMeasurable (Function.uncurry fun t ↦ fderiv 𝕜 (f t)) μ := by
  -- The derivative of `f t` at `x` is the derivative at `0` of its translate by `x`.
  refine (aestronglyMeasurable_fderiv_of_ae_differentiableAt (x := (0 : E))
    (f := fun p y ↦ f p.1 (p.2 + y))
    (.of_forall fun y ↦ (hf.comp_measurable (measurable_fst.prodMk
      (measurable_snd.add_const y))).aestronglyMeasurable)
    (hd.mono fun p hp ↦ DifferentiableAt.comp (g := f p.1) (0 : E) (by simpa using hp)
      (differentiableAt_id.const_add p.2))).congr
    (.of_forall fun p ↦ ?_)
  simp only [Function.uncurry_def]
  rw [fderiv_comp_add_left (f := f p.1), add_zero]

/-- The derivative `(x, t) ↦ fderiv 𝕜 (f · t) x` in the first variable is almost everywhere strongly
measurable jointly in the point and the parameter, for every measure on the product, when
`(x, t) ↦ f x t` is strongly measurable and `f · t` is differentiable at `x` for almost every
`(x, t)`. This is `TauCeti.aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt` with the
parameter in the second variable. -/
theorem aestronglyMeasurable_fderiv_left_of_ae_differentiableAt {𝕜 α E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [MeasurableSpace α] {μ : Measure (E × α)} {f : E → α → F}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hd : ∀ᵐ p ∂μ, DifferentiableAt 𝕜 (fun x ↦ f x p.2) p.1) :
    AEStronglyMeasurable (fun p : E × α ↦ fderiv 𝕜 (fun x ↦ f x p.2) p.1) μ :=
  (aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt (μ := μ.map Prod.swap)
    (f := fun t x ↦ f x t) (hf.comp_measurable measurable_swap)
    (MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff.2 hd)).comp_measurable measurable_swap

/-- If `f · t` is differentiable at every point of `s` for almost every parameter `t`, then it is
differentiable at `x` for almost every pair `(x, t)` with `x ∈ s`. This supplies the hypothesis of
`TauCeti.aestronglyMeasurable_fderiv_left_of_ae_differentiableAt` for a product measure. -/
theorem ae_prod_differentiableAt_left {𝕜 α E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [MeasurableSpace α] {μ : Measure E} {ν : Measure α} {f : E → α → F}
    {s : Set E} (hs : NullMeasurableSet s μ)
    (hd : ∀ᵐ t ∂ν, ∀ x ∈ s, DifferentiableAt 𝕜 (fun y ↦ f y t) x) :
    ∀ᵐ p ∂(μ.restrict s).prod ν, DifferentiableAt 𝕜 (fun y ↦ f y p.2) p.1 :=
  (Measure.ae_prod_fst_and_snd (ae_restrict_mem₀ hs) hd).mono fun _ h ↦ h.2 _ h.1

/-- The absolute Jacobian determinant `(x, t) ↦ |det (fderiv ℝ (f · t) x)|` in the first variable of
a measurable family of self-maps of a finite-dimensional space is almost everywhere measurable
jointly in the point and the parameter, for every measure on the product under which `f · t` is
differentiable at `x` for almost every `(x, t)`. It is stated in `ℝ≥0∞`, as the density in the area
formula. -/
theorem aemeasurable_ofReal_abs_det_fderiv_left_of_ae_differentiableAt {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace α] {μ : Measure (E × α)} {f : E → α → E}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hd : ∀ᵐ p ∂μ, DifferentiableAt ℝ (fun x ↦ f x p.2) p.1) :
    AEMeasurable (fun p : E × α ↦ ENNReal.ofReal |(fderiv ℝ (fun x ↦ f x p.2) p.1).det|) μ :=
  ((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_aestronglyMeasurable
    (aestronglyMeasurable_fderiv_left_of_ae_differentiableAt hf hd)).aemeasurable.ennreal_ofReal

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

omit [SecondCountableTopologyEither (E →L[𝕜] F) E] in
/-- The second derivative of an arbitrary function, applied to two fixed vectors, is measurable. No
differentiability is assumed, the derivatives being `0` where they do not exist. -/
@[fun_prop]
theorem measurable_fderiv_fderiv_apply_const (f : E → F) (v w : E) :
    Measurable fun x ↦ fderiv 𝕜 (fderiv 𝕜 f) x v w := by
  borelize (E →L[𝕜] F)
  exact (ContinuousLinearMap.measurable_apply w).comp
    (measurable_fderiv_apply_const 𝕜 (fderiv 𝕜 f) v)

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
