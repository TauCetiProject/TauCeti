/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Data.List.Sublists
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Bogovskii's formula

Let `E` be a real normed space of dimension `d` with an additive Haar measure `μ`. For a
weight `w` and a density `f`, two continuous compactly supported real functions on `E`,
*Bogovskii's field* is

`B_w f (x) = ∫ f(y) (∫_{s > 1} w(y + s (x - y)) s ^ (d - 1) ds) (x - y) dμ(y)`

(`TauCeti.bogovskiiField`). It is an explicit right inverse of the divergence that preserves
compact supports: for `C¹` data, with `div u (x) = trace (Du(x))`,

`div (B_w f) = (∫ w) f - (∫ f) w`,

which is `f` when `w` has integral one and `f` has integral zero. The integral of `f` has to
vanish, since the divergence of a compactly supported field integrates to zero.

The value `B_w f (x)` only involves the points `y` of the support of `f` for which the ray from `y`
through `x` meets the support of `w` beyond `x`. So `B_w f` lives on the union of the segments
joining the support of `f` to the support of `w`, and it stays inside every set that contains the
support of `f` and is star-shaped about each point of the support of `w`.

Bogovskii's field is antisymmetric, `B_w f = -B_f w`: with `z = y + s (x - y)` and
`1 / s + 1 / t = 1`, one has `y = z + t (x - z)`, so that `y` and `z` play symmetric roles. The
substitution exchanges the ranges `1 < s < 2` and `2 < t`, and gives

`B_w f (x) = A_{f, w} (x) - A_{w, f} (x)`,
`A_{a, b} (x) = ∫ ∫_{1 < s < 2} a(y) b(y + s (x - y)) s ^ (d - 1) (x - y) ds dμ(y)`,

where the integrands are as regular as the data and have compact support. All the regularity
statements below rest on this decomposition.

## Main definitions

* `TauCeti.bogovskiiField`: Bogovskii's field `B_w f`.
* `MeasureTheory.Measure.bogovskiiNearField`: the nonsingular near-field part `A_{a, b}` coming
  from `1 ≤ s ≤ 2`.

## Main results

* `MeasureTheory.Measure.bogovskiiField_eq_sub_bogovskiiNearField`: `B_w f = A_{f, w} - A_{w, f}`.
* `MeasureTheory.Measure.bogovskiiNearField_zero_left`,
  `MeasureTheory.Measure.bogovskiiNearField_zero_right`,
  `MeasureTheory.Measure.bogovskiiNearField_smul_left`,
  `MeasureTheory.Measure.bogovskiiNearField_smul_right`,
  `MeasureTheory.Measure.bogovskiiNearField_add_left`,
  `MeasureTheory.Measure.bogovskiiNearField_add_right`: algebraic properties of `A_{a, b}`.
* `MeasureTheory.Measure.integrable_bogovskiiNearField_integrand`,
  `MeasureTheory.Measure.integrable_fderiv_bogovskiiNearField_integrand`: integrability of the
  integrands defining `A_{a, b}` and its derivative.
* `MeasureTheory.Measure.contDiff_bogovskiiNearField`: `A_{a, b}` is `Cⁿ` when `a` is continuous
  with compact support and `b` is `Cⁿ`.
* `MeasureTheory.Measure.hasFDerivAt_bogovskiiNearField`: differentiating `A_{a, b}` under the
  integral sign.
* `MeasureTheory.Measure.trace_fderiv_bogovskiiNearField`: divergence of `A_{a, b}`.
* `MeasureTheory.Measure.fderiv_bogovskiiNearField_apply`:
  `∂_v A_{a, b} = A_{∂_v a, b} + A_{a, ∂_v b}`.
* `MeasureTheory.Measure.hasFDerivAt_bogovskiiField`: derivative of `B_w f` as the difference of
  the derivatives of `A_{f, w}` and `A_{w, f}`.

* `TauCeti.trace_fderiv_bogovskiiField`: `div (B_w f) = (∫ w) f - (∫ f) w`, and
  `TauCeti.trace_fderiv_bogovskiiField_eq`: `div (B_w f) = f` if `∫ w = 1` and `∫ f = 0`; in the
  coordinates of `EuclideanSpace ℝ ι`, `TauCeti.sum_fderiv_bogovskiiField_apply_eq`.
* `TauCeti.contDiff_bogovskiiField`: `B_w f` is `Cⁿ` if `w` and `f` are.
* `TauCeti.fderiv_bogovskiiField_apply`: `∂_v (B_w f) = B_w (∂_v f) + B_{∂_v w} f`. For
  mixed derivatives along a list of directions, `TauCeti.iteratedFDerivAlong_bogovskiiField`, with
  the binomial formula `TauCeti.iteratedFDerivAlong_replicate_bogovskiiField` for `∂_v ^ n`.
* `TauCeti.support_bogovskiiField_subset`, `TauCeti.tsupport_bogovskiiField_subset_convexJoin`,
  `TauCeti.tsupport_bogovskiiField_subset`: the support of `B_w f`.
* `TauCeti.bogovskiiField_swap`: `B_w f = -B_f w`.
* `TauCeti.bogovskiiField_real`: on the real line,
  `B_w f (x) = (∫ w) ∫_{y ≤ x} f - (∫ f) ∫_{y ≤ x} w`.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity
  of an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), 1037–1040.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  second edition, Springer (2011), Lemma III.3.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Bogovskii's field** with weight `w` and density `f`,
`B_w f (x) = ∫ f(y) (∫_{s > 1} w(y + s (x - y)) s ^ (d - 1) ds) (x - y) dμ(y)`, where `d` is the
dimension of the space. For `C¹` functions with compact support, `∫ w = 1` and `∫ f = 0`, it is a
compactly supported field with divergence `f`. -/
def bogovskiiField (w f : E → ℝ) (x : E) (μ : Measure E := by volume_tac) : E :=
  ∫ y, (f y * ∫ s in Ioi (1 : ℝ), w (y + s • (x - y)) * s ^ (finrank ℝ E - 1)) • (x - y) ∂μ

/-- The integral defining Bogovskii's field. -/
theorem bogovskiiField_def (w f : E → ℝ) (x : E) (μ : Measure E) :
    bogovskiiField w f x μ =
      ∫ y, (f y * ∫ s in Ioi (1 : ℝ), w (y + s • (x - y)) * s ^ (finrank ℝ E - 1)) •
        (x - y) ∂μ :=
  (rfl)

/-! ### Support -/

/-- Bogovskii's field vanishes off the segments joining a point where `f` does not vanish to a
point where `w` does not vanish. -/
theorem support_bogovskiiField_subset (w f : E → ℝ) (μ : Measure E) :
    Function.support (fun x ↦ bogovskiiField w f x μ) ⊆
      convexJoin ℝ (Function.support f) (Function.support w) := by
  intro x hx
  by_contra h
  refine hx (integral_eq_zero_of_ae (.of_forall fun y ↦ ?_))
  by_cases hy : f y = 0
  · simp [hy]
  suffices H : ∫ s in Ioi (1 : ℝ), w (y + s • (x - y)) * s ^ (finrank ℝ E - 1) = 0 by simp [H]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hs : (1 : ℝ) < s := hs
  have hs0 : 0 < s := one_pos.trans hs
  suffices H : w (y + s • (x - y)) = 0 by simp [H]
  by_contra hw
  refine h (mem_convexJoin.2 ⟨y, hy, _, hw, ?_⟩)
  rw [segment_eq_image']
  refine ⟨s⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hs.le⟩, ?_⟩
  simp [smul_smul, inv_mul_cancel₀ hs0.ne']

/-- For compactly supported data, the closed support of Bogovskii's field lies in the union of the
segments joining the closed support of `f` to that of `w`. -/
theorem tsupport_bogovskiiField_subset_convexJoin {w f : E → ℝ} (hw : HasCompactSupport w)
    (hf : HasCompactSupport f) (μ : Measure E) :
    tsupport (fun x ↦ bogovskiiField w f x μ) ⊆ convexJoin ℝ (tsupport f) (tsupport w) :=
  closure_minimal ((support_bogovskiiField_subset w f μ).trans
      (convexJoin_mono (subset_tsupport f) (subset_tsupport w)))
    (hf.isCompact.convexJoin hw.isCompact).isClosed

/-- Bogovskii's field of compactly supported data has compact support. -/
theorem hasCompactSupport_bogovskiiField {w f : E → ℝ} (hw : HasCompactSupport w)
    (hf : HasCompactSupport f) (μ : Measure E) : HasCompactSupport fun x ↦ bogovskiiField w f x μ :=
  (hf.isCompact.convexJoin hw.isCompact).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_bogovskiiField_subset_convexJoin hw hf μ)

/-- If a set `Ω` is star-shaped about each point of the support of `w`, then Bogovskii's field is
supported in `Ω` as soon as `f` is. -/
theorem tsupport_bogovskiiField_subset {w f : E → ℝ} (hw : HasCompactSupport w)
    (hf : HasCompactSupport f) {Ω : Set E} (hΩ : ∀ z ∈ tsupport w, StarConvex ℝ z Ω)
    (hfΩ : tsupport f ⊆ Ω) (μ : Measure E) : tsupport (fun x ↦ bogovskiiField w f x μ) ⊆ Ω := by
  refine (tsupport_bogovskiiField_subset_convexJoin hw hf μ).trans fun x hx ↦ ?_
  obtain ⟨y, hy, z, hz, hx⟩ := mem_convexJoin.1 hx
  exact (hΩ z hz).segment_subset (hfΩ hy) (segment_symm ℝ y z ▸ hx)

/-! ### The near field

The part `A_{a, b}` of the field coming from `1 ≤ s ≤ 2`, where nothing is singular. -/

end TauCeti

namespace MeasureTheory.Measure

open MeasureTheory Module Set TauCeti
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The nonsingular part `A_{a, b}` of Bogovskii's field coming from `1 ≤ s ≤ 2`:
`A_{a, b} (x) = ∫ ∫_{1 ≤ s ≤ 2} a(y) b(y + s (x - y)) s ^ (d - 1) (x - y) ds dμ(y)`. -/
def bogovskiiNearField (μ : Measure E) (a b : E → ℝ) (x : E) : E :=
  ∫ p, (a p.1 * b (p.1 + p.2 • (x - p.1)) * p.2 ^ (finrank ℝ E - 1)) • (x - p.1)
    ∂(μ.prod (volume.restrict (Icc (1 : ℝ) 2)))

/-- The integral defining `MeasureTheory.Measure.bogovskiiNearField`. -/
theorem bogovskiiNearField_def (μ : Measure E) (a b : E → ℝ) (x : E) :
    μ.bogovskiiNearField a b x =
      ∫ p, (a p.1 * b (p.1 + p.2 • (x - p.1)) * p.2 ^ (finrank ℝ E - 1)) • (x - p.1)
        ∂(μ.prod (volume.restrict (Icc (1 : ℝ) 2))) :=
  (rfl)

/-- The near field of the zero density vanishes. -/
@[simp]
theorem bogovskiiNearField_zero_left (μ : Measure E) (b : E → ℝ) (x : E) :
    μ.bogovskiiNearField 0 b x = 0 := by
  simp [bogovskiiNearField]

/-- The near field of the zero weight vanishes. -/
@[simp]
theorem bogovskiiNearField_zero_right (μ : Measure E) (a : E → ℝ) (x : E) :
    μ.bogovskiiNearField a 0 x = 0 := by
  simp [bogovskiiNearField]

/-- The near field is homogeneous in the density. -/
theorem bogovskiiNearField_smul_left (μ : Measure E) (c : ℝ) (a b : E → ℝ) (x : E) :
    μ.bogovskiiNearField (c • a) b x = c • μ.bogovskiiNearField a b x := by
  simp only [bogovskiiNearField, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_smul, smul_smul]

/-- The near field is homogeneous in the weight. -/
theorem bogovskiiNearField_smul_right (μ : Measure E) (c : ℝ) (a b : E → ℝ) (x : E) :
    μ.bogovskiiNearField a (c • b) x = c • μ.bogovskiiNearField a b x := by
  simp only [bogovskiiNearField, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_smul, smul_smul,
    mul_left_comm _ c]

section Kernel

/-- The integrand of Bogovskii's field, with density `a` and weight `b`. -/
private def segmentKernel (a b : E → ℝ) (x : E) (p : E × ℝ) : E :=
  (a p.1 * b (p.1 + p.2 • (x - p.1)) * p.2 ^ (finrank ℝ E - 1)) • (x - p.1)

omit [MeasurableSpace E] in
private theorem segmentKernel_eq_zero {a : E → ℝ} (b : E → ℝ) (x : E) {y : E}
    (hy : y ∉ tsupport a) (s : ℝ) : segmentKernel a b x (y, s) = 0 := by
  simp [segmentKernel, image_eq_zero_of_notMem_tsupport hy]

omit [MeasurableSpace E] in
private theorem continuous_segmentKernel {a b : E → ℝ} (ha : Continuous a) (hb : Continuous b)
    (x : E) : Continuous (segmentKernel a b x) := by
  unfold segmentKernel
  fun_prop

omit [MeasurableSpace E] in
private theorem continuous_uncurry_segmentKernel {a b : E → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (Function.uncurry (segmentKernel a b)) := by
  unfold segmentKernel Function.uncurry
  fun_prop

/-- The derivative of `segmentKernel a b x p` with respect to `x`. -/
private def segmentKernelDeriv (a b : E → ℝ) (x : E) (p : E × ℝ) : E →L[ℝ] E :=
  (a p.1 * p.2 ^ (finrank ℝ E - 1)) • (b (p.1 + p.2 • (x - p.1)) • ContinuousLinearMap.id ℝ E +
    (p.2 • fderiv ℝ b (p.1 + p.2 • (x - p.1))).smulRight (x - p.1))

omit [MeasurableSpace E] in
private theorem hasFDerivAt_segmentKernel (a : E → ℝ) {b : E → ℝ} (hb : Differentiable ℝ b)
    (x : E) (p : E × ℝ) :
    HasFDerivAt (fun x ↦ segmentKernel a b x p) (segmentKernelDeriv a b x p) x := by
  have h₁ : HasFDerivAt (fun x ↦ x - p.1) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const _
  have h₂ : HasFDerivAt (fun x ↦ b (p.1 + p.2 • (x - p.1)))
      (p.2 • fderiv ℝ b (p.1 + p.2 • (x - p.1))) x := by
    refine ((hb _).hasFDerivAt.comp x ((h₁.fun_const_smul p.2).const_add p.1)).congr_fderiv ?_
    ext v
    simp
  refine ((h₂.fun_smul h₁).fun_const_smul (a p.1 * p.2 ^ (finrank ℝ E - 1))).congr_of_eventuallyEq
    (.of_forall fun z ↦ ?_)
  simp only [segmentKernel, smul_smul]
  congr 1
  ring

private theorem integrable_segmentKernel_near [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {a b : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (hb : Continuous b) (x : E) :
    Integrable (segmentKernel a b x) (μ.prod (volume.restrict (Icc (1 : ℝ) 2))) :=
  integrable_prod_restrict_of_continuous (continuous_segmentKernel ha hb x) hac isCompact_Icc
    fun _ s _ hy ↦ segmentKernel_eq_zero b x hy s

private theorem integrable_segmentKernelDeriv [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {a b : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (x : E) :
    Integrable (segmentKernelDeriv a b x) (μ.prod (volume.restrict (Icc (1 : ℝ) 2))) := by
  refine integrable_prod_restrict_of_continuous ?_ hac isCompact_Icc fun y s _ hy ↦ by
    simp [segmentKernelDeriv, image_eq_zero_of_notMem_tsupport hy]
  have := hb.continuous
  have := hb.continuous_fderiv one_ne_zero
  unfold segmentKernelDeriv
  fun_prop

/-- The integrand defining `MeasureTheory.Measure.bogovskiiNearField` is integrable for any
measure finite on compact sets when the density is continuous with compact support and the weight
is continuous. -/
theorem integrable_bogovskiiNearField_integrand (μ : Measure E) [BorelSpace E]
    [IsFiniteMeasureOnCompacts μ] {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (x : E) :
    Integrable (fun p : E × ℝ ↦
        (a p.1 * b (p.1 + p.2 • (x - p.1)) * p.2 ^ (finrank ℝ E - 1)) • (x - p.1))
      (μ.prod (volume.restrict (Icc (1 : ℝ) 2))) := by
  rcases hac.eq_zero_or_finiteDimensional ℝ ha with rfl | _
  · simp
  exact integrable_segmentKernel_near ha hac hb x

/-- The derivative integrand in `MeasureTheory.Measure.hasFDerivAt_bogovskiiNearField` is
integrable for any measure finite on compact sets when the density is continuous with compact
support and the weight is `C¹`. -/
theorem integrable_fderiv_bogovskiiNearField_integrand (μ : Measure E) [BorelSpace E]
    [IsFiniteMeasureOnCompacts μ] {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : ContDiff ℝ 1 b) (x : E) :
    Integrable (fun p : E × ℝ ↦ (a p.1 * p.2 ^ (finrank ℝ E - 1)) •
        (b (p.1 + p.2 • (x - p.1)) • ContinuousLinearMap.id ℝ E +
          (p.2 • fderiv ℝ b (p.1 + p.2 • (x - p.1))).smulRight (x - p.1)))
      (μ.prod (volume.restrict (Icc (1 : ℝ) 2))) := by
  rcases hac.eq_zero_or_finiteDimensional ℝ ha with rfl | _
  · rw [show (fun p : E × ℝ ↦ ((0 : E → ℝ) p.1 * p.2 ^ (finrank ℝ E - 1)) •
        (b (p.1 + p.2 • (x - p.1)) • ContinuousLinearMap.id ℝ E +
          (p.2 • fderiv ℝ b (p.1 + p.2 • (x - p.1))).smulRight (x - p.1))) = 0 from
      funext fun _ ↦ by simp]
    exact integrable_zero (E × ℝ) (E →L[ℝ] E) _
  exact integrable_segmentKernelDeriv ha hac hb x

/-- The near field is additive in the density. -/
theorem bogovskiiNearField_add_left (μ : Measure E) [BorelSpace E] [IsFiniteMeasureOnCompacts μ]
    {a₁ a₂ b : E → ℝ} (ha₁ : Continuous a₁) (hac₁ : HasCompactSupport a₁)
    (ha₂ : Continuous a₂) (hac₂ : HasCompactSupport a₂) (hb : Continuous b) (x : E) :
    μ.bogovskiiNearField (a₁ + a₂) b x =
      μ.bogovskiiNearField a₁ b x + μ.bogovskiiNearField a₂ b x := by
  have h₁ := μ.integrable_bogovskiiNearField_integrand ha₁ hac₁ hb x
  have h₂ := μ.integrable_bogovskiiNearField_integrand ha₂ hac₂ hb x
  simp only [bogovskiiNearField_def]
  rw [← integral_add h₁ h₂]
  simp only [Pi.add_apply, add_mul, add_smul]

/-- The near field is additive in the weight. -/
theorem bogovskiiNearField_add_right (μ : Measure E) [BorelSpace E] [IsFiniteMeasureOnCompacts μ]
    {a b₁ b₂ : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (x : E) :
    μ.bogovskiiNearField a (b₁ + b₂) x =
      μ.bogovskiiNearField a b₁ x + μ.bogovskiiNearField a b₂ x := by
  have h₁ := μ.integrable_bogovskiiNearField_integrand ha hac hb₁ x
  have h₂ := μ.integrable_bogovskiiNearField_integrand ha hac hb₂ x
  simp only [bogovskiiNearField_def]
  rw [← integral_add h₁ h₂]
  simp only [Pi.add_apply, mul_add, add_mul, add_smul]

/-- The near field `A_{a, b}` is `Cⁿ` when `a` is continuous with compact support and `b` is
`Cⁿ`, for any measure finite on compact sets. -/
theorem contDiff_bogovskiiNearField (μ : Measure E) [BorelSpace E] [IsFiniteMeasureOnCompacts μ]
    {n : ℕ∞} {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (μ.bogovskiiNearField a b) := by
  rcases hac.eq_zero_or_finiteDimensional ℝ ha with rfl | _
  · rw [show μ.bogovskiiNearField 0 b = fun _ ↦ 0 from funext (μ.bogovskiiNearField_zero_left b)]
    exact contDiff_const
  let K : Set (E × ℝ) := tsupport a ×ˢ Icc (1 : ℝ) 2
  have hk : IsCompact K := hac.isCompact.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let ν : Measure K := (μ.prod volume).comap (Subtype.val : K → E × ℝ)
  have heq : μ.bogovskiiNearField a b = fun x ↦
      ∫ q : K, (a q.val.1 * q.val.2 ^ (finrank ℝ E - 1)) •
        (b (q.val.1 + q.val.2 • (x - q.val.1)) • (x - q.val.1)) ∂ν := funext fun x ↦ by
    rw [bogovskiiNearField_def, ← setIntegral_prod_eq_integral_prod_restrict measurableSet_Icc
        (fun y s _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport (f := a) hy]),
      ← integral_subtype_comap (μ := μ.prod volume) hk.measurableSet]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    simp only [smul_smul]
    congr 1
    ring
  rw [heq]
  have hg : Integrable (fun q : K ↦ a q.val.1 * q.val.2 ^ (finrank ℝ E - 1)) ν :=
    (Continuous.mul (ha.comp (continuous_fst.comp continuous_subtypeVal))
      ((continuous_snd.comp continuous_subtypeVal).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : ContDiff ℝ n fun q : E × (E × ℝ) ↦
      b (q.2.1 + q.2.2 • (q.1 - q.2.1)) • (q.1 - q.2.1) := by
    fun_prop
  exact contDiffOn_univ.1 <| contDiffOn_integral_smul_of_contDiffOn (μ := ν) hg
    continuous_subtypeVal isOpen_univ hF.contDiffOn fun _ _ _ ↦ trivial

private theorem hasFDerivAt_nearField [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {a b : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (x : E) :
    HasFDerivAt (μ.bogovskiiNearField a b)
      (∫ p, segmentKernelDeriv a b x p ∂(μ.prod (volume.restrict (Icc (1 : ℝ) 2)))) x := by
  have hk : IsCompact (tsupport a ×ˢ Icc (1 : ℝ) 2) := hac.isCompact.prod isCompact_Icc
  have hF₃ : ContinuousOn
      (fun q : E × (E × ℝ) ↦ fderiv ℝ (fun y ↦ segmentKernel a b y q.2) q.1)
      (univ ×ˢ (tsupport a ×ˢ Icc (1 : ℝ) 2)) := by
    have hcont : Continuous fun q : E × (E × ℝ) ↦ segmentKernelDeriv a b q.1 q.2 := by
      have := hb.continuous
      have := hb.continuous_fderiv one_ne_zero
      unfold segmentKernelDeriv
      fun_prop
    exact (hcont.congr fun q ↦
      (hasFDerivAt_segmentKernel a (hb.differentiable one_ne_zero)
        q.1 q.2).fderiv.symm).continuousOn
  have h := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space
    (μ := μ.prod volume) (F := segmentKernel a b) (x₀ := x) Filter.univ_mem hk
    hk.measure_ne_top Subset.rfl
    (continuous_uncurry_segmentKernel ha hb.continuous).continuousOn
    (fun p _ y _ ↦
      (hasFDerivAt_segmentKernel a (hb.differentiable one_ne_zero)
        y p).differentiableAt.differentiableWithinAt)
    hF₃
  simp only [(hasFDerivAt_segmentKernel a (hb.differentiable one_ne_zero) x _).fderiv] at h
  rw [setIntegral_prod_eq_integral_prod_restrict measurableSet_Icc fun y s _ hy ↦ by
    simp [segmentKernelDeriv, image_eq_zero_of_notMem_tsupport hy]] at h
  refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  exact (setIntegral_prod_eq_integral_prod_restrict measurableSet_Icc
    fun z s _ hz ↦ segmentKernel_eq_zero b y hz s).symm

/-- Differentiating `MeasureTheory.Measure.bogovskiiNearField` under the integral sign. Requires
only a measure finite on compact sets, a continuous compactly supported density `a`, and a `C¹`
weight `b`. -/
theorem hasFDerivAt_bogovskiiNearField (μ : Measure E) [BorelSpace E] [IsFiniteMeasureOnCompacts μ]
    {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (x : E) :
    HasFDerivAt (μ.bogovskiiNearField a b)
      (∫ p, (a p.1 * p.2 ^ (finrank ℝ E - 1)) •
        (b (p.1 + p.2 • (x - p.1)) • ContinuousLinearMap.id ℝ E +
          (p.2 • fderiv ℝ b (p.1 + p.2 • (x - p.1))).smulRight (x - p.1))
        ∂(μ.prod (volume.restrict (Icc (1 : ℝ) 2)))) x := by
  rcases hac.eq_zero_or_finiteDimensional ℝ ha with rfl | _
  · rw [show μ.bogovskiiNearField 0 b = fun _ ↦ 0 from funext (μ.bogovskiiNearField_zero_left b)]
    simpa using hasFDerivAt_const (0 : E) x
  simpa only [segmentKernelDeriv] using hasFDerivAt_nearField (μ := μ) ha hac hb x

/-! ### Reversing the segments

The substitution `p = y + s (x - y)`, `t = s / (s - 1)` exchanges the endpoints `y` and `p` of a
segment through `x`, and the ranges `2 < s` and `1 < t < 2`. -/

/-- Exchanging the endpoints of the segments through `x`, for a fixed ratio `s`. The map `N` is the
identity or the norm. -/
private theorem integral_smul_comp_segment [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [Nontrivial E] [NormedSpace ℝ F] (a b : E → ℝ) (x : E)
    {s : ℝ} (hs : 1 < s) (N : E → F) (hN : ∀ c : ℝ, 0 ≤ c → ∀ v, N (c • v) = c • N v) :
    ∫ y, (a y * b (y + s • (x - y)) * s ^ (finrank ℝ E - 1)) • N (x - y) ∂μ =
      ((s - 1) ^ 2)⁻¹ • ∫ p, (b p * a (p + (s / (s - 1)) • (x - p)) *
        (s / (s - 1)) ^ (finrank ℝ E - 1)) • N (p - x) ∂μ := by
  have hs' : 0 < s - 1 := sub_pos.2 hs
  have hd : finrank ℝ E - 1 + 1 = finrank ℝ E := Nat.sub_add_cancel finrank_pos
  have h := Measure.integral_comp_homothety μ (fun p ↦ (b p * a (p + (s / (s - 1)) • (x - p)) *
    (s / (s - 1)) ^ (finrank ℝ E - 1)) • N (p - x)) x (-(s - 1))
  have h₁ (y : E) : AffineMap.homothety x (-(s - 1)) y = y + s • (x - y) := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  have h₂ (y : E) : y + s • (x - y) - x = (s - 1) • (x - y) := by module
  have h₃ (y : E) : y + s • (x - y) + (s / (s - 1)) • (x - (y + s • (x - y))) = y := by
    have : x - (y + s • (x - y)) = -((s - 1) • (x - y)) := by module
    rw [this, smul_neg, smul_smul, div_mul_cancel₀ _ hs'.ne']
    module
  simp_rw [h₁, h₂, h₃, hN _ hs'.le] at h
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos hs', ← hd, pow_succ] at h
  simp only [Nat.add_sub_cancel] at h
  rw [show ((s - 1) ^ 2)⁻¹ = (s - 1) ^ (finrank ℝ E - 1) * (s - 1)⁻¹ *
      ((s - 1) ^ (finrank ℝ E - 1) * (s - 1))⁻¹ by field_simp, mul_smul, ← h, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_smul]
  congr 1
  rw [div_pow]
  field_simp

private theorem image_div_sub_one_Ioi_two :
    (fun s : ℝ ↦ s / (s - 1)) '' Ioi 2 = Ioo 1 2 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs : (2 : ℝ) < s := hs
    have : 0 < s - 1 := by linarith
    exact ⟨(one_lt_div this).2 (by linarith), (div_lt_iff₀ this).2 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have : 0 < t - 1 := by linarith
    refine ⟨t / (t - 1), (lt_div_iff₀ this).2 (by linarith), ?_⟩
    field_simp
    ring

private theorem injOn_div_sub_one : InjOn (fun s : ℝ ↦ s / (s - 1)) (Ioi 2) := by
  intro s hs t ht h
  have hs : (2 : ℝ) < s := hs
  have ht : (2 : ℝ) < t := ht
  have h1 : s - 1 ≠ 0 := by linarith
  have h2 : t - 1 ≠ 0 := by linarith
  simp only [div_eq_div_iff h1 h2] at h
  linarith

private theorem hasDerivWithinAt_div_sub_one {s : ℝ} (hs : s ∈ Ioi (2 : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ s / (s - 1)) (-((s - 1) ^ 2)⁻¹) (Ioi 2) s :=
  (hasDerivAt_div_sub_one (by linarith [mem_Ioi.1 hs])).hasDerivWithinAt

private theorem integrable_segmentKernel [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E] {a b : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (hb : Continuous b) (hbc : HasCompactSupport b) (x : E) :
    Integrable (segmentKernel a b x) (μ.prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hcont := continuous_segmentKernel ha hb x
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).2 ⟨.of_forall fun s ↦ ?_, ?_⟩
  · exact (hcont.comp (Continuous.prodMk_left s)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hac fun y hy ↦ segmentKernel_eq_zero b x hy s)
  rw [← Ioc_union_Ioi_eq_Ioi one_le_two, ← IntegrableOn, integrableOn_union]
  constructor
  · have h := (integrable_segmentKernel_near (μ := μ) ha hac hb x).norm.integral_prod_right
    exact IntegrableOn.mono_set (t := Icc 1 2) h Ioc_subset_Icc_self
  · have h : IntegrableOn (fun t ↦ ∫ p, ‖segmentKernel b a x (p, t)‖ ∂μ) (Ioo (1 : ℝ) 2) :=
      IntegrableOn.mono_set (t := Icc 1 2)
        (integrable_segmentKernel_near (μ := μ) hb hbc ha x).norm.integral_prod_right
        Ioo_subset_Icc_self
    rw [← image_div_sub_one_Ioi_two, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun s hs ↦ hasDerivWithinAt_div_sub_one hs) injOn_div_sub_one] at h
    refine h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs : (2 : ℝ) < s := hs
    have h1 : 0 < s - 1 := by linarith
    have key := integral_smul_comp_segment (μ := μ) (fun y ↦ |a y|) (fun y ↦ |b y|) x
      (by linarith : 1 < s) (fun v ↦ ‖v‖) fun c hc v ↦ by
        rw [norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
    simp only [segmentKernel, norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_pos h1, abs_of_pos (by linarith : 0 < s), abs_pow, abs_div, norm_sub_rev x,
      smul_eq_mul] at key ⊢
    exact key.symm

/-- Bogovskii's field is the antisymmetrization of its near field:
`B_w f = A_{f, w} - A_{w, f}`. -/
theorem bogovskiiField_eq_sub_bogovskiiNearField (μ : Measure E) [BorelSpace E] [μ.IsAddHaarMeasure]
    {w f : E → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : E) :
    TauCeti.bogovskiiField w f x μ = μ.bogovskiiNearField f w x - μ.bogovskiiNearField w f x := by
  rcases hfc.eq_zero_or_finiteDimensional ℝ hf with rfl | _
  · simp [TauCeti.bogovskiiField]
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  have hint := integrable_segmentKernel (μ := μ) hf hfc hw hwc x
  have hnear {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (hb : Continuous b) :
      μ.bogovskiiNearField a b x = ∫ s in Icc (1 : ℝ) 2, ∫ y, segmentKernel a b x (y, s) ∂μ :=
    integral_prod_symm _ (integrable_segmentKernel_near ha hac hb x)
  have h₁ : TauCeti.bogovskiiField w f x μ =
      ∫ s in Ioi (1 : ℝ), ∫ y, segmentKernel f w x (y, s) ∂μ := by
    rw [← integral_integral_swap (f := fun y s ↦ segmentKernel f w x (y, s)) hint]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [segmentKernel, integral_smul_const, mul_assoc, integral_const_mul]
  have hs := hint.integral_prod_right
  rw [h₁, ← Ioc_union_Ioi_eq_Ioi one_le_two, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (IntegrableOn.mono_set hs Ioc_subset_Ioi_self)
    (IntegrableOn.mono_set hs (Ioi_subset_Ioi one_le_two)), hnear hf hfc hw, hnear hw hwc hf,
    integral_Icc_eq_integral_Ioc, sub_eq_add_neg]
  congr 1
  rw [integral_Icc_eq_integral_Ioo, ← image_div_sub_one_Ioi_two,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ hasDerivWithinAt_div_sub_one hs) injOn_div_sub_one, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs : (2 : ℝ) < s := hs
  have key := integral_smul_comp_segment (μ := μ) f w x (by linarith : 1 < s) id
    fun c _ v ↦ rfl
  simp only [id] at key
  simp only [segmentKernel, key, abs_neg, abs_inv, abs_pow, sq_abs, ← smul_neg, ← integral_neg,
    neg_sub]

/-! ### Derivatives of the near field -/

omit [MeasurableSpace E] in
/-- The divergence in `x` of the integrand is the derivative in `s` of
`a(y) s ^ d b(y + s (x - y))`. -/
private theorem hasDerivAt_trace_segmentKernelDeriv [FiniteDimensional ℝ E] (a : E → ℝ)
    {b : E → ℝ} (hb : Differentiable ℝ b) (x y : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a y * (s ^ finrank ℝ E * b (y + s • (x - y))))
      (traceCLM ℝ E (segmentKernelDeriv a b x (y, s))) s := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) s := by
    simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
  refine (((hasDerivAt_pow (finrank ℝ E) s).fun_mul
    ((hb _).hasFDerivAt.comp_hasDerivAt s h₁)).const_mul (a y)).congr_deriv ?_
  have ht : LinearMap.trace ℝ E ((((s • fderiv ℝ b (y + s • (x - y))).smulRight (x - y) :
      E →L[ℝ] E)) : E →ₗ[ℝ] E) = s * fderiv ℝ b (y + s • (x - y)) (x - y) := by
    simp
  simp only [segmentKernelDeriv, map_smul, map_add, traceCLM_apply, ht, smul_eq_mul,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, Function.comp_apply]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (x - y) 0, finrank_zero_of_subsingleton]
  · obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
    simp only [hd, Nat.add_sub_cancel, pow_succ]
    ring

/-- The divergence of the near field `A_{a, b}`:
`div A_{a, b}(x) = 2 ^ d ∫ a(y) b(y + 2(x - y)) dμ(y) - (∫ a dμ) b(x)`. -/
theorem trace_fderiv_bogovskiiNearField (μ : Measure E) [BorelSpace E] [IsFiniteMeasureOnCompacts μ]
    {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (μ.bogovskiiNearField a b) x : E →ₗ[ℝ] E) =
      2 ^ finrank ℝ E * ∫ y, a y * b (y + (2 : ℝ) • (x - y)) ∂μ - (∫ y, a y ∂μ) * b x := by
  rcases hac.eq_zero_or_finiteDimensional ℝ ha with rfl | _
  · rw [show μ.bogovskiiNearField 0 b = 0 from funext (μ.bogovskiiNearField_zero_left b)]
    simp
  have hint := integrable_segmentKernelDeriv (μ := μ) ha hac hb x
  have hcb := hb.continuous
  have hi₁ : Integrable (fun y ↦ a y * b (y + (2 : ℝ) • (x - y))) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hac.mul_right
  have hi₂ : Integrable a μ := ha.integrable_of_hasCompactSupport hac
  rw [← traceCLM_apply, (hasFDerivAt_nearField (μ := μ) ha hac hb x).fderiv,
    ← (traceCLM ℝ E).integral_comp_comm hint,
    integral_prod _ ((traceCLM ℝ E).integrable_comp hint), ← integral_const_mul,
    ← integral_mul_const, ← integral_sub (hi₁.const_mul _) (hi₂.mul_const _)]
  refine integral_congr_ae ?_
  filter_upwards [((traceCLM ℝ E).integrable_comp hint).prod_right_ae] with y hy
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le one_le_two,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_trace_segmentKernelDeriv a (hb.differentiable one_ne_zero) x y s)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le one_le_two).2 hy)]
  simp only [one_pow, one_smul, add_sub_cancel, one_mul]
  ring

/-- The directional derivative of the near field:
`∂_v A_{a, b} = A_{∂_v a, b} + A_{a, ∂_v b}`. -/
theorem fderiv_bogovskiiNearField_apply (μ : Measure E) [BorelSpace E] [μ.IsAddHaarMeasure]
    {a b : E → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (hb : ContDiff ℝ 1 b)
    (x v : E) :
    fderiv ℝ (μ.bogovskiiNearField a b) x v =
      μ.bogovskiiNearField (fun y ↦ fderiv ℝ a y v) b x +
        μ.bogovskiiNearField a (fun y ↦ fderiv ℝ b y v) x := by
  rcases hac.eq_zero_or_finiteDimensional ℝ ha.continuous with rfl | _
  · rw [show μ.bogovskiiNearField 0 b = 0 from funext (μ.bogovskiiNearField_zero_left b)]
    simp [← Pi.zero_def]
  have hint := integrable_segmentKernelDeriv (μ := μ) ha.continuous hac hb x
  have hda : Continuous fun y ↦ fderiv ℝ a y v :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdb : Continuous fun y ↦ fderiv ℝ b y v :=
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ := integrable_segmentKernel_near (μ := μ) hda (hac.fderiv_apply (𝕜 := ℝ) v)
    hb.continuous x
  have h₂ := integrable_segmentKernel_near (μ := μ) ha.continuous hac hdb x
  have h₃ := hint.apply_continuousLinearMap v
  rw [(hasFDerivAt_nearField (μ := μ) ha.continuous hac hb x).fderiv,
    ContinuousLinearMap.integral_apply hint, bogovskiiNearField_def, bogovskiiNearField_def]
  unfold segmentKernel at h₁ h₂
  rw [← integral_add h₁ h₂, ← sub_eq_zero, ← integral_sub h₃ (h₁.fun_add h₂)]
  refine (integral_prod_symm _ (h₃.sub (h₁.add h₂))).trans ?_
  refine integral_eq_zero_of_ae (.of_forall fun s ↦ ?_)
  -- the integrand is minus the derivative along `v` of a compactly supported field in `y`
  let u : E → E := fun y ↦ (s ^ (finrank ℝ E - 1) * (a y * b (y + s • (x - y)))) • (x - y)
  have hu : ContDiff ℝ 1 u := by fun_prop
  have huc : HasCompactSupport u := (hac.mul_right.mul_left).smul_right
  have h := integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := μ) hu huc v
  rw [← neg_eq_zero, ← integral_neg] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) h
  have hy : HasFDerivAt (fun y ↦ x - y) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have hby := (hb.differentiable one_ne_zero (y + s • (x - y))).hasFDerivAt.comp y
    ((hasFDerivAt_id y).add (hy.const_smul s))
  have hud := (((ha.differentiable one_ne_zero y).hasFDerivAt.mul hby).const_mul
    (s ^ (finrank ℝ E - 1))).smul hy
  have hud' : fderiv ℝ u y = _ := hud.fderiv
  dsimp only [Pi.sub_apply]
  rw [show (fderiv ℝ u y) v = _ from congrArg (fun L ↦ L v) hud']
  simp only [segmentKernelDeriv, smul_add, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Pi.mul_apply,
    Function.comp_apply, Pi.add_apply, id_eq, Pi.smul_apply, smul_neg,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, neg_add_rev, _root_.neg_apply, neg_neg]
  module

/-- The derivative of Bogovskii's field is the difference of the derivatives of its two near-field
parts. -/
theorem hasFDerivAt_bogovskiiField (μ : Measure E) [BorelSpace E] [μ.IsAddHaarMeasure]
    {w f : E → ℝ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x : E) :
    HasFDerivAt (fun x ↦ TauCeti.bogovskiiField w f x μ)
      (fderiv ℝ (μ.bogovskiiNearField f w) x - fderiv ℝ (μ.bogovskiiNearField w f) x) x := by
  simp only [μ.bogovskiiField_eq_sub_bogovskiiNearField hw.continuous hwc hf.continuous hfc]
  have h₁ := (μ.hasFDerivAt_bogovskiiNearField hf.continuous hfc hw x).differentiableAt.hasFDerivAt
  have h₂ := (μ.hasFDerivAt_bogovskiiNearField hw.continuous hwc hf x).differentiableAt.hasFDerivAt
  exact h₁.fun_sub h₂

end Kernel

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Module Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-! ### Algebraic properties -/

section Algebra

variable (w f : E → ℝ) (x : E) (μ : Measure E)

/-- Bogovskii's field with zero weight vanishes. -/
@[simp]
theorem bogovskiiField_zero_left : bogovskiiField 0 f x μ = 0 := by
  simp [bogovskiiField]

/-- Bogovskii's field of the zero density vanishes. -/
@[simp]
theorem bogovskiiField_zero_right : bogovskiiField w 0 x μ = 0 := by
  simp [bogovskiiField]

/-- Bogovskii's field is homogeneous in the weight. -/
theorem bogovskiiField_smul_left (c : ℝ) :
    bogovskiiField (c • w) f x μ = c • bogovskiiField w f x μ := by
  simp only [bogovskiiField, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    ← integral_smul, smul_smul, mul_left_comm _ c]

/-- Bogovskii's field is homogeneous in the density. -/
theorem bogovskiiField_smul_right (c : ℝ) :
    bogovskiiField w (c • f) x μ = c • bogovskiiField w f x μ := by
  simp only [bogovskiiField, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_smul, smul_smul]

end Algebra

section Haar

variable [BorelSpace E] {w f : E → ℝ} (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Antisymmetry of Bogovskii's field**: exchanging the weight and the density changes the
sign. -/
theorem bogovskiiField_swap (hw : Continuous w) (hwc : HasCompactSupport w) (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : E) : bogovskiiField w f x μ = -bogovskiiField f w x μ := by
  rcases hfc.eq_zero_or_finiteDimensional ℝ hf with rfl | _
  · simp [TauCeti.bogovskiiField]
  rw [μ.bogovskiiField_eq_sub_bogovskiiNearField hw hwc hf hfc,
    μ.bogovskiiField_eq_sub_bogovskiiNearField hf hfc hw hwc, neg_sub]

/-- Bogovskii's field is additive in the density. -/
theorem bogovskiiField_add_right {f₁ f₂ : E → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hf₁ : Continuous f₁) (hfc₁ : HasCompactSupport f₁) (hf₂ : Continuous f₂)
    (hfc₂ : HasCompactSupport f₂) (x : E) :
    bogovskiiField w (f₁ + f₂) x μ = bogovskiiField w f₁ x μ + bogovskiiField w f₂ x μ := by
  rcases hwc.eq_zero_or_finiteDimensional ℝ hw with rfl | _
  · simp
  rw [μ.bogovskiiField_eq_sub_bogovskiiNearField hw hwc (hf₁.add hf₂) (hfc₁.add hfc₂),
    μ.bogovskiiField_eq_sub_bogovskiiNearField hw hwc hf₁ hfc₁,
    μ.bogovskiiField_eq_sub_bogovskiiNearField hw hwc hf₂ hfc₂,
    μ.bogovskiiNearField_add_left hf₁ hfc₁ hf₂ hfc₂ hw,
    μ.bogovskiiNearField_add_right hw hwc hf₁ hf₂]
  abel

/-- Bogovskii's field is additive in the weight. -/
theorem bogovskiiField_add_left {w₁ w₂ : E → ℝ} (hw₁ : Continuous w₁)
    (hwc₁ : HasCompactSupport w₁) (hw₂ : Continuous w₂) (hwc₂ : HasCompactSupport w₂)
    (hf : Continuous f) (hfc : HasCompactSupport f) (x : E) :
    bogovskiiField (w₁ + w₂) f x μ = bogovskiiField w₁ f x μ + bogovskiiField w₂ f x μ := by
  rw [bogovskiiField_swap μ (hw₁.add hw₂) (hwc₁.add hwc₂) hf hfc,
    bogovskiiField_add_right μ hf hfc hw₁ hwc₁ hw₂ hwc₂, neg_add,
    ← bogovskiiField_swap μ hw₁ hwc₁ hf hfc, ← bogovskiiField_swap μ hw₂ hwc₂ hf hfc]

/-! ### Regularity and derivatives -/

/-- Bogovskii's field of compactly supported `Cⁿ` functions is `Cⁿ`. -/
theorem contDiff_bogovskiiField {n : ℕ∞} (hw : ContDiff ℝ n w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ n f) (hfc : HasCompactSupport f) :
    ContDiff ℝ n fun x ↦ bogovskiiField w f x μ := by
  rcases hfc.eq_zero_or_finiteDimensional ℝ hf.continuous with rfl | _
  · simpa using contDiff_const
  simp only [μ.bogovskiiField_eq_sub_bogovskiiNearField hw.continuous hwc hf.continuous hfc]
  exact (μ.contDiff_bogovskiiNearField hf.continuous hfc hw).sub
    (μ.contDiff_bogovskiiNearField hw.continuous hwc hf)

/-- Bogovskii's field of compactly supported continuous functions is continuous. -/
theorem continuous_bogovskiiField (hw : Continuous w) (hwc : HasCompactSupport w)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous fun x ↦ bogovskiiField w f x μ :=
  (contDiff_bogovskiiField (n := 0) μ (contDiff_zero.2 hw) hwc (contDiff_zero.2 hf) hfc).continuous

/-- **Derivatives of Bogovskii's field**: `∂_v (B_w f) = B_w (∂_v f) + B_{∂_v w} f`. -/
theorem fderiv_bogovskiiField_apply (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x v : E) :
    fderiv ℝ (fun x ↦ bogovskiiField w f x μ) x v =
      bogovskiiField w (fun y ↦ fderiv ℝ f y v) x μ +
        bogovskiiField (fun y ↦ fderiv ℝ w y v) f x μ := by
  rcases hfc.eq_zero_or_finiteDimensional ℝ hf.continuous with rfl | _
  · simp [← Pi.zero_def]
  have hdf : Continuous fun y ↦ fderiv ℝ f y v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdw : Continuous fun y ↦ fderiv ℝ w y v :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [(μ.hasFDerivAt_bogovskiiField hw hwc hf hfc x).fderiv, sub_apply,
    μ.fderiv_bogovskiiNearField_apply hf hfc hw, μ.fderiv_bogovskiiNearField_apply hw hwc hf,
    μ.bogovskiiField_eq_sub_bogovskiiNearField hw.continuous hwc hdf (hfc.fderiv_apply (𝕜 := ℝ) v),
    μ.bogovskiiField_eq_sub_bogovskiiNearField hdw (hwc.fderiv_apply (𝕜 := ℝ) v) hf.continuous hfc]
  abel

/-- **Higher derivatives of Bogovskii's field**: the derivative of `B_w f` along a list `l` of
directions is the sum of `B_{∂^s w} (∂^t f)` over the pairs `(s, t)` of complementary sublists of
`l`. -/
theorem iteratedFDerivAlong_bogovskiiField {l : List E} (hw : ContDiff ℝ l.length w)
    (hwc : HasCompactSupport w) (hf : ContDiff ℝ l.length f) (hfc : HasCompactSupport f) (x : E) :
    iteratedFDerivAlong ℝ l (fun x ↦ bogovskiiField w f x μ) x =
      (l.sublists'.revzip.map fun p ↦
        bogovskiiField (iteratedFDerivAlong ℝ p.1 w) (iteratedFDerivAlong ℝ p.2 f) x μ).sum := by
  induction l generalizing x with
  | nil => simp [List.revzip]
  | cons v l ih =>
    have hreg {g : E → ℝ} (hg : ContDiff ℝ (v :: l).length g) {q : List E}
        (hq : q.length ≤ l.length) : ContDiff ℝ 1 (iteratedFDerivAlong ℝ q g) :=
      hg.iteratedFDerivAlong q <| by
        rw [List.length_cons, add_comm]
        exact_mod_cast Nat.succ_le_succ hq
    have hlen {p : List E × List E} (hp : p ∈ l.sublists'.revzip) :
        p.1.length ≤ l.length ∧ p.2.length ≤ l.length := by
      have h := (List.revzip_sublists' _ _ _ hp).length_eq
      rw [List.length_append] at h
      omega
    have hterm (p : List E × List E) (hp : p ∈ l.sublists'.revzip) :
        HasFDerivAt (fun y ↦ bogovskiiField (iteratedFDerivAlong ℝ p.1 w)
          (iteratedFDerivAlong ℝ p.2 f) y μ) _ x :=
      ((contDiff_bogovskiiField (n := 1) μ (hreg hw (hlen hp).1) (hwc.iteratedFDerivAlong ℝ _)
        (hreg hf (hlen hp).2) (hfc.iteratedFDerivAlong ℝ _)).differentiable
          one_ne_zero x).hasFDerivAt
    rw [iteratedFDerivAlong_cons_apply, funext (ih (hw.of_le (by simp)) (hf.of_le (by simp)))]
    conv_lhs => simp only [← Fin.sum_univ_fun_getElem]
    rw [fderiv_fun_sum fun k _ ↦ (hterm _ (List.getElem_mem k.isLt)).differentiableAt, sum_apply,
      Fin.sum_univ_fun_getElem l.sublists'.revzip fun p ↦ fderiv ℝ (fun y ↦ bogovskiiField
        (iteratedFDerivAlong ℝ p.1 w) (iteratedFDerivAlong ℝ p.2 f) y μ) x v,
      List.map_congr_left fun p hp ↦ fderiv_bogovskiiField_apply μ (hreg hw (hlen hp).1)
        (hwc.iteratedFDerivAlong ℝ _) (hreg hf (hlen hp).2) (hfc.iteratedFDerivAlong ℝ _) x v]
    simp only [List.sum_map_add, List.revzip_sublists'_cons, List.map_append, List.map_map,
      List.sum_append, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
      iteratedFDerivAlong_cons]

/-- **Higher derivatives of Bogovskii's field in a fixed direction** `v`:
`∂_v ^ n (B_w f) = ∑_{i + j = n} (n choose i) B_{∂_v ^ i w} (∂_v ^ j f)`. -/
theorem iteratedFDerivAlong_replicate_bogovskiiField {n : ℕ} (hw : ContDiff ℝ n w)
    (hwc : HasCompactSupport w) (hf : ContDiff ℝ n f) (hfc : HasCompactSupport f) (v x : E) :
    iteratedFDerivAlong ℝ (List.replicate n v) (fun x ↦ bogovskiiField w f x μ) x =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 •
        bogovskiiField (iteratedFDerivAlong ℝ (List.replicate ij.1 v) w)
          (iteratedFDerivAlong ℝ (List.replicate ij.2 v) f) x μ := by
  rw [iteratedFDerivAlong_bogovskiiField μ (by simpa using hw) hwc (by simpa using hf) hfc,
    List.sum_map_revzip_sublists'_replicate n v fun s t ↦
      bogovskiiField (iteratedFDerivAlong ℝ s w) (iteratedFDerivAlong ℝ t f) x μ]

/-! ### Divergence -/

/-- **The divergence of Bogovskii's field**: `div (B_w f) = (∫ w) f - (∫ f) w`. -/
theorem trace_fderiv_bogovskiiField (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun x ↦ bogovskiiField w f x μ) x : E →ₗ[ℝ] E) =
      (∫ y, w y ∂μ) * f x - (∫ y, f y ∂μ) * w x := by
  rcases hfc.eq_zero_or_finiteDimensional ℝ hf.continuous with rfl | _
  · simp
  -- the boundary terms at `s = 2` cancel under the reflection `y ↦ 2 x - y`
  have h : ∫ y, f y * w (y + (2 : ℝ) • (x - y)) ∂μ = ∫ y, w y * f (y + (2 : ℝ) • (x - y)) ∂μ := by
    rw [← integral_sub_left_eq_self _ μ ((2 : ℝ) • x)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h₁ : (2 : ℝ) • x - y + (2 : ℝ) • (x - ((2 : ℝ) • x - y)) = y := by module
    have h₂ : y + (2 : ℝ) • (x - y) = (2 : ℝ) • x - y := by module
    simp only [h₁, h₂, mul_comm]
  rw [← traceCLM_apply, (μ.hasFDerivAt_bogovskiiField hw hwc hf hfc x).fderiv,
    map_sub, traceCLM_apply, traceCLM_apply,
    μ.trace_fderiv_bogovskiiNearField hf.continuous hfc hw,
    μ.trace_fderiv_bogovskiiNearField hw.continuous hwc hf, h]
  ring

/-- **Bogovskii's formula**: if the weight has integral one and `f` has integral zero, then
`div (B_w f) = f`. -/
theorem trace_fderiv_bogovskiiField_eq (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hw1 : ∫ y, w y ∂μ = 1)
    (hf0 : ∫ y, f y ∂μ = 0) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun x ↦ bogovskiiField w f x μ) x : E →ₗ[ℝ] E) = f x := by
  rw [trace_fderiv_bogovskiiField μ hw hwc hf hfc, hw1, hf0, one_mul, zero_mul, sub_zero]

/-- **Bogovskii's formula in coordinates**: on `EuclideanSpace ℝ ι`, if the weight has integral one
and `f` has integral zero, then the partial derivatives `∂_i (B_w f)_i` add up to `f`. -/
theorem sum_fderiv_bogovskiiField_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w f : EuclideanSpace ℝ ι → ℝ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hw1 : ∫ y, w y = 1) (hf0 : ∫ y, f y = 0)
    (x : EuclideanSpace ℝ ι) :
    ∑ i, fderiv ℝ (fun z ↦ (bogovskiiField w f z) i) x (EuclideanSpace.single i 1) = f x := by
  have hd := ((volume : Measure (EuclideanSpace ℝ ι)).hasFDerivAt_bogovskiiField
    hw hwc hf hfc x).differentiableAt
  rw [← trace_fderiv_eq_sum_fderiv_apply_single hd,
    trace_fderiv_bogovskiiField_eq volume hw hwc hf hfc hw1 hf0 x]

end Haar

/-! ### The real line -/

/-- On the real line, Bogovskii's field is
`B_w f (x) = (∫ w) ∫_{y ≤ x} f(y) dy - (∫ f) ∫_{y ≤ x} w(y) dy`; in particular it is the primitive
`∫_{y ≤ x} f(y) dy` if `∫ w = 1` and `∫ f = 0`. -/
theorem bogovskiiField_real {w f : ℝ → ℝ} (hw : Integrable w) (hf : Integrable f) (x : ℝ) :
    bogovskiiField w f x =
      (∫ y, w y) * (∫ y in Iic x, f y) - (∫ y, f y) * ∫ y in Iic x, w y := by
  have key : ∀ᵐ y : ℝ, (f y * ∫ s in Ioi (1 : ℝ), w (y + s • (x - y)) * s ^ (finrank ℝ ℝ - 1)) •
      (x - y) = (∫ y, w y) * (Iic x).indicator f y - f y * ∫ y in Iic x, w y := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
    simp only [finrank_self, Nat.sub_self, pow_zero, mul_one, smul_eq_mul]
    rcases lt_or_gt_of_ne (show y ≠ x from hy) with hyx | hyx
    · have h := integral_comp_add_mul_left_Ioi' w 1 y (sub_pos.2 hyx)
      have h' (s : ℝ) : y + (x - y) * s = y + s * (x - y) := by ring
      simp only [h', one_mul, add_sub_cancel, smul_eq_mul] at h
      have hsplit := intervalIntegral.integral_Iic_add_Ioi hw.integrableOn hw.integrableOn (b := x)
      rw [indicator_of_mem (mem_Iic.2 hyx.le)]
      linear_combination f y * h + f y * hsplit
    · have h := integral_comp_add_mul_left_Ioi' (fun t ↦ w (-t)) 1 (-y) (sub_pos.2 hyx)
      have h' (s : ℝ) : -(-y + (y - x) * s) = y + s * (x - y) := by ring
      have h'' : -y + (y - x) * 1 = -x := by ring
      rw [h'', integral_comp_neg_Ioi, neg_neg] at h
      simp only [h', smul_eq_mul] at h
      rw [indicator_of_notMem (notMem_Iic.2 hyx)]
      linear_combination -f y * h
  rw [bogovskiiField_def, integral_congr_ae key, integral_sub
    ((hf.indicator measurableSet_Iic).const_mul _) (hf.mul_const _), integral_const_mul,
    integral_mul_const, integral_indicator measurableSet_Iic]

end TauCeti
