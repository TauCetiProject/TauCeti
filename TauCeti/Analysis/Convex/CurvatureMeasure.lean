/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.IocMass
import TauCeti.Topology.Order.Interval.Interior

/-!
# Taylor's formula for convex functions

The second derivative of a real convex function `f` is a measure, its *curvature measure*: the mass
of `(x, y]` is the increment `f'(y) - f'(x)` of the right derivative of `f`. This file proves
Taylor's formula of order one with the remainder written as an integral against this measure. On
the right of the base point `a`,

`f b = f a + f'(a) (b - a) + ∫_{(a, b]} (b - x) γ(dx)`,

and on the left of the base point `b`,

`f a = f b + f'(b) (a - b) + ∫_{(a, b]} (x - a) γ(dx)`.

The intervals are half-open: as `f'` is the right derivative, an atom of `γ` at the base point
counts in the second formula and not in the first.

If `f` is convex only on a set `S`, its curvature measure need not be the measure of a function on
`ℝ` in Mathlib's `StieltjesFunction`: such a function is bounded on bounded intervals, while the
right derivative of `f` may be unbounded near a finite end point of `S`. The formulas are therefore
stated for every measure `γ` that gives the required mass to the intervals `(a, s]`, respectively
`(s, b]`. Two such measures are provided: the Stieltjes
measure of the right derivative if `f` is convex on `ℝ`, and `f''(x) dx` if `f` is twice
differentiable on the interior of `S`.

The other end point of the interval may lie on the boundary of `S`, if `f` is continuous there. The
remainder is then finite, although `γ` may have infinite mass near this point.

## Main definitions

* `ConvexOn.rightDerivStieltjes`: the right derivative of a function convex on `ℝ`, as a
  `StieltjesFunction`.

## Main results

* `ConvexOn.setLIntegral_Ioc_ofReal_const_sub`, `ConvexOn.setIntegral_Ioc_const_sub`: Taylor's
  formula on the right of the base point.
* `ConvexOn.setLIntegral_Ioc_ofReal_sub_const`, `ConvexOn.setIntegral_Ioc_sub_const`: Taylor's
  formula on the left of the base point.
* `ConvexOn.withDensity_Ioc_eq_ofReal_rightDeriv_sub`: for a twice differentiable convex function
  the curvature measure is `f''(x) dx`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Lorenzo Luccioli:
file `Statlib/Divergence/FDiv/DivFunction/CurvatureMeasure.lean` by Rémy Degenne and Lorenzo
Luccioli, declarations `setLIntegral_Ioc_sub_right_eq_ofReal`,
`setLIntegral_Ioc_sub_left_eq_ofReal`, `taylor_one_right_of_lt_xmax` and
`taylor_one_left_of_xmin_lt`; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds). There the function is a
divergence function and the base point is `1`.

The definition `ConvexOn.rightDerivStieltjes` is adapted from the file
`Statlib/Divergence/FDiv/DivFunction/RightDerivStieltjes.lean` of the same commit, Copyright (c)
2024 Rémy Degenne, by Rémy Degenne and Lorenzo Luccioli, declaration
`DivFunction.rightDerivStieltjes`, which is also adapted from testing-lower-bounds. There it is an
extended-real-valued Stieltjes function attached to a divergence function; here `f` is a real
function convex on `ℝ`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- If `M` is the difference `F - G ≥ 0` of two integrable functions on `(a, b)`, its lower integral
over `(a, b]` is the difference of their integrals. The point `b` is excluded from the hypotheses
because it is negligible. -/
private theorem setLIntegral_Ioc_eq_ofReal_integral_sub_integral {M : ℝ → ENNReal} {F G : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hF : IntervalIntegrable F volume a b)
    (hG : IntervalIntegrable G volume a b) (hGF : ∀ s ∈ Ioo a b, G s ≤ F s)
    (hM : ∀ s ∈ Ioo a b, M s = ENNReal.ofReal (F s - G s)) :
    ∫⁻ s in Ioc a b, M s = ENNReal.ofReal ((∫ s in a..b, F s) - ∫ s in a..b, G s) := by
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioo hM,
    setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral hab (hF.sub hG)
      fun s hs ↦ sub_nonneg.2 (hGF s hs),
    intervalIntegral.integral_sub hF hG]

end TauCeti

namespace ConvexOn

variable {S : Set ℝ} {f : ℝ → ℝ} {a b : ℝ} {γ : Measure ℝ}

/-! ### Taylor's formula -/

/-- **Taylor's formula for a convex function, on the right of the base point.** Let `f` be convex on
`S`, let `a` be an interior point of `S` and let `b ≥ a` be a point of `S` at which `f` is
continuous. If `γ (a, s]` is the increment of the right derivative of `f` between `a` and `s`, for
every `s ∈ (a, b)`, then the integral of `b - x` over `(a, b]` against `γ` is the difference between
`f b` and the value at `b` of the tangent line at `a`. -/
theorem setLIntegral_Ioc_ofReal_const_sub (hf : ConvexOn ℝ S f) (ha : a ∈ interior S) (hb : b ∈ S)
    (hab : a ≤ b) (hfb : ContinuousWithinAt f S b)
    (hγ : ∀ s ∈ Ioo a b,
      γ (Ioc a s) = ENNReal.ofReal (derivWithin f (Ioi s) s - derivWithin f (Ioi a) a)) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (b - x) ∂γ =
      ENNReal.ofReal (f b - (f a + derivWithin f (Ioi a) a * (b - a))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hint := hf.1.ordConnected.out (interior_subset ha) hb
  have hf' := hf.subset hint (convex_Icc a b)
  have hcont : ContinuousOn f (Icc a b) := hf'.continuousOn_Icc
    (hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds ha)).continuousWithinAt
    ((hfb.mono hint).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt))
  have hi := hf'.intervalIntegrable_rightDeriv hab hcont
  have hle (s : ℝ) (hs : s ∈ Ioo a b) :
      derivWithin f (Ioi a) a ≤ derivWithin f (Ioi s) s :=
    hf.monotoneOn_rightDeriv ha
      (hf.1.ordConnected.Ico_subset_interior ha hb (Ioo_subset_Ico_self hs)) hs.1.le
  rw [TauCeti.setLIntegral_Ioc_ofReal_const_sub,
    TauCeti.setLIntegral_Ioc_eq_ofReal_integral_sub_integral hab hi intervalIntegrable_const hle hγ,
    hf'.integral_rightDeriv hab hcont, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

/-- **Taylor's formula for a convex function, on the left of the base point.** Let `f` be convex on
`S`, let `b` be an interior point of `S` and let `a ≤ b` be a point of `S` at which `f` is
continuous. If `γ (s, b]` is the increment of the right derivative of `f` between `s` and `b`, for
every `s ∈ (a, b)`, then the integral of `x - a` over `(a, b]` against `γ` is the difference between
`f a` and the value at `a` of the tangent line at `b`. -/
theorem setLIntegral_Ioc_ofReal_sub_const (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ interior S)
    (hab : a ≤ b) (hfa : ContinuousWithinAt f S a)
    (hγ : ∀ s ∈ Ioo a b,
      γ (Ioc s b) = ENNReal.ofReal (derivWithin f (Ioi b) b - derivWithin f (Ioi s) s)) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (x - a) ∂γ =
      ENNReal.ofReal (f a - (f b + derivWithin f (Ioi b) b * (a - b))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hint := hf.1.ordConnected.out ha (interior_subset hb)
  have hf' := hf.subset hint (convex_Icc a b)
  have hcont : ContinuousOn f (Icc a b) := hf'.continuousOn_Icc
    ((hfa.mono hint).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt))
    (hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hb)).continuousWithinAt
  have hi := hf'.intervalIntegrable_rightDeriv hab hcont
  have hle (s : ℝ) (hs : s ∈ Ioo a b) :
      derivWithin f (Ioi s) s ≤ derivWithin f (Ioi b) b :=
    hf.monotoneOn_rightDeriv
      (hf.1.ordConnected.Ioc_subset_interior ha hb (Ioo_subset_Ioc_self hs)) hb hs.2.le
  rw [TauCeti.setLIntegral_Ioc_ofReal_sub_const,
    TauCeti.setLIntegral_Ioc_eq_ofReal_integral_sub_integral hab intervalIntegrable_const hi hle hγ,
    hf'.integral_rightDeriv hab hcont, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

/-- **Taylor's formula for a convex function, on the right of the base point**, for the Bochner
integral. The version for the lower integral is `ConvexOn.setLIntegral_Ioc_ofReal_const_sub`. -/
theorem setIntegral_Ioc_const_sub (hf : ConvexOn ℝ S f) (ha : a ∈ interior S) (hb : b ∈ S)
    (hab : a ≤ b) (hfb : ContinuousWithinAt f S b)
    (hγ : ∀ s ∈ Ioo a b,
      γ (Ioc a s) = ENNReal.ofReal (derivWithin f (Ioi s) s - derivWithin f (Ioi a) a)) :
    ∫ x in Ioc a b, (b - x) ∂γ = f b - (f a + derivWithin f (Ioi a) a * (b - a)) := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.2 hx.2)
      (by fun_prop), hf.setLIntegral_Ioc_ofReal_const_sub ha hb hab hfb hγ,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hf.add_rightDeriv_mul_sub_le ha hb))]

/-- **Taylor's formula for a convex function, on the left of the base point**, for the Bochner
integral. The version for the lower integral is `ConvexOn.setLIntegral_Ioc_ofReal_sub_const`. -/
theorem setIntegral_Ioc_sub_const (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ interior S)
    (hab : a ≤ b) (hfa : ContinuousWithinAt f S a)
    (hγ : ∀ s ∈ Ioo a b,
      γ (Ioc s b) = ENNReal.ofReal (derivWithin f (Ioi b) b - derivWithin f (Ioi s) s)) :
    ∫ x in Ioc a b, (x - a) ∂γ = f a - (f b + derivWithin f (Ioi b) b * (a - b)) := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.2 hx.1.le)
      (by fun_prop), hf.setLIntegral_Ioc_ofReal_sub_const ha hb hab hfa hγ,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hf.add_rightDeriv_mul_sub_le hb ha))]

/-! ### Two curvature measures -/

/-- The right derivative of a function convex on `ℝ`, as a Stieltjes function. Its measure is the
curvature measure of the function. -/
noncomputable def rightDerivStieltjes (hf : ConvexOn ℝ univ f) : StieltjesFunction ℝ where
  toFun x := derivWithin f (Ioi x) x
  mono' _ _ hxy := hf.monotoneOn_rightDeriv (by simp) (by simp) hxy
  right_continuous' _ := hf.continuousWithinAt_rightDeriv (by simp)

@[simp]
theorem rightDerivStieltjes_apply (hf : ConvexOn ℝ univ f) (x : ℝ) :
    hf.rightDerivStieltjes x = derivWithin f (Ioi x) x := (rfl)

/-- **The curvature measure of a twice differentiable convex function is `f''(x) dx`.** For `x` and
`y` in the interior of `S`, the measure with density `f''` gives to `(x, y]` the mass that the
curvature measure gives it; both are `0` if `y ≤ x`. No integrability of `f''` is assumed. -/
theorem withDensity_Ioc_eq_ofReal_rightDeriv_sub {f' f'' : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    (hf' : ∀ x ∈ interior S, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ interior S, HasDerivAt f' (f'' x) x) {x y : ℝ} (hx : x ∈ interior S)
    (hy : y ∈ interior S) :
    volume.withDensity (fun z ↦ ENNReal.ofReal (f'' z)) (Ioc x y) =
      ENNReal.ofReal (derivWithin f (Ioi y) y - derivWithin f (Ioi x) x) := by
  rcases le_or_gt x y with hxy | hyx
  swap
  · rw [Ioc_eq_empty hyx.not_gt, measure_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hf.monotoneOn_rightDeriv hy hx hyx.le))]
  have hright (z : ℝ) (hz : z ∈ interior S) : derivWithin f (Ioi z) z = f' z :=
    (hf' z hz).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi z)
  have hsub : Icc x y ⊆ interior S := hf.1.interior.ordConnected.out hx hy
  have hmono : MonotoneOn f' (Icc x y) := (hf.monotoneOn_rightDeriv.congr hright).mono hsub
  have hcont : ContinuousOn f' (Icc x y) := fun z hz ↦
    (hf'' z (hsub hz)).continuousAt.continuousWithinAt
  rw [withDensity_apply _ measurableSet_Ioc, setLIntegral_congr Ioc_ae_eq_Icc,
    lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Icc
      (fun z hz ↦ (hf'' z (hsub hz)).hasDerivWithinAt) hmono,
    hcont.image_Icc_of_monotoneOn hxy hmono, Real.volume_Icc, hright x hx, hright y hy]

end ConvexOn
