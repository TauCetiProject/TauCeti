/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial profiles that are functions of the logarithm of the radius

For a real `a` and a function `φ` on the line, `TauCeti.radialLogProfile a φ` is the function
`r ↦ r ^ (-a) φ(log r)` on `(0, ∞)`, extended by zero. In the variable `t = log r` the operator
`r d/dr` becomes `φ ↦ φ' - a φ`, and dilations of `r` become translations of `t`. When `φ` has
compact support, the profile is supported in a compact subset of `(0, ∞)` and is as smooth as
`φ`. With a critical exponent `a` and a slowly varying `φ`, these are the test functions showing
that the constants in Hardy's inequalities are best possible.

## Main definitions

* `TauCeti.radialLogProfile a φ`: the profile `r ↦ r ^ (-a) φ(log r)` for `r > 0`, zero for
  `r ≤ 0`.

## Main results

* `TauCeti.hasDerivAt_radialLogProfile`: at `r > 0`, if `φ` is differentiable at `log r`, its
  derivative is `r ^ (-a - 1) (φ' - a φ)(log r)`.
* `TauCeti.norm_fderiv_radialLogProfile_norm`: at `x ≠ 0` in a real inner product space, if `φ` is
  differentiable at `log ‖x‖`, the norm of the derivative of the radial function
  `x ↦ ‖x‖ ^ (-a) φ(log ‖x‖)` is `‖x‖ ^ (-a - 1) |φ' - a φ|(log ‖x‖)`.
* `HasCompactSupport.tsupport_radialLogProfile_subset`: its support is contained in the image
  under the exponential of the support of `φ`; hence `HasCompactSupport.radialLogProfile` and
  `HasCompactSupport.zero_notMem_tsupport_radialLogProfile`.
* `ContDiffAt.radialLogProfile`: at `r > 0` it is as smooth as `φ` is at `log r`.
* `ContDiff.radialLogProfile`: it is as smooth as `φ` when `φ` has compact support.
* `ContDiff.radialLogProfile_norm`: for `φ` of compact support, the radial function
  `x ↦ ‖x‖ ^ (-a) φ(log ‖x‖)` on a real inner product space is as smooth as `φ`; it vanishes near
  the origin by `HasCompactSupport.zero_notMem_tsupport_radialLogProfile_norm`.
-/

public section

noncomputable section

open Function Set
open scoped Topology

namespace TauCeti

/-- The function `r ↦ r ^ (-a) * φ (log r)` on `(0, ∞)`, extended by zero to `(-∞, 0]`. -/
def radialLogProfile (a : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then r ^ (-a) * φ (Real.log r) else 0

theorem radialLogProfile_of_pos (a : ℝ) (φ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialLogProfile a φ r = r ^ (-a) * φ (Real.log r) :=
  ite_eq_left hr

@[simp]
theorem radialLogProfile_of_nonpos (a : ℝ) (φ : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) :
    radialLogProfile a φ r = 0 :=
  ite_eq_right hr.not_gt

@[simp]
theorem radialLogProfile_exp (a : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    radialLogProfile a φ (Real.exp t) = Real.exp (-(a * t)) * φ t := by
  rw [radialLogProfile_of_pos a φ (Real.exp_pos t), Real.log_exp, ← Real.exp_mul]
  ring_nf

theorem radialLogProfile_eventuallyEq (a : ℝ) (φ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialLogProfile a φ =ᶠ[𝓝 r] fun x ↦ x ^ (-a) * φ (Real.log x) := by
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact radialLogProfile_of_pos a φ hx

/-- The derivative of the profile `r ↦ r ^ (-a) φ(log r)` at `r > 0` is
`r ^ (-a - 1) (φ' - a φ)(log r)`. -/
theorem hasDerivAt_radialLogProfile {a : ℝ} {φ : ℝ → ℝ} {φ' r : ℝ} (hr : 0 < r)
    (hφ : HasDerivAt φ φ' (Real.log r)) :
    HasDerivAt (radialLogProfile a φ) (r ^ (-a - 1) * (φ' - a * φ (Real.log r))) r := by
  refine (((Real.hasDerivAt_rpow_const (p := -a) (.inl hr.ne')).mul
    (hφ.comp r (Real.hasDerivAt_log hr.ne'))).congr_of_eventuallyEq
      (radialLogProfile_eventuallyEq a φ hr)).congr_deriv ?_
  rw [Function.comp_apply, Real.rpow_sub_one hr.ne']
  ring

/-- At a point `x ≠ 0` of a real inner product space, if `φ` is differentiable at `log ‖x‖`, the
norm of the derivative of the radial function `‖x‖ ^ (-a) φ(log ‖x‖)` is
`‖x‖ ^ (-a - 1) |φ' - a φ|(log ‖x‖)`. -/
theorem norm_fderiv_radialLogProfile_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℝ) {φ : ℝ → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ (Real.log ‖x‖)) (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E ↦ radialLogProfile a φ ‖y‖) x‖ =
      ‖x‖ ^ (-a - 1) * |deriv φ (Real.log ‖x‖) - a * φ (Real.log ‖x‖)| := by
  have := nontrivial_of_ne x 0 hx
  have hn : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x := differentiableAt_id.norm ℝ hx
  have h : HasFDerivAt (fun y : E ↦ radialLogProfile a φ ‖y‖) _ x :=
    (hasDerivAt_radialLogProfile (norm_pos_iff.2 hx) hφ.hasDerivAt).comp_hasFDerivAt x
      hn.hasFDerivAt
  simp [h.fderiv, norm_smul, norm_fderiv_norm hn, Real.abs_rpow_of_nonneg]

end TauCeti

/-- The topological support of `TauCeti.radialLogProfile a φ`, for `φ` of compact support, is
contained in the image of that of `φ` under the exponential. -/
theorem HasCompactSupport.tsupport_radialLogProfile_subset {φ : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (a : ℝ) :
    tsupport (TauCeti.radialLogProfile a φ) ⊆ Real.exp '' tsupport φ := by
  refine closure_minimal (fun r hr ↦ ?_) (hφ.isCompact.image Real.continuous_exp).isClosed
  have hr0 : 0 < r := not_le.1 fun h ↦ hr (TauCeti.radialLogProfile_of_nonpos a φ h)
  refine ⟨Real.log r, subset_tsupport φ fun h ↦ hr ?_, Real.exp_log hr0⟩
  rw [TauCeti.radialLogProfile_of_pos a φ hr0, h, mul_zero]

/-- The profile `TauCeti.radialLogProfile a φ` has compact support when `φ` does. -/
theorem HasCompactSupport.radialLogProfile {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (a : ℝ) :
    HasCompactSupport (TauCeti.radialLogProfile a φ) :=
  (hφ.isCompact.image Real.continuous_exp).of_isClosed_subset (isClosed_tsupport _)
    (hφ.tsupport_radialLogProfile_subset a)

/-- The profile `TauCeti.radialLogProfile a φ` vanishes near `0` when `φ` has compact support. -/
theorem HasCompactSupport.zero_notMem_tsupport_radialLogProfile {φ : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (a : ℝ) : 0 ∉ tsupport (TauCeti.radialLogProfile a φ) := by
  intro h
  obtain ⟨t, -, ht⟩ := hφ.tsupport_radialLogProfile_subset a h
  exact Real.exp_ne_zero t ht

/-- The radial function `x ↦ TauCeti.radialLogProfile a φ ‖x‖` vanishes near the origin when `φ`
has compact support. -/
theorem HasCompactSupport.zero_notMem_tsupport_radialLogProfile_norm {E : Type*}
    [SeminormedAddGroup E] {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (a : ℝ) :
    (0 : E) ∉ tsupport fun x : E ↦ TauCeti.radialLogProfile a φ ‖x‖ := fun h ↦
  hφ.zero_notMem_tsupport_radialLogProfile a <| by
    simpa using tsupport_comp_subset_preimage (TauCeti.radialLogProfile a φ) continuous_norm h

/-- At `r > 0` the profile `TauCeti.radialLogProfile a φ` is as smooth as `φ` is at `log r`. -/
theorem ContDiffAt.radialLogProfile {k : WithTop ℕ∞} {φ : ℝ → ℝ} {r : ℝ}
    (hφ : ContDiffAt ℝ k φ (Real.log r)) (a : ℝ) (hr : 0 < r) :
    ContDiffAt ℝ k (TauCeti.radialLogProfile a φ) r :=
  ((Real.contDiffAt_rpow_const_of_ne hr.ne').mul
    (hφ.comp r (Real.contDiffAt_log.2 hr.ne'))).congr_of_eventuallyEq
      (TauCeti.radialLogProfile_eventuallyEq a φ hr)

/-- The profile `TauCeti.radialLogProfile a φ` is as smooth as `φ` when `φ` has compact
support. -/
theorem ContDiff.radialLogProfile {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ)
    (hφc : HasCompactSupport φ) (a : ℝ) : ContDiff ℝ k (TauCeti.radialLogProfile a φ) :=
  ContDiffOn.contDiff_of_tsupport_subset (U := Ioi 0)
    (fun _ hr ↦ (hφ.contDiffAt.radialLogProfile a hr).contDiffWithinAt) isOpen_Ioi
    ((hφc.tsupport_radialLogProfile_subset a).trans (image_subset_iff.2 fun t _ ↦ Real.exp_pos t))

/-- The radial function `x ↦ TauCeti.radialLogProfile a φ ‖x‖` on a real inner product space is as
smooth as `φ`, including at the origin, when `φ` has compact support. -/
theorem ContDiff.radialLogProfile_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) (hφc : HasCompactSupport φ) (a : ℝ) :
    ContDiff ℝ k fun x : E ↦ TauCeti.radialLogProfile a φ ‖x‖ :=
  (hφ.radialLogProfile hφc a).comp_norm (hφc.zero_notMem_tsupport_radialLogProfile a)

end
