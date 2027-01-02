/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DeGrootInfo.Fun
public import TauCeti.InformationTheory.DivFunction.OfReal

/-!
# The divergence functions of the statistical information

For two finite measures of the same mass, the statistical information of DeGroot for a prior with
weights `β` and `γ` is their `f`-divergence for the hockey-stick function
`TauCeti.deGrootInfoFun β γ`. This file defines the divergence function
`TauCeti.deGrootInfoDivFun β γ` obtained from it, and computes its values, its real function and its
right derivative.

## Main definitions

* `TauCeti.deGrootInfoDivFun β γ`: the divergence function of the hockey-stick function.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne:
file `Statlib/Divergence/StatInfo/StatInfoDivFun.lean` by Rémy Degenne and Lorenzo Luccioli,
declarations `statInfoDivFun`, `statInfoDivFun_apply_of_ne_top`, `xmin_statInfoDivFun`,
`xmax_statInfoDivFun` and `realFun_statInfoDivFun_of_nonneg`, renamed with `deGrootInfo` in place of
`statInfo`.
That file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace TauCeti

variable {β γ : ℝ}

/-- The divergence function of the hockey-stick function `deGrootInfoFun β γ`. -/
noncomputable def deGrootInfoDivFun (β γ : ℝ) : DivFunction :=
  DivFunction.ofReal (deGrootInfoFun β γ)
    ((convexOn_deGrootInfoFun β γ).subset (subset_univ _) (convex_Ioi 0)) (deGrootInfoFun_one β γ)

/-- `deGrootInfoDivFun β γ` is the divergence function of `deGrootInfoFun β γ`. -/
theorem deGrootInfoDivFun_def (β γ : ℝ) :
    deGrootInfoDivFun β γ =
      DivFunction.ofReal (deGrootInfoFun β γ)
        ((convexOn_deGrootInfoFun β γ).subset (subset_univ _) (convex_Ioi 0))
        (deGrootInfoFun_one β γ) :=
  (rfl)

/-- At a finite point, `deGrootInfoDivFun β γ x` is `deGrootInfoFun β γ x`. -/
theorem deGrootInfoDivFun_apply {x : ℝ≥0∞} (hx : x ≠ ∞) :
    deGrootInfoDivFun β γ x = ENNReal.ofReal (deGrootInfoFun β γ x.toReal) := by
  rw [deGrootInfoDivFun_def, DivFunction.ofReal_apply_of_continuousWithinAt
    (continuous_deGrootInfoFun β γ).continuousWithinAt hx]

/-- The real function of `deGrootInfoDivFun β γ` is `deGrootInfoFun β γ` on `[0, ∞)`. -/
@[simp]
theorem realFun_deGrootInfoDivFun {x : ℝ} (hx : 0 ≤ x) :
    (deGrootInfoDivFun β γ).realFun x = deGrootInfoFun β γ x := by
  rw [deGrootInfoDivFun_def, DivFunction.realFun_ofReal_of_continuousWithinAt
    (continuous_deGrootInfoFun β γ).continuousWithinAt hx (deGrootInfoFun_nonneg β γ x)]

/-- With a zero first weight, the divergence function is `0`. -/
@[simp]
theorem deGrootInfoDivFun_zero_left (γ : ℝ) : deGrootInfoDivFun 0 γ = 0 :=
  DivFunction.eq_of_forall_ne_zero_ne_top fun x _ hx ↦ by
    simp [deGrootInfoDivFun_apply hx, deGrootInfoFun_zero_left]

/-- Multiplying both weights by `c` multiplies the divergence function by `c`. -/
theorem deGrootInfoDivFun_mul_mul (c : ℝ≥0) (β γ : ℝ) :
    deGrootInfoDivFun (c * β) (c * γ) = c • deGrootInfoDivFun β γ :=
  DivFunction.eq_of_forall_ne_zero_ne_top fun x _ hx ↦ by
    rw [smul_apply, deGrootInfoDivFun_apply hx, deGrootInfoDivFun_apply hx,
      deGrootInfoFun_mul_mul c.coe_nonneg, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.smul_def, smul_eq_mul]

/-- The value at `∞` is `0` if `γ ≤ β`, for `0 ≤ β`. -/
@[simp]
theorem deGrootInfoDivFun_apply_top_of_le (hβ : 0 ≤ β) (h : γ ≤ β) :
    deGrootInfoDivFun β γ ∞ = 0 := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simp
  have h0 : (fun x ↦ ENNReal.ofReal (deGrootInfoFun β γ x)) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop (γ / β)] with x hx
    rw [div_le_iff₀' hβ] at hx
    rw [deGrootInfoFun_of_le h, max_eq_left (sub_nonpos.2 hx), ENNReal.ofReal_zero]
  rw [deGrootInfoDivFun_def]
  exact tendsto_nhds_unique DivFunction.tendsto_ennrealOfReal_atTop
    (tendsto_const_nhds.congr' h0.symm)

/-- The value at `∞` is `∞` if `β < γ`, for `0 < β`. -/
@[simp]
theorem deGrootInfoDivFun_apply_top_of_lt (hβ : 0 < β) (h : β < γ) :
    deGrootInfoDivFun β γ ∞ = ∞ := by
  rw [deGrootInfoDivFun_def]
  refine DivFunction.ofReal_apply_top_of_tendsto_atTop (tendsto_atTop_mono (fun x ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-γ) (tendsto_id.const_mul_atTop hβ)))
  rw [deGrootInfoFun_of_lt h, ← sub_eq_add_neg]
  exact le_max_right _ _

/-- The right derivative of `deGrootInfoDivFun β γ` on `[0, ∞)`, for `0 ≤ β`: a constant plus a step
of height `β` at the point `γ / β`. -/
theorem rightDeriv_deGrootInfoDivFun (hβ : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) :
    (deGrootInfoDivFun β γ).rightDeriv x =
      (if γ ≤ β then -β else 0) + if γ / β ≤ x then β else 0 := by
  rw [deGrootInfoDivFun_def, DivFunction.rightDeriv_ofReal_of_continuousWithinAt
      (continuous_deGrootInfoFun β γ).continuousWithinAt hx
      (.of_forall (deGrootInfoFun_nonneg β γ)),
    (hasDerivWithinAt_deGrootInfoFun_Ioi hβ γ x).derivWithin (uniqueDiffWithinAt_Ioi x)]

@[simp]
theorem xmin_deGrootInfoDivFun (β γ : ℝ) : (deGrootInfoDivFun β γ).xmin = 0 := by
  rw [deGrootInfoDivFun_def, DivFunction.xmin_ofReal]

@[simp]
theorem xmax_deGrootInfoDivFun (β γ : ℝ) : (deGrootInfoDivFun β γ).xmax = ∞ := by
  rw [deGrootInfoDivFun_def, DivFunction.xmax_ofReal]

end TauCeti
