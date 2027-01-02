/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.KullbackLeibler
public import TauCeti.InformationTheory.Hellinger.Fun.Basic

/-!
# The divergence functions of the Hellinger divergences

The Hellinger divergence of order `a > 0` of two finite measures is their `f`-divergence for the
function `TauCeti.hellingerFun a`. This file defines the divergence function
`TauCeti.hellingerDivFun a` obtained from it. At order `1` it is `TauCeti.klDivFun`. At the orders
`a ≤ 0` it is the zero function: `hellingerFun 0` vanishes, and for `a < 0` the function
`hellingerFun a` is concave on `(0, ∞)`, so it is not used.

## Main definitions

* `TauCeti.hellingerDivFun a`: the divergence function of order `a`.

## Main statements

* `TauCeti.hellingerDivFun_apply`: at a finite point it is `hellingerFun a`, for `0 ≤ a`.
* `TauCeti.hellingerDivFun_eq_zero_iff`, `TauCeti.strictConvexOn_realFun_hellingerDivFun`: for
  `0 < a` its real function is strictly convex on `[0, ∞)`, and `1` is its only zero.
* `TauCeti.hellingerDivFun_one`: at order `1` it is `klDivFun`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne:
file `Statlib/Divergence/Hellinger/HellingerDivFun.lean` by Rémy Degenne and Lorenzo Luccioli,
declarations `hellingerDivFun`, `hellingerDivFun_of_nonpos`, `hellingerDivFun_of_pos`,
`hellingerDivFun_one`, `hellingerDivFun_apply_zero_of_pos` and
`hellingerDivFun_apply_of_pos_of_ne_one`.
That file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Real Set
open scoped ENNReal

namespace TauCeti

variable {a : ℝ}

/-- The divergence function of the Hellinger divergence of order `a`: the one of `hellingerFun a`
for `0 ≤ a`, and `0` for `a < 0`. -/
noncomputable def hellingerDivFun (a : ℝ) : DivFunction :=
  if ha : 0 ≤ a then
    DivFunction.ofReal (hellingerFun a)
      ((convexOn_hellingerFun ha).subset Ioi_subset_Ici_self (convex_Ioi 0))
      (hellingerFun_one_right a)
  else 0

/-- `hellingerDivFun a` is the divergence function of `hellingerFun a` if `0 ≤ a`, and `0`
otherwise. -/
theorem hellingerDivFun_def (a : ℝ) :
    hellingerDivFun a =
      if ha : 0 ≤ a then
        DivFunction.ofReal (hellingerFun a)
          ((convexOn_hellingerFun ha).subset Ioi_subset_Ici_self (convex_Ioi 0))
          (hellingerFun_one_right a)
      else 0 :=
  (rfl)

/-- For `0 ≤ a`, `hellingerDivFun a` is the divergence function of `hellingerFun a`. -/
theorem hellingerDivFun_of_nonneg (ha : 0 ≤ a) :
    hellingerDivFun a =
      DivFunction.ofReal (hellingerFun a)
        ((convexOn_hellingerFun ha).subset Ioi_subset_Ici_self (convex_Ioi 0))
        (hellingerFun_one_right a) := by
  rw [hellingerDivFun, dite_eq_left ha]

/-- At a finite point, `hellingerDivFun a x` is `hellingerFun a x`, for `0 ≤ a`. -/
theorem hellingerDivFun_apply (ha : 0 ≤ a) {x : ℝ≥0∞} (hx : x ≠ ∞) :
    hellingerDivFun a x = ENNReal.ofReal (hellingerFun a x.toReal) := by
  rw [hellingerDivFun_of_nonneg ha, DivFunction.ofReal_apply_of_continuousWithinAt
    (continuous_hellingerFun ha).continuousWithinAt hx]

@[simp]
theorem hellingerDivFun_of_nonpos (ha : a ≤ 0) : hellingerDivFun a = 0 := by
  rcases ha.lt_or_eq with ha | rfl
  · rw [hellingerDivFun, dite_eq_right ha.not_ge]
  refine DivFunction.eq_of_forall_ne_zero_ne_top fun x _ hx ↦ ?_
  simp [hellingerDivFun_apply le_rfl hx, hellingerFun_zero_left]

@[simp]
theorem hellingerDivFun_one : hellingerDivFun 1 = klDivFun :=
  DivFunction.eq_of_forall_ne_zero_ne_top fun x _ hx ↦ by
    rw [hellingerDivFun_apply zero_le_one hx, klDivFun_apply hx, hellingerFun_one_left]

@[simp]
theorem hellingerDivFun_apply_zero (ha : 0 < a) : hellingerDivFun a 0 = 1 := by
  simp [hellingerDivFun_apply ha.le, hellingerFun_zero_right ha.ne']

/-- The real function of `hellingerDivFun a` is `hellingerFun a` on `[0, ∞)`, for `0 ≤ a`. -/
@[simp]
theorem realFun_hellingerDivFun (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    (hellingerDivFun a).realFun x = hellingerFun a x := by
  rw [hellingerDivFun_of_nonneg ha, DivFunction.realFun_ofReal_of_continuousWithinAt
    (continuous_hellingerFun ha).continuousWithinAt hx (hellingerFun_nonneg ha hx)]

/-- The real function of `hellingerDivFun a` is strictly convex on `[0, ∞)`, for `0 < a`. -/
theorem strictConvexOn_realFun_hellingerDivFun (ha : 0 < a) :
    StrictConvexOn ℝ (Ici 0) (hellingerDivFun a).realFun :=
  (strictConvexOn_hellingerFun ha).congr fun _ hx ↦ (realFun_hellingerDivFun ha.le hx).symm

/-- For `0 < a`, the only zero of `hellingerDivFun a` is `1`. -/
@[simp]
theorem hellingerDivFun_eq_zero_iff (ha : 0 < a) {x : ℝ≥0∞} :
    hellingerDivFun a x = 0 ↔ x = 1 :=
  DivFunction.apply_eq_zero_iff (Ici_mem_nhds one_pos) (strictConvexOn_realFun_hellingerDivFun ha)

@[simp]
theorem hellingerDivFun_apply_top (ha : 0 < a) : hellingerDivFun a ∞ = ∞ :=
  (hellingerDivFun a).apply_top_eq_zero_or_eq_top.resolve_left
    (by simp [hellingerDivFun_eq_zero_iff ha])

/-- The right derivative of `hellingerDivFun a` at the points `x` of `[0, ∞)` with `x ≠ 0` or
`1 ≤ a`, for an order `0 ≤ a` with `a ≠ 1`. At order `1`, see `rightDeriv_klDivFun`. -/
theorem rightDeriv_hellingerDivFun (ha : 0 ≤ a) (ha1 : a ≠ 1) {x : ℝ} (hx : 0 ≤ x)
    (hxa : x ≠ 0 ∨ 1 ≤ a) :
    (hellingerDivFun a).rightDeriv x = a * (x ^ (a - 1) - 1) / (a - 1) := by
  rw [hellingerDivFun_of_nonneg ha, DivFunction.rightDeriv_ofReal_of_continuousWithinAt
      (continuous_hellingerFun ha).continuousWithinAt hx
      (eventually_mem_nhdsWithin.mono fun y hy ↦ hellingerFun_nonneg ha (hx.trans hy)),
    (hasDerivAt_hellingerFun ha1 hxa).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi x)]

@[simp]
theorem xmin_hellingerDivFun (a : ℝ) : (hellingerDivFun a).xmin = 0 := by
  rcases le_total 0 a with ha | ha
  · rw [hellingerDivFun_of_nonneg ha, DivFunction.xmin_ofReal]
  · rw [hellingerDivFun_of_nonpos ha, DivFunction.xmin_zero]

@[simp]
theorem xmax_hellingerDivFun (a : ℝ) : (hellingerDivFun a).xmax = ∞ := by
  rcases le_total 0 a with ha | ha
  · rw [hellingerDivFun_of_nonneg ha, DivFunction.xmax_ofReal]
  · rw [hellingerDivFun_of_nonpos ha, DivFunction.xmax_zero]

end TauCeti
