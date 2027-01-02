/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.OfReal
public import TauCeti.InformationTheory.JensenShannon.Fun

/-!
# The divergence functions of the Jensen–Shannon divergences

The Jensen–Shannon divergence of weight `a ∈ [0, 1]` of two finite measures is their
`f`-divergence for the function `TauCeti.jensenShannonFun a`. This file defines the divergence
function `TauCeti.jensenShannonDivFun a` obtained from it, computes its values, its real function
and its right derivative, and records that its real function is strictly convex on `[0, ∞)` for
`a ∈ (0, 1)`. Outside `[0, 1]` the function `jensenShannonFun a` is not used, and the divergence
function is `0`.

## Main definitions

* `TauCeti.jensenShannonDivFun a`: the divergence function of weight `a`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/JensenShannon/Basic.lean` by Rémy Degenne, declarations
`jensenShannonDivFun`, `jensenShannonDivFun_of_le_one` and `jensenShannonDivFun_apply`.
-/

public section

open Real Set
open scoped ENNReal

namespace TauCeti

variable {a : ℝ}

/-- The divergence function of the Jensen–Shannon divergence of weight `a`: the one of
`jensenShannonFun a` for `a ∈ [0, 1]`, and `0` otherwise. -/
noncomputable def jensenShannonDivFun (a : ℝ) : DivFunction :=
  if ha : a ∈ Icc (0 : ℝ) 1 then
    DivFunction.ofReal (jensenShannonFun a)
      ((convexOn_jensenShannonFun ha.1 ha.2).subset Ioi_subset_Ici_self (convex_Ioi 0))
      (jensenShannonFun_one a)
  else 0

/-- `jensenShannonDivFun a` is the divergence function of `jensenShannonFun a` if `a ∈ [0, 1]`,
and `0` otherwise. -/
theorem jensenShannonDivFun_def (a : ℝ) :
    jensenShannonDivFun a =
      if ha : a ∈ Icc (0 : ℝ) 1 then
        DivFunction.ofReal (jensenShannonFun a)
          ((convexOn_jensenShannonFun ha.1 ha.2).subset Ioi_subset_Ici_self (convex_Ioi 0))
          (jensenShannonFun_one a)
      else 0 :=
  (rfl)

/-- For `a ∈ [0, 1]`, `jensenShannonDivFun a` is the divergence function of
`jensenShannonFun a`. -/
theorem jensenShannonDivFun_of_mem_Icc (ha : a ∈ Icc (0 : ℝ) 1) :
    jensenShannonDivFun a =
      DivFunction.ofReal (jensenShannonFun a)
        ((convexOn_jensenShannonFun ha.1 ha.2).subset Ioi_subset_Ici_self (convex_Ioi 0))
        (jensenShannonFun_one a) := by
  rw [jensenShannonDivFun, dite_eq_left ha]

@[simp]
theorem jensenShannonDivFun_of_notMem_Icc (ha : a ∉ Icc (0 : ℝ) 1) : jensenShannonDivFun a = 0 := by
  rw [jensenShannonDivFun, dite_eq_right ha]

/-- At a finite point, `jensenShannonDivFun a x` is `jensenShannonFun a x`, for `a ∈ [0, 1]`. -/
theorem jensenShannonDivFun_apply (ha : a ∈ Icc (0 : ℝ) 1) {x : ℝ≥0∞} (hx : x ≠ ∞) :
    jensenShannonDivFun a x = ENNReal.ofReal (jensenShannonFun a x.toReal) := by
  rw [jensenShannonDivFun_of_mem_Icc ha, DivFunction.ofReal_apply_of_continuousWithinAt
    (continuous_jensenShannonFun a).continuousWithinAt hx]

@[simp]
theorem jensenShannonDivFun_zero : jensenShannonDivFun 0 = 0 :=
  DivFunction.eq_of_forall_ne_zero_ne_top fun x _ hx ↦ by
    simp [jensenShannonDivFun_apply (left_mem_Icc.2 zero_le_one) hx, jensenShannonFun_def]

@[simp]
theorem jensenShannonDivFun_one : jensenShannonDivFun 1 = 0 :=
  DivFunction.eq_of_forall_ne_zero_ne_top fun x _ hx ↦ by
    simp [jensenShannonDivFun_apply (right_mem_Icc.2 zero_le_one) hx, jensenShannonFun_def]

/-- The real function of `jensenShannonDivFun a` is `jensenShannonFun a` on `[0, ∞)`, for
`a ∈ [0, 1]`. -/
@[simp]
theorem realFun_jensenShannonDivFun (ha : a ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    (jensenShannonDivFun a).realFun x = jensenShannonFun a x := by
  rw [jensenShannonDivFun_of_mem_Icc ha, DivFunction.realFun_ofReal_of_continuousWithinAt
    (continuous_jensenShannonFun a).continuousWithinAt hx (jensenShannonFun_nonneg ha.1 ha.2 hx)]

/-- The real function of `jensenShannonDivFun a` is strictly convex on `[0, ∞)`, for
`a ∈ (0, 1)`. -/
theorem strictConvexOn_realFun_jensenShannonDivFun (ha : a ∈ Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ (Ici 0) (jensenShannonDivFun a).realFun :=
  (strictConvexOn_jensenShannonFun ha.1 ha.2).congr fun _ hx ↦
    (realFun_jensenShannonDivFun (Ioo_subset_Icc_self ha) hx).symm

/-- For `a ∈ (0, 1)`, the only zero of `jensenShannonDivFun a` is `1`. -/
@[simp]
theorem jensenShannonDivFun_eq_zero_iff (ha : a ∈ Ioo (0 : ℝ) 1) {x : ℝ≥0∞} :
    jensenShannonDivFun a x = 0 ↔ x = 1 :=
  DivFunction.apply_eq_zero_iff (Ici_mem_nhds one_pos)
    (strictConvexOn_realFun_jensenShannonDivFun ha)

@[simp]
theorem jensenShannonDivFun_apply_top (ha : a ∈ Ioo (0 : ℝ) 1) : jensenShannonDivFun a ∞ = ∞ :=
  (jensenShannonDivFun a).apply_top_eq_zero_or_eq_top.resolve_left
    (by simp [jensenShannonDivFun_eq_zero_iff ha])

@[simp]
theorem jensenShannonDivFun_apply_zero (ha : a ∈ Icc (0 : ℝ) 1) :
    jensenShannonDivFun a 0 = ENNReal.ofReal (-((1 - a) * log (1 - a))) := by
  simp [jensenShannonDivFun_apply ha, jensenShannonFun_def]

/-- The right derivative of `jensenShannonDivFun a` on `(0, ∞)`, for `a ∈ [0, 1]`. -/
theorem rightDeriv_jensenShannonDivFun (ha : a ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    (jensenShannonDivFun a).rightDeriv x = a * log x - a * log (a * x + (1 - a)) := by
  rw [jensenShannonDivFun_of_mem_Icc ha, DivFunction.rightDeriv_ofReal_of_continuousWithinAt
      (continuous_jensenShannonFun a).continuousWithinAt hx.le
      (eventually_mem_nhdsWithin.mono fun y hy ↦
        jensenShannonFun_nonneg ha.1 ha.2 (hx.le.trans hy)),
    (hasDerivAt_jensenShannonFun ha.1 ha.2 hx).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi x)]

@[simp]
theorem xmin_jensenShannonDivFun (a : ℝ) : (jensenShannonDivFun a).xmin = 0 := by
  by_cases ha : a ∈ Icc (0 : ℝ) 1
  · rw [jensenShannonDivFun_of_mem_Icc ha, DivFunction.xmin_ofReal]
  · rw [jensenShannonDivFun_of_notMem_Icc ha, DivFunction.xmin_zero]

@[simp]
theorem xmax_jensenShannonDivFun (a : ℝ) : (jensenShannonDivFun a).xmax = ∞ := by
  by_cases ha : a ∈ Icc (0 : ℝ) 1
  · rw [jensenShannonDivFun_of_mem_Icc ha, DivFunction.xmax_ofReal]
  · rw [jensenShannonDivFun_of_notMem_Icc ha, DivFunction.xmax_zero]

end TauCeti
