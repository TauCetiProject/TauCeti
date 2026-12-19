/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# The radial retraction of a continuous function

For a continuous function `f : C(K, E)` into a real seminormed space and a height `r ≥ 0`,
`ContinuousMap.radialRetraction r f` is the continuous function `x ↦ R_r (f x)` obtained by
applying the radial retraction `TauCeti.radialRetraction r` pointwise. It truncates the modulus of
`f` at `r` without changing its direction. On a compact space its supremum norm is at most `r`,
and the difference of the retractions at two heights `s ≤ r` is the layer of `f` between these
heights: it has norm at most `r - s` and vanishes where `‖f‖ ≤ s`. Cutting a function into such
layers is how estimates for operators on `C(K, E)` are compared with Lorentz-type estimates.

## Main declarations

* `ContinuousMap.radialRetraction`: the pointwise radial retraction of a continuous function.
* `ContinuousMap.eNorm_radialRetraction_le`: its supremum norm is at most the height.
* `ContinuousMap.eNorm_radialRetraction_sub_radialRetraction_apply_le`: the layer bound.
-/

public section

open Set
open scoped ENNReal NNReal

namespace ContinuousMap

variable {K E : Type*} [TopologicalSpace K] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **radial retraction** of `f : C(K, E)` at height `r`: the continuous function
`x ↦ TauCeti.radialRetraction r (f x)`, which truncates the modulus of `f` at `r` and keeps its
direction. -/
noncomputable def radialRetraction (r : ℝ≥0) (f : C(K, E)) : C(K, E) :=
  ⟨fun x ↦ TauCeti.radialRetraction (r : ℝ) (f x),
    continuous_const.radialRetraction (fun _ ↦ .inr (NNReal.coe_nonneg r)) f.continuous⟩

@[simp]
theorem radialRetraction_apply (r : ℝ≥0) (f : C(K, E)) (x : K) :
    radialRetraction r f x = TauCeti.radialRetraction (r : ℝ) (f x) := (rfl)

/-- The layer of `f` between the heights `s ≤ r` has norm at most `r - s` at each point, and
vanishes where `‖f‖ ≤ s`. -/
theorem eNorm_radialRetraction_sub_radialRetraction_apply_le (f : C(K, E)) {s r : ℝ≥0}
    (hsr : s ≤ r) (x : K) :
    ‖(radialRetraction r f - radialRetraction s f) x‖ₑ ≤
      {x | (s : ℝ≥0∞) < ‖f x‖ₑ}.indicator (fun _ ↦ ((r - s : ℝ≥0) : ℝ≥0∞)) x := by
  have hsr' : (s : ℝ) ≤ r := NNReal.coe_le_coe.2 hsr
  have hnorm : ‖(radialRetraction r f - radialRetraction s f) x‖ = min ‖f x‖ r - min ‖f x‖ s := by
    rw [sub_apply, radialRetraction_apply, radialRetraction_apply,
      TauCeti.norm_radialRetraction_sub_radialRetraction (NNReal.coe_nonneg s) hsr']
  by_cases hx : (s : ℝ≥0∞) < ‖f x‖ₑ
  · rw [indicator_of_mem hx, ← ofReal_norm, hnorm, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_sub hsr]
    refine ENNReal.ofReal_le_ofReal ?_
    have := min_le_right ‖f x‖ r
    have := le_min (norm_nonneg (f x)) (NNReal.coe_nonneg s)
    rcases le_total ‖f x‖ s with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hsr')]
      linarith
    · rw [min_eq_right h]
      linarith
  · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, ← ofReal_norm, ENNReal.ofReal_eq_zero, hnorm]
    have h : ‖f x‖ ≤ s := by
      rw [← ofReal_norm, not_lt, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg s)] at hx
      exact hx
    rw [min_eq_left h, min_eq_left (h.trans hsr'), sub_self]

variable [CompactSpace K]

/-- The radial retraction of `f : C(K, E)` at height `r` has supremum norm at most `r`. -/
theorem eNorm_radialRetraction_le (r : ℝ≥0) (f : C(K, E)) : ‖radialRetraction r f‖ₑ ≤ r := by
  rw [eNorm_eq_iSup_eNorm]
  refine iSup_le fun x ↦ ?_
  rw [radialRetraction_apply, TauCeti.enorm_radialRetraction (NNReal.coe_nonneg r),
    ENNReal.ofReal_coe_nnreal]
  exact min_le_right _ _

end ContinuousMap
