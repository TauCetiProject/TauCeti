/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeSeparation.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Causal.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Length.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Minkowski

/-!
# The time separation in Minkowski space

In Minkowski space `ℝ × E`, time oriented by `∂_t`, the time separation of points `p` and `q` with
`p.1 ≤ q.1` is `τ(p, q) = √(w₁² - ‖w₂‖²)` for `w = q - p`, the Lorentzian length of the straight
segment from `p` to `q` when `q ∈ J⁺(p)`, and `0` when `q - p` is spacelike. The straight segment
attains the supremum, since no causal curve is longer
(`TauCeti.Manifold.lorentzianLength_le_of_isFutureCausalCurve_minkowskiTimeOrientation`). In
particular `τ(p, p) = 0`. The checks in `ℝ^{1+1}` at the end of the file compute `τ` from the origin
to a timelike, a null and a spacelike point.

## Main results

* `TauCeti.Manifold.timeSeparation_minkowskiTimeOrientation`: the time separation in Minkowski
  space.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}

/-- **The time separation in Minkowski space**: for `p.1 ≤ q.1`, the time separation of `p` and
`q` is `√(w₁² - ‖w₂‖²)` for `w = q - p`. It is the length of the straight segment from `p` to `q`
when `q ∈ J⁺(p)`, and `0` when `q - p` is spacelike. -/
theorem timeSeparation_minkowskiTimeOrientation {p q : ℝ × E} (hpq : p.1 ≤ q.1) :
    (minkowskiTimeOrientation E k).timeSeparation p q =
      ENNReal.ofReal √((q - p).1 ^ 2 - ‖(q - p).2‖ ^ 2) := by
  refine le_antisymm (timeSeparation_le_iff.2 fun γ a b ha hb h ↦ ?_) ?_
  · subst ha hb
    exact ENNReal.ofReal_le_ofReal
      (lorentzianLength_le_of_isFutureCausalCurve_minkowskiTimeOrientation h)
  rcases eq_or_ne q p with rfl | hqp
  · simp
  by_cases hcone : ‖(q - p).2‖ ≤ (q - p).1
  · -- The straight segment from `p` to `q` is a causal curve of the required length.
    have h := ((isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_add_smul_iff (k := k)
      zero_lt_one p (q - p)).2 ⟨hcone, sub_ne_zero.2 hqp⟩).isFutureCausalCurve
    simpa using h.ofReal_lorentzianLength_le_timeSeparation
  · -- A spacelike displacement: the radicand is negative.
    have h0 : 0 ≤ (q - p).1 := by simpa using hpq
    rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [not_le.1 hcone]), ENNReal.ofReal_zero]
    exact zero_le

/-- In Minkowski space the time separation of a point from itself vanishes. -/
@[simp]
theorem timeSeparation_minkowskiTimeOrientation_self (p : ℝ × E) :
    (minkowskiTimeOrientation E k).timeSeparation p p = 0 := by
  simp [timeSeparation_minkowskiTimeOrientation le_rfl]

/-! ### Checks in `ℝ^{1+1}` -/

/-- The time separation from the origin to the timelike point `(2, 0)` is `2`. -/
example : (minkowskiTimeOrientation ℝ k).timeSeparation 0 (2, 0) = 2 := by
  rw [timeSeparation_minkowskiTimeOrientation (by simp)]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- The time separation from the origin to the null point `(1, 1)` is `0`. -/
example : (minkowskiTimeOrientation ℝ k).timeSeparation 0 (1, 1) = 0 := by
  rw [timeSeparation_minkowskiTimeOrientation (by simp)]
  norm_num

/-- The time separation from the origin to the spacelike point `(0, 1)` is `0`. -/
example : (minkowskiTimeOrientation ℝ k).timeSeparation 0 (0, 1) = 0 := by
  rw [timeSeparation_minkowskiTimeOrientation (by simp)]
  norm_num [Real.sqrt_eq_zero_of_nonpos]

end TauCeti.Manifold
