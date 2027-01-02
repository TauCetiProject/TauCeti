/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Change of centre in tail integrals of powers of the distance

Let `μ` be a measure on a proper metric space which is finite on compact sets. Whether the tail
integral `∫_{dist y a > r} dist y a ^ p dμ(y)` is finite depends neither on the centre `a` nor on
the radius `r > 0`, for any real exponent `p`: far from two points the distances to them are
comparable, and the remaining part of the domain is bounded and away from the pole. So an
integrability condition at infinity on `μ` can be stated about one centre and used about another.

## Main declarations

* `TauCeti.setLIntegral_edist_rpow_lt_top_iff`: finiteness of the tail integral about two centres
  and outside two radii is equivalent.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {p r s : ℝ}

/-- One direction of `TauCeti.setLIntegral_edist_rpow_lt_top_iff`. -/
private theorem setLIntegral_edist_rpow_lt_top_of_lt_top (a b : X) (hr : 0 < r) (hs : 0 < s)
    (h : ∫⁻ y in {y | r < dist y a}, edist y a ^ p ∂μ < ∞) :
    ∫⁻ y in {y | s < dist y b}, edist y b ^ p ∂μ < ∞ := by
  have hmeas (c : X) (t : ℝ) : MeasurableSet {y | t < dist y c} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hofReal {y c : X} (hy : 0 < dist y c) : edist y c ^ p = ENNReal.ofReal (dist y c ^ p) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_pos hy]
  have hab (y : X) : dist y b ≤ dist y a + dist a b := dist_triangle y a b
  have hba (y : X) : dist y a ≤ dist y b + dist a b := dist_triangle_right y a b
  rw [← lintegral_inter_add_sdiff _ _ (hmeas a r)]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · -- Outside both balls the two distances are comparable, hence so are their powers.
    set c₁ : ℝ := (1 + dist a b / s)⁻¹
    set c₂ : ℝ := 1 + dist a b / r
    have hle (y : X) (hy : y ∈ {y | s < dist y b} ∩ {y | r < dist y a}) :
        edist y b ^ p ≤ ENNReal.ofReal (max (c₁ ^ p) (c₂ ^ p)) * edist y a ^ p := by
      obtain ⟨hyb : s < dist y b, hya : r < dist y a⟩ := hy
      rw [hofReal (hs.trans hyb), hofReal (hr.trans hya), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal
        (Real.rpow_le_max_mul_rpow (by positivity) dist_nonneg ?_ ?_ p)
      · rw [inv_mul_le_iff₀ (by positivity), add_mul, one_mul]
        refine (hba y).trans (add_le_add_right ?_ _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hs]
        exact mul_le_mul_of_nonneg_left hyb.le dist_nonneg
      · rw [add_mul, one_mul]
        refine (hab y).trans (add_le_add_right ?_ _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left hya.le dist_nonneg
    refine (setLIntegral_mono' ((hmeas b s).inter (hmeas a r)) hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono_set inter_subset_right).trans_lt h)
  · -- The rest lies in a closed ball about `a`, and the distance to `b` is bounded there.
    have hball : {y | s < dist y b} \ {y | r < dist y a} ⊆ closedBall a r :=
      fun y hy ↦ mem_closedBall.2 (not_lt.1 hy.2)
    refine setLIntegral_lt_top_of_le_nnreal
      ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
      ⟨(max (s ^ p) ((r + dist a b) ^ p)).toNNReal, fun y hy ↦ ?_⟩
    have hyb : s < dist y b := hy.1
    rw [hofReal (hs.trans hyb), ENNReal.ofNNReal_toNNReal]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using Real.rpow_le_max_mul_rpow (x := dist y b) (y := 1) hs zero_le_one
      (by simpa using hyb.le)
      (by simpa using (hab y).trans (add_le_add_left (mem_closedBall.1 (hball hy)) _)) p

/-- **Change of centre in a tail integral.** For a measure finite on compact sets of a proper
metric space, and for any real exponent `p`, the integral of `dist y a ^ p` over `dist y a > r` is
finite if and only if the integral of `dist y b ^ p` over `dist y b > s` is, whatever the centres
`a`, `b` and the radii `r, s > 0`. -/
theorem setLIntegral_edist_rpow_lt_top_iff (a b : X) (hr : 0 < r) (hs : 0 < s) :
    ∫⁻ y in {y | r < dist y a}, edist y a ^ p ∂μ < ∞ ↔
      ∫⁻ y in {y | s < dist y b}, edist y b ^ p ∂μ < ∞ :=
  ⟨setLIntegral_edist_rpow_lt_top_of_lt_top a b hr hs,
    setLIntegral_edist_rpow_lt_top_of_lt_top b a hs hr⟩

end TauCeti
