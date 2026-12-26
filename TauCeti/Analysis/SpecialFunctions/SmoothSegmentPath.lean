/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Stage
import TauCeti.Algebra.Order.Floor.UniformMesh

/-!
# The smooth path along a segment

For points `x` and `y` of a real normed space, `TauCeti.smoothSegmentPath x y` is the path
`s ↦ x + ψ(s) (y - x)`, where `ψ` is `Real.smoothTransition`. It is smooth, stays on the segment
from `x` to `y`, equals `x` for `s ≤ 0` and equals `y` for `s ≥ 1`. So it connects two points by
a smooth path which is constant near both ends, as needed for paths parametrized by all of `ℝ`
with prescribed limits at `±∞`.

## Main declarations

* `TauCeti.smoothSegmentPath`: the path `s ↦ x + ψ(s) (y - x)`.
* `TauCeti.contDiff_smoothSegmentPath` and `TauCeti.continuous_smoothSegmentPath`: it is smooth,
  hence continuous.
* `TauCeti.smoothSegmentPath_mem_segment`: it stays on the segment from `x` to `y`.
* `TauCeti.smoothSegmentPath_of_nonpos` and `TauCeti.smoothSegmentPath_of_one_le`: it equals `x`
  for `s ≤ 0` and `y` for `s ≥ 1`.
* `TauCeti.smoothSegmentPath_self`: it is constant when `x = y`.
* `TauCeti.eventuallyEq_smoothSegmentPath_atBot` and
  `TauCeti.eventuallyEq_smoothSegmentPath_atTop`: it is eventually constant at `±∞`, so it tends
  to `x` at `-∞` and to `y` at `+∞` (`TauCeti.tendsto_smoothSegmentPath_atBot` and
  `TauCeti.tendsto_smoothSegmentPath_atTop`).
* `TauCeti.loopInterpolation x x'`: the cylinder `x(t) + ψ(s) (x'(t) - x(t))` from the loop `x` to
  the loop `x'`, which is `Cⁿ` when the loops are (`TauCeti.contDiff_loopInterpolation`), of the
  same period as the loops (`TauCeti.periodic_loopInterpolation`), equal to `x` for `s ≤ 0` and to
  `x'` for `s ≥ 1` (`TauCeti.loopInterpolation_of_nonpos` and
  `TauCeti.loopInterpolation_of_one_le`), hence near `s < 0` and near `s > 1`. Its loops converge
  to `x` as `s → -∞` and to `x'` as `s → +∞`, uniformly on every set of times
  (`TauCeti.tendstoUniformlyOn_loopInterpolation_atBot` and
  `TauCeti.tendstoUniformlyOn_loopInterpolation_atTop`).
* `HasDerivAt.loopInterpolation`: the derivative along a differentiable interpolation time.
* `TauCeti.add_sum_smoothTransition_smul_sub_of_mem_Icc`: for points `a 0, …, a (L + 1)` of a
  module over a real algebra `R`, the path `x ↦ a 0 + ∑_{i ≤ L} ψ(x - i) (a (i + 1) - a i)` is the
  combination `(1 - ψ(x - j)) a j + ψ(x - j) a (j + 1)` for `x ∈ [j, j + 1]`, so it runs along the
  smooth paths of the segments from `a j` to `a (j + 1)` one after the other. It equals `a 0` for
  `x ≤ 0` and `a (L + 1)` for `x ≥ L + 1` (`TauCeti.add_sum_smoothTransition_smul_sub_of_nonpos`
  and `TauCeti.add_sum_smoothTransition_smul_sub_of_le`). So every value of the path is a
  combination `(1 - τ) a j + τ a (j + 1)` with `τ ∈ [0, 1]`
  (`TauCeti.exists_add_sum_smoothTransition_smul_sub_eq`).
* `TauCeti.add_sum_stageTime_smul_sub_spec`: the same path run over `[0, 1]` with the stage times
  `TauCeti.stageTime`, `p ↦ a 0 + ∑_{i ≤ L} ψ((L + 1) p - i) (a (i + 1) - a i)`, equals `a 0` for
  `p ≤ 0` and `a (L + 1)` for `1 ≤ p`, and for `(L + 1) p ∈ [j, j + 1]` it lies on the segment
  from `a j` to `a (j + 1)`.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E)

/-- The smooth path `s ↦ x + ψ(s) (y - x)` from `x` to `y` along the segment, where `ψ` is
`Real.smoothTransition`. It equals `x` for `s ≤ 0` and `y` for `s ≥ 1`. -/
def smoothSegmentPath (s : ℝ) : E :=
  x + Real.smoothTransition s • (y - x)

/-- The defining formula of the smooth path along a segment. -/
theorem smoothSegmentPath_def (s : ℝ) :
    smoothSegmentPath x y s = x + Real.smoothTransition s • (y - x) :=
  (rfl)

/-- The smooth path along a degenerate segment is constant. -/
@[simp]
theorem smoothSegmentPath_self (s : ℝ) : smoothSegmentPath x x s = x := by
  simp [smoothSegmentPath_def]

/-- The smooth path along a segment is smooth. -/
theorem contDiff_smoothSegmentPath {n : ℕ∞} : ContDiff ℝ n (smoothSegmentPath x y) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The smooth path along a segment stays on the segment. -/
theorem smoothSegmentPath_mem_segment (s : ℝ) : smoothSegmentPath x y s ∈ segment ℝ x y := by
  rw [segment_eq_image']
  exact ⟨_, ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, rfl⟩

/-- The smooth path along a segment equals its starting point for `s ≤ 0`. -/
theorem smoothSegmentPath_of_nonpos {s : ℝ} (hs : s ≤ 0) : smoothSegmentPath x y s = x := by
  simp [smoothSegmentPath_def, Real.smoothTransition.zero_of_nonpos hs]

/-- The smooth path along a segment equals its end point for `s ≥ 1`. -/
theorem smoothSegmentPath_of_one_le {s : ℝ} (hs : 1 ≤ s) : smoothSegmentPath x y s = y := by
  simp [smoothSegmentPath_def, Real.smoothTransition.one_of_one_le hs]

/-- The smooth path along a segment is eventually its starting point at `-∞`. -/
theorem eventuallyEq_smoothSegmentPath_atBot : smoothSegmentPath x y =ᶠ[atBot] fun _ ↦ x :=
  eventually_le_atBot 0 |>.mono fun _ hs ↦ smoothSegmentPath_of_nonpos x y hs

/-- The smooth path along a segment is eventually its end point at `+∞`. -/
theorem eventuallyEq_smoothSegmentPath_atTop : smoothSegmentPath x y =ᶠ[atTop] fun _ ↦ y :=
  eventually_ge_atTop 1 |>.mono fun _ hs ↦ smoothSegmentPath_of_one_le x y hs

/-- The smooth path along a segment is continuous. -/
theorem continuous_smoothSegmentPath : Continuous (smoothSegmentPath x y) :=
  (contDiff_smoothSegmentPath (n := 0) x y).continuous

/-- The smooth path along a segment tends to its starting point at `-∞`. -/
theorem tendsto_smoothSegmentPath_atBot : Tendsto (smoothSegmentPath x y) atBot (𝓝 x) :=
  tendsto_const_nhds.congr' (eventuallyEq_smoothSegmentPath_atBot x y).symm

/-- The smooth path along a segment tends to its end point at `+∞`. -/
theorem tendsto_smoothSegmentPath_atTop : Tendsto (smoothSegmentPath x y) atTop (𝓝 y) :=
  tendsto_const_nhds.congr' (eventuallyEq_smoothSegmentPath_atTop x y).symm

/-- The cylinder `x(t) + ψ(s) (x'(t) - x(t))` from the loop `x` to the loop `x'`, the smooth path
`TauCeti.smoothSegmentPath` from `x(t)` to `x'(t)` in each loop. -/
def loopInterpolation (x x' : ℝ → E) (z : ℝ × ℝ) : E :=
  smoothSegmentPath (x z.2) (x' z.2) z.1

/-- The interpolating cylinder at `(s, t)` is the smooth path from `x(t)` to `x'(t)` at `s`. -/
@[simp]
theorem loopInterpolation_apply (x x' : ℝ → E) (s t : ℝ) :
    loopInterpolation x x' (s, t) = smoothSegmentPath (x t) (x' t) s :=
  (rfl)

/-- The interpolating cylinder between `Cⁿ` loops is `Cⁿ`. -/
theorem contDiff_loopInterpolation {n : ℕ∞} {x x' : ℝ → E} (hx : ContDiff ℝ n x)
    (hx' : ContDiff ℝ n x') : ContDiff ℝ n (loopInterpolation x x') := by
  have h : loopInterpolation x x' =
      fun z ↦ x z.2 + Real.smoothTransition z.1 • (x' z.2 - x z.2) :=
    funext fun z ↦ smoothSegmentPath_def _ _ z.1
  rw [h]
  exact (hx.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
    ((hx'.comp contDiff_snd).sub (hx.comp contDiff_snd)))

/-- For `ψ = Real.smoothTransition`, the derivative of `r ↦ loopInterpolation f g (u r, r)`
at `s` is `f' + (ψ'(u s) * u') • (g s - f s) + ψ(u s) • (g' - f')`. -/
theorem _root_.HasDerivAt.loopInterpolation {f g : ℝ → E} {u : ℝ → ℝ} {f' g' : E} {s u' : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r ↦ loopInterpolation f g (u r, r))
      (f' + (deriv Real.smoothTransition (u s) * u') • (g s - f s) +
        Real.smoothTransition (u s) • (g' - f')) s := by
  rw [add_assoc, add_comm ((deriv Real.smoothTransition (u s) * u') • (g s - f s))]
  have h : (fun r ↦ TauCeti.loopInterpolation f g (u r, r)) =
      f + (fun r ↦ Real.smoothTransition (u r)) • (g - f) := by
    funext r
    simp only [loopInterpolation_apply, smoothSegmentPath_def, Pi.add_apply, Pi.smul_apply',
      Pi.sub_apply]
  rw [h]
  simpa only [Pi.sub_apply] using hf.add (hu.smoothTransition.smul (hg.sub hf))

/-- The interpolating cylinder between loops of period `c` has period `c` in `t`. -/
theorem periodic_loopInterpolation {x x' : ℝ → E} {c : ℝ} (hx : Function.Periodic x c)
    (hx' : Function.Periodic x' c) (s : ℝ) :
    Function.Periodic (fun t ↦ loopInterpolation x x' (s, t)) c := fun t ↦ by
  simp only [loopInterpolation_apply, hx t, hx' t]

/-- The interpolating cylinder from `x` to `x'` equals `x(t)` at `(s, t)` for `s ≤ 0`. -/
theorem loopInterpolation_of_nonpos (x x' : ℝ → E) {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    loopInterpolation x x' (s, t) = x t :=
  smoothSegmentPath_of_nonpos _ _ hs

/-- The interpolating cylinder from `x` to `x'` equals `x'(t)` at `(s, t)` for `s ≥ 1`. -/
theorem loopInterpolation_of_one_le (x x' : ℝ → E) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    loopInterpolation x x' (s, t) = x' t :=
  smoothSegmentPath_of_one_le _ _ hs

/-- The interpolating cylinder from `x` to `x'` is `x(t)` for `s ≤ 0`, so its loops converge to
`x` as `s → -∞`, uniformly on every set of times. -/
theorem tendstoUniformlyOn_loopInterpolation_atBot (x x' : ℝ → E) (A : Set ℝ) :
    TendstoUniformlyOn (Function.curry (loopInterpolation x x')) x atBot A := by
  refine TendstoUniformlyOn.const_left.congr ?_
  filter_upwards [eventually_le_atBot 0] with s hs t _
  exact (loopInterpolation_of_nonpos x x' hs t).symm

/-- The interpolating cylinder from `x` to `x'` is `x'(t)` for `s ≥ 1`, so its loops converge to
`x'` as `s → +∞`, uniformly on every set of times. -/
theorem tendstoUniformlyOn_loopInterpolation_atTop (x x' : ℝ → E) (A : Set ℝ) :
    TendstoUniformlyOn (Function.curry (loopInterpolation x x')) x' atTop A := by
  refine TendstoUniformlyOn.const_left.congr ?_
  filter_upwards [eventually_ge_atTop 1] with s hs t _
  exact (loopInterpolation_of_one_le x x' hs t).symm

/-- Near every point with `s < 0`, the interpolating cylinder from `x` to `x'` is the cylinder
`(s, t) ↦ x(t)`. -/
theorem eventuallyEq_loopInterpolation_of_fst_neg (x x' : ℝ → E) {z : ℝ × ℝ} (hz : z.1 < 0) :
    loopInterpolation x x' =ᶠ[𝓝 z] fun w ↦ x w.2 :=
  eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hz) fun w hw ↦
    loopInterpolation_of_nonpos x x' (s := w.1) (le_of_lt hw) w.2

/-- Near every point with `s > 1`, the interpolating cylinder from `x` to `x'` is the cylinder
`(s, t) ↦ x'(t)`. -/
theorem eventuallyEq_loopInterpolation_of_one_lt_fst (x x' : ℝ → E) {z : ℝ × ℝ}
    (hz : 1 < z.1) : loopInterpolation x x' =ᶠ[𝓝 z] fun w ↦ x' w.2 :=
  eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz) fun w hw ↦
    loopInterpolation_of_one_le x x' (s := w.1) (le_of_lt hw) w.2

/-! ### Smooth paths through finitely many points -/

section Polygonal

variable {R X : Type*} [Ring R] [Algebra ℝ R] [AddCommGroup X] [Module R X] (a : ℕ → X)

/-- The smooth path `x ↦ a 0 + ∑_{i ≤ L} ψ(x - i) (a (i + 1) - a i)` through the points
`a 0, …, a (L + 1)` equals `a 0` for `x ≤ 0`: every weight vanishes. -/
theorem add_sum_smoothTransition_smul_sub_of_nonpos (L : ℕ) {x : ℝ} (hx : x ≤ 0) :
    a 0 + ∑ i ∈ Finset.range (L + 1),
      algebraMap ℝ R (Real.smoothTransition (x - i)) • (a (i + 1) - a i) = a 0 := by
  refine add_eq_left.2 (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i]), map_zero,
    zero_smul]

/-- The smooth path `x ↦ a 0 + ∑_{i ≤ L} ψ(x - i) (a (i + 1) - a i)` through the points
`a 0, …, a (L + 1)` equals `a (L + 1)` for `x ≥ L + 1`: every weight is `1`, and the sum
telescopes. -/
theorem add_sum_smoothTransition_smul_sub_of_le {L : ℕ} {x : ℝ} (hx : (L : ℝ) + 1 ≤ x) :
    a 0 + ∑ i ∈ Finset.range (L + 1),
      algebraMap ℝ R (Real.smoothTransition (x - i)) • (a (i + 1) - a i) = a (L + 1) := by
  rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_range_sub, add_sub_cancel]
  have hi : (i : ℝ) + 1 ≤ L + 1 := by exact_mod_cast Finset.mem_range.1 hi
  rw [Real.smoothTransition.one_of_one_le (by linarith), map_one, one_smul]

/-- On `[j, j + 1]`, the smooth path `x ↦ a 0 + ∑_{i ≤ L} ψ(x - i) (a (i + 1) - a i)` through the
points `a 0, …, a (L + 1)` is the combination `(1 - τ) a j + τ a (j + 1)` with `τ = ψ(x - j)`:
the terms `i < j` have weight `1` and telescope to `a j - a 0`, and the terms `i > j` have weight
`0`. In a normed space this is `TauCeti.smoothSegmentPath (a j) (a (j + 1)) (x - j)`. -/
theorem add_sum_smoothTransition_smul_sub_of_mem_Icc {L j : ℕ} (hj : j ≤ L) {x : ℝ}
    (hx : x ∈ Icc (j : ℝ) (j + 1)) :
    a 0 + ∑ i ∈ Finset.range (L + 1),
      algebraMap ℝ R (Real.smoothTransition (x - i)) • (a (i + 1) - a i) =
    algebraMap ℝ R (1 - Real.smoothTransition (x - j)) • a j +
      algebraMap ℝ R (Real.smoothTransition (x - j)) • a (j + 1) := by
  have hlt : ∑ i ∈ Finset.range j,
      algebraMap ℝ R (Real.smoothTransition (x - i)) • (a (i + 1) - a i) = a j - a 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]), map_one, one_smul]
  have hgt : ∑ i ∈ Finset.Ico (j + 1) (L + 1),
      algebraMap ℝ R (Real.smoothTransition (x - i)) • (a (i + 1) - a i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hx.2]), map_zero, zero_smul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.lt_succ_of_le hj), Finset.sum_range_succ, hlt, hgt,
    map_sub, map_one, sub_smul, one_smul, smul_sub]
  abel

/-- Every value of the smooth path `x ↦ a 0 + ∑_{i ≤ L} ψ(x - i) (a (i + 1) - a i)` through the
points `a 0, …, a (L + 1)` is a combination `(1 - τ) a j + τ a (j + 1)` of two consecutive points
with `τ ∈ [0, 1]`, where `x ∈ [j, j + 1]` when `x ∈ [0, L + 1]`. -/
theorem exists_add_sum_smoothTransition_smul_sub_eq (L : ℕ) (x : ℝ) :
    ∃ j ≤ L, (x ∈ Icc (0 : ℝ) (L + 1) → x ∈ Icc (j : ℝ) (j + 1)) ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
      a 0 + ∑ i ∈ Finset.range (L + 1),
        algebraMap ℝ R (Real.smoothTransition (x - i)) • (a (i + 1) - a i) =
      algebraMap ℝ R (1 - τ) • a j + algebraMap ℝ R τ • a (j + 1) := by
  -- Outside `[0, L + 1]` the path is at one of its ends.
  rcases lt_or_ge x 0 with hx0 | hx0
  · exact ⟨0, L.zero_le, fun h ↦ absurd h.1 hx0.not_ge, 0, ⟨le_rfl, zero_le_one⟩, by
      simpa using add_sum_smoothTransition_smul_sub_of_nonpos (R := R) a L hx0.le⟩
  rcases lt_or_ge (L + 1 : ℝ) x with hxL | hxL
  · exact ⟨L, le_rfl, fun h ↦ absurd h.2 hxL.not_ge, 1, ⟨zero_le_one, le_rfl⟩, by
      simpa using add_sum_smoothTransition_smul_sub_of_le (R := R) a hxL.le⟩
  obtain ⟨j, hj, hjx⟩ := exists_lt_mem_Icc_add_natCast_mul (a := 0) (h := 1) L.succ_ne_zero
    (by simpa using And.intro hx0 hxL)
  simp only [zero_add, mul_one] at hjx
  exact ⟨j, Nat.lt_succ_iff.1 hj, fun _ ↦ hjx, Real.smoothTransition (x - j),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    add_sum_smoothTransition_smul_sub_of_mem_Icc a (Nat.lt_succ_iff.1 hj) hjx⟩

/-- **The smooth path through finitely many points, run over `[0, 1]`.** Let `b` be the path
`p ↦ a 0 + ∑_{i ≤ L} ψ((L + 1) p - i) (a (i + 1) - a i)` through the points `a 0, …, a (L + 1)`,
whose weights are the stage times `TauCeti.stageTime (L + 1) i`. It equals `a 0` for `p ≤ 0` and
`a (L + 1)` for `1 ≤ p`, and every value is a combination `(1 - τ) a j + τ a (j + 1)` of two
consecutive points with `τ ∈ [0, 1]`, where `(L + 1) p ∈ [j, j + 1]` when `p ∈ [0, 1]`. -/
theorem add_sum_stageTime_smul_sub_spec {L : ℕ} {b : ℝ → X}
    (hb : ∀ p, b p = a 0 + ∑ i ∈ Finset.range (L + 1),
      algebraMap ℝ R (stageTime (L + 1) i p) • (a (i + 1) - a i)) :
    (∀ p ≤ 0, b p = a 0) ∧ (∀ p, 1 ≤ p → b p = a (L + 1)) ∧
      ∀ p, ∃ j ≤ L, (p ∈ Icc (0 : ℝ) 1 → (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1)) ∧
        ∃ τ ∈ Icc (0 : ℝ) 1,
          b p = algebraMap ℝ R (1 - τ) • a j + algebraMap ℝ R τ • a (j + 1) := by
  simp only [stageTime_def, Nat.cast_add, Nat.cast_one] at hb
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · rw [hb]
    exact add_sum_smoothTransition_smul_sub_of_nonpos a L
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp)
  · rw [hb]
    exact add_sum_smoothTransition_smul_sub_of_le a (le_mul_of_one_le_right (by positivity) hp)
  · obtain ⟨j, hj, hjp, τ, hτ, h⟩ := exists_add_sum_smoothTransition_smul_sub_eq (R := R) a L
      ((L + 1 : ℝ) * p)
    exact ⟨j, hj, fun hp ↦ hjp ⟨mul_nonneg (by positivity) hp.1,
      mul_le_of_le_one_right (by positivity) hp.2⟩, τ, hτ, (hb p).trans h⟩

end Polygonal

end TauCeti
