/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FirstPassage
public import TauCeti.Probability.Process.SkorokhodSpace.Excursion

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Probability.Process.SkorokhodSpace.Path.Inf
import TauCeti.Topology.Instances.NNRat

/-!
# Examples: paths in the excursion space and outside it

The following paths belong to `TauCeti.Cadlag.excursionSet`, with lifetime `1`.

* The path `t ↦ max 0 (t (1 - t))` starts from zero. In particular `TauCeti.Cadlag.life` is `0` on
  it, so it differs from `TauCeti.Cadlag.lifetime`.
* The path `t ↦ max 0 (1 - t)` starts from `1`: an excursion may start by a jump.
* The indicator function of `[0, 1)` reaches zero by a jump.
* The path equal to `t (1 - t) (t - 1 / √2) ^ 2` on `[0, 1]` and to `0` after time `1` is positive
  at every rational time of `(0, 1)`, but its infimum over `[1 / 2, 3 / 4]` is `0`. So positivity
  before the lifetime cannot be tested at rational times.

The following paths do not belong to `TauCeti.Cadlag.excursionSet`: the zero path, whose lifetime is
`0`; the path `t ↦ t`, whose lifetime is infinite; and minus the indicator function of `[0, 1)`,
whose lifetime is `1` but which takes negative values.
-/

public section

open Set TauCeti.Cadlag
open TauCeti.Examples.CadlagFirstPassage (linearPath linearPath_apply)
open scoped ENNReal NNReal

namespace TauCeti.Examples.CadlagExcursion

/-! ### Paths in the excursion space -/

/-- The path `t ↦ max 0 (t (1 - t))`. -/
noncomputable def parabolicPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ max 0 ((t : ℝ) * (1 - t)), by fun_prop⟩

@[simp] theorem parabolicPath_apply (t : ℝ≥0) :
    parabolicPath t = max 0 ((t : ℝ) * (1 - t)) := by simp [parabolicPath]

/-- The path `t ↦ max 0 (t (1 - t))` has lifetime `1`. -/
theorem lifetime_parabolicPath : lifetime parabolicPath = 1 := by
  refine dense_univ.cadlag_lifetime_eq_coe (fun s hs ↦ ?_) fun s _ h0 h1 ↦ ?_
  · rw [parabolicPath_apply, max_eq_left]
    exact mul_nonpos_of_nonneg_of_nonpos s.coe_nonneg (sub_nonpos.2 (NNReal.one_le_coe.2 hs.le))
  · rw [parabolicPath_apply]
    exact (lt_max_of_lt_right
      (mul_pos (NNReal.coe_pos.2 h0) (sub_pos.2 (NNReal.coe_lt_one.2 h1)))).ne'

example : parabolicPath ∈ excursionSet := by
  simp [lifetime_parabolicPath]

/-- The path `t ↦ max 0 (t (1 - t))` starts from zero, so its first time near zero is `0`. -/
example : life parabolicPath = 0 :=
  nonpos_iff_eq_zero.1 (life_le_of_apply_nonpos (t := 0) (by simp))

/-- The path `t ↦ max 0 (1 - t)`. -/
noncomputable def descendingPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ max 0 (1 - (t : ℝ)), by fun_prop⟩

@[simp] theorem descendingPath_apply (t : ℝ≥0) : descendingPath t = max 0 (1 - (t : ℝ)) := by
  simp [descendingPath]

/-- The path `t ↦ max 0 (1 - t)` has lifetime `1`. -/
theorem lifetime_descendingPath : lifetime descendingPath = 1 := by
  refine dense_univ.cadlag_lifetime_eq_coe (fun s hs ↦ ?_) fun s _ _ h1 ↦ ?_
  · rw [descendingPath_apply, max_eq_left (sub_nonpos.2 (NNReal.one_le_coe.2 hs.le))]
  · rw [descendingPath_apply]
    exact (lt_max_of_lt_right (sub_pos.2 (NNReal.coe_lt_one.2 h1))).ne'

example : descendingPath ∈ excursionSet ∧ descendingPath 0 = 1 := by
  simp [lifetime_descendingPath]

/-- The path equal to `c` on `[0, 1)` and to `0` from time `1` on. -/
noncomputable def killedPath (c : ℝ) : Cadlag ℝ :=
  finStepPath ![1] ![c, 0]

/-- The path `killedPath c` is `c` before time `1` and `0` from time `1` on. -/
theorem killedPath_apply (c : ℝ) (t : ℝ≥0) : killedPath c t = if t < 1 then c else 0 :=
  congrFun (coe_finStepPath_one 1 c 0) t

/-- For `c ≠ 0`, the path `killedPath c` has lifetime `1`. -/
theorem lifetime_killedPath {c : ℝ} (hc : c ≠ 0) : lifetime (killedPath c) = 1 := by
  refine dense_univ.cadlag_lifetime_eq_coe (fun s hs ↦ ?_) fun s _ _ h1 ↦ ?_
  · rw [killedPath_apply, ite_eq_right hs.not_gt]
  · rwa [killedPath_apply, ite_eq_left h1]

/-- The indicator function of `[0, 1)` is in the excursion space. -/
example : killedPath 1 ∈ excursionSet := by
  refine mem_excursionSet_iff.2 ⟨?_, ?_, fun t ↦ ?_⟩
  · simp [lifetime_killedPath]
  · simp [lifetime_killedPath]
  · rw [killedPath_apply]
    positivity

/-- The path equal to `t (1 - t) (t - 1 / √2) ^ 2` on `[0, 1]` and to `0` after time `1`. -/
noncomputable def touchingPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ max 0 ((t : ℝ) * (1 - t)) * ((t : ℝ) - (√2)⁻¹) ^ 2, by fun_prop⟩

@[simp] theorem touchingPath_apply (t : ℝ≥0) :
    touchingPath t = max 0 ((t : ℝ) * (1 - t)) * ((t : ℝ) - (√2)⁻¹) ^ 2 := by
  simp [touchingPath]

/-- The path `touchingPath` is nonnegative. -/
theorem touchingPath_nonneg (t : ℝ≥0) : 0 ≤ touchingPath t := by
  rw [touchingPath_apply]
  positivity

/-- The path `touchingPath` is positive at every rational time of `(0, 1)`. -/
theorem touchingPath_pos_of_rat {q : ℚ≥0} (h0 : 0 < (q : ℝ≥0)) (h1 : (q : ℝ≥0) < 1) :
    0 < touchingPath q := by
  have hq : ((q : ℝ≥0) : ℝ) - (√2)⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦
    irrational_sqrt_two.inv.ne_rat q (by rw [← h]; norm_cast)
  rw [touchingPath_apply]
  exact mul_pos (lt_max_of_lt_right
    (mul_pos (NNReal.coe_pos.2 h0) (sub_pos.2 (NNReal.coe_lt_one.2 h1)))) (by positivity)

/-- The path `touchingPath` has lifetime `1`. -/
theorem lifetime_touchingPath : lifetime touchingPath = 1 := by
  refine NNRat.denseRange_cast_nnreal.cadlag_lifetime_eq_coe (fun s hs ↦ ?_) ?_
  · rw [touchingPath_apply, max_eq_left, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos s.coe_nonneg (sub_nonpos.2 (NNReal.one_le_coe.2 hs.le))
  · rintro _ ⟨q, rfl⟩ h0 h1
    exact (touchingPath_pos_of_rat h0 h1).ne'

example : touchingPath ∈ excursionSet :=
  mem_excursionSet_iff.2
    ⟨by simp [lifetime_touchingPath], by simp [lifetime_touchingPath], touchingPath_nonneg⟩

/-- The infimum of `touchingPath` over `[1 / 2, 3 / 4]` is `0`: it vanishes at `1 / √2`. -/
example : touchingPath.pathInf (1 / 2) (3 / 4) = 0 := by
  have hle : (1 / 2 : ℝ≥0) ≤ (NNReal.sqrt 2)⁻¹ ∧ (NNReal.sqrt 2)⁻¹ ≤ (3 / 4 : ℝ≥0) := by
    rw [← NNReal.sqrt_inv, NNReal.le_sqrt_iff_sq_le, NNReal.sqrt_le_iff_le_sq,
      ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num
  refine le_antisymm ((touchingPath.pathInf_le hle.1 hle.2).trans_eq (by simp)) ?_
  exact (touchingPath.le_pathInf_iff (hle.1.trans hle.2)).2 fun r _ _ ↦ touchingPath_nonneg r

/-! ### Paths outside the excursion space -/

/-- The zero path has lifetime `0`. -/
example : const (0 : ℝ) ∉ excursionSet := by simp

/-- The path `t ↦ t` has infinite lifetime. -/
theorem lifetime_linearPath : lifetime linearPath = ⊤ :=
  lifetime_eq_top_iff.2 fun s ↦ ⟨s + 1, lt_add_one s, by
    rw [linearPath_apply]
    positivity⟩

example : linearPath ∉ excursionSet := by simp [lifetime_linearPath]

/-- Minus the indicator function of `[0, 1)` has lifetime `1`, but it takes negative values. -/
example : lifetime (killedPath (-1)) = 1 ∧ killedPath (-1) ∉ excursionSet := by
  refine ⟨lifetime_killedPath (by norm_num), fun h ↦ ?_⟩
  have h0 := (mem_excursionSet_iff.1 h).2.2 0
  rw [killedPath_apply, ite_eq_left zero_lt_one] at h0
  norm_num at h0

end TauCeti.Examples.CadlagExcursion
