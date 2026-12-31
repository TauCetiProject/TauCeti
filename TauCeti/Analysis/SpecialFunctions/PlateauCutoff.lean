/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Plateau cutoffs on the real line

The continuous cutoff `plateauCutoff δ M` is the product of a ramp rising from `0` to `1` between
`δ / 2` and `δ` in `|r|` and a cutoff falling from `1` to `0` between `M` and `M + 1`. It is even,
takes values in `[0, 1]`, and for `δ > 0` equals `1` when `δ ≤ |r| ≤ M`. Such cutoffs remove small
and large jumps when passing to vague convergence away from the origin.
-/
public section
noncomputable section
open Set
open scoped Topology
namespace TauCeti
/-- For `δ > 0`, a continuous plateau cutoff equal to `0` near `0`, `1` on `[δ, M]` in absolute
value, and `0` for `|r| ≥ M + 1`. -/
noncomputable def plateauCutoff (δ M r : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one ((|r| - δ / 2) / (δ / 2)) : ℝ) *
    (Set.projIcc (0 : ℝ) 1 zero_le_one (M + 1 - |r|) : ℝ)
/-- The defining equation of the plateau cutoff. -/
theorem plateauCutoff_def (δ M r : ℝ) :
    plateauCutoff δ M r =
      (Set.projIcc (0 : ℝ) 1 zero_le_one ((|r| - δ / 2) / (δ / 2)) : ℝ) *
        (Set.projIcc (0 : ℝ) 1 zero_le_one (M + 1 - |r|) : ℝ) := (rfl)
/-- The plateau cutoff is even. -/
@[simp]
theorem plateauCutoff_neg (δ M r : ℝ) : plateauCutoff δ M (-r) = plateauCutoff δ M r := by
  simp only [plateauCutoff, abs_neg]
/-- The plateau cutoff `plateauCutoff δ M` is continuous. -/
@[fun_prop]
theorem continuous_plateauCutoff (δ M : ℝ) : Continuous (plateauCutoff δ M) := by
  unfold plateauCutoff
  have h : Continuous fun x : ℝ => (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
    continuous_subtypeVal.comp continuous_projIcc
  exact (h.comp ((continuous_abs.sub continuous_const).div_const _)).mul
    (h.comp ((continuous_const.sub continuous_abs)))
/-- The plateau cutoff `plateauCutoff δ M` is nonnegative. -/
theorem plateauCutoff_nonneg (δ M r : ℝ) : 0 ≤ plateauCutoff δ M r := by
  unfold plateauCutoff
  exact mul_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one _).property.1
    (Set.projIcc (0 : ℝ) 1 zero_le_one _).property.1
/-- The plateau cutoff `plateauCutoff δ M` is bounded by `1`. -/
theorem plateauCutoff_le_one (δ M r : ℝ) : plateauCutoff δ M r ≤ 1 := by
  unfold plateauCutoff
  have h1 := (Set.projIcc (0 : ℝ) 1 zero_le_one ((|r| - δ / 2) / (δ / 2))).property
  have h2 := (Set.projIcc (0 : ℝ) 1 zero_le_one (M + 1 - |r|)).property
  nlinarith [h1.1, h1.2, h2.1, h2.2]
/-- The plateau cutoff `plateauCutoff δ M` vanishes for `|r| < δ / 2`. -/
theorem plateauCutoff_eq_zero_of_abs_lt {δ M r : ℝ} (hr : |r| < δ / 2) :
    plateauCutoff δ M r = 0 := by
  have hδ : 0 < δ := by linarith [abs_nonneg r]
  unfold plateauCutoff
  have hquot : (|r| - δ / 2) / (δ / 2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have h0 := Set.projIcc_of_le_left (a := (0 : ℝ)) (b := 1) zero_le_one hquot
  rw [h0]
  simp
/-- For `δ > 0`, the plateau cutoff `plateauCutoff δ M` equals `1` for `δ ≤ |r| ≤ M`. -/
theorem plateauCutoff_eq_one_of_le_abs_of_abs_le {δ M r : ℝ} (hδ : 0 < δ) (hdr : δ ≤ |r|)
    (hrM : |r| ≤ M) : plateauCutoff δ M r = 1 := by
  unfold plateauCutoff
  have hquot : 1 ≤ (|r| - δ / 2) / (δ / 2) := by rw [le_div_iff₀ (half_pos hδ)]; linarith
  have h1 := Set.projIcc_of_right_le (a := (0 : ℝ)) (b := 1) zero_le_one hquot
  have h2arg : 1 ≤ M + 1 - |r| := by linarith
  have h2 := Set.projIcc_of_right_le (a := (0 : ℝ)) (b := 1) zero_le_one h2arg
  rw [h1, h2]
  norm_num
/-- The plateau cutoff `plateauCutoff δ M` vanishes for `M + 1 ≤ |r|`. -/
theorem plateauCutoff_eq_zero_of_le_abs {δ M r : ℝ} (hr : M + 1 ≤ |r|) :
    plateauCutoff δ M r = 0 := by
  unfold plateauCutoff
  have hneg : M + 1 - |r| ≤ 0 := by linarith
  have h0 := Set.projIcc_of_le_left (a := (0 : ℝ)) (b := 1) zero_le_one hneg
  rw [h0]
  simp
end TauCeti
