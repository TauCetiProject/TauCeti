/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Push

/-!
# The radial push on the Euclidean disk

For `0 ≤ r`, the straight-line homotopy `TauCeti.radialPush r` maps the closed unit ball into
itself, so it restricts to a homotopy `TauCeti.TopCat.diskRadialPush r` of the disk
`TopCat.disk n`. It starts at the identity and, for `0 < r ≤ 1`, fixes the boundary sphere at all
times and ends by sending the shell `r ≤ ‖x‖` into the boundary sphere. Its end map
`x ↦ x / max r ‖x‖` and the reversed homotopy from it to the identity are how a map defined on the
boundary sphere is spread over the outer shell of a disk, as in cell reattachment arguments.

## Main declarations

* `TauCeti.TopCat.diskRadialPush`: the radial push `TauCeti.radialPush r` on the disk.
* `TauCeti.TopCat.diskRadialPush_diskBoundaryInclusion`: it fixes the boundary sphere.
* `TauCeti.TopCat.norm_diskRadialPush_one`: at the end it sends the shell `r ≤ ‖x‖` into the
  boundary sphere.
* `TauCeti.TopCat.coe_diskRadialPush_one_of_norm_le`,
  `TauCeti.TopCat.coe_diskRadialPush_one_of_le_norm`: its end map is `x ↦ r⁻¹ • x` on the ball
  of radius `r` and `x ↦ x / ‖x‖` on the shell `r ≤ ‖x‖`.
* `TauCeti.TopCat.clampMap`: the homotopy `w ↦ w / max (a + (1 - a) t) ‖w‖` from that end map
  with radius `a` to the identity, which fixes the boundary sphere.
* `TauCeti.TopCat.clampMap_eq_diskRadialPush_one`: at time `t` it is that end map with radius
  `a + (1 - a) t`.
-/

public section

noncomputable section

open Metric unitInterval

universe u

namespace TauCeti.TopCat

variable {n : ℕ} {r : ℝ}

/-- The radial push `TauCeti.radialPush r`, for `0 ≤ r`, as a homotopy of the disk
`TopCat.disk n`: at time `t` it sends `x` to `(1 - t) • x + t • r⁻¹ • radialRetraction r x`. -/
def diskRadialPush (n : ℕ) (hr : 0 ≤ r) : C(I × TopCat.disk.{u} n, TopCat.disk.{u} n) where
  toFun p := ULift.up ⟨radialPush r p.1 p.2.down.val, mem_closedBall_zero_iff.2 <|
    norm_radialPush_le_one p.1 (mem_closedBall_zero_iff.1 p.2.down.property)⟩
  continuous_toFun := continuous_uliftUp.comp <| ((continuous_radialPush hr).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp
      (continuous_uliftDown.comp continuous_snd)))).subtype_mk _

@[simp]
theorem coe_diskRadialPush_apply_down (hr : 0 ≤ r) (t : I) (x : TopCat.disk.{u} n) :
    ((diskRadialPush n hr (t, x)).down : EuclideanSpace ℝ (Fin n)) = radialPush r t x.down.val :=
  (rfl)

/-- At time `0` the radial push on the disk is the identity. -/
@[simp]
theorem diskRadialPush_zero (hr : 0 ≤ r) (x : TopCat.disk.{u} n) :
    diskRadialPush n hr (0, x) = x :=
  ULift.ext (Subtype.ext ((coe_diskRadialPush_apply_down hr 0 x).trans (radialPush_zero r _)))

/-- For `0 < r ≤ 1`, the radial push on the disk fixes the boundary sphere. -/
theorem diskRadialPush_diskBoundaryInclusion (hr : 0 < r) (hr1 : r ≤ 1) (t : I)
    (s : TopCat.diskBoundary.{u} n) :
    diskRadialPush n hr.le (t, TopCat.diskBoundaryInclusion n s) =
      TopCat.diskBoundaryInclusion n s :=
  ULift.ext (Subtype.ext ((coe_diskRadialPush_apply_down hr.le t _).trans
    (radialPush_of_norm_eq_one hr hr1 t
      (norm_diskBoundaryInclusion s))))

/-- At the end, the radial push on the disk sends the shell `r ≤ ‖x‖` into the boundary sphere. -/
theorem norm_diskRadialPush_one (hr : 0 < r) {x : TopCat.disk.{u} n} (hx : r ≤ ‖x.down.val‖) :
    ‖(diskRadialPush n hr.le (1, x)).down.val‖ = 1 := by
  rw [coe_diskRadialPush_apply_down, norm_radialPush_one hr hx]

/-- At the end, the radial push on the disk sends a point `x` of the ball of radius `r` to
`r⁻¹ • x`. -/
theorem coe_diskRadialPush_one_of_norm_le (hr : 0 ≤ r) {x : TopCat.disk.{u} n}
    (hx : ‖x.down.val‖ ≤ r) : (diskRadialPush n hr (1, x)).down.val = r⁻¹ • x.down.val := by
  rw [coe_diskRadialPush_apply_down, radialPush_one, radialRetraction_of_norm_le hx]

/-- At the end, the radial push on the disk sends a point `x` of the shell `r ≤ ‖x‖` to
`x / ‖x‖`. -/
theorem coe_diskRadialPush_one_of_le_norm (hr : 0 < r) {x : TopCat.disk.{u} n}
    (hx : r ≤ ‖x.down.val‖) :
    (diskRadialPush n hr.le (1, x)).down.val = ‖x.down.val‖⁻¹ • x.down.val := by
  rw [coe_diskRadialPush_apply_down, radialPush_one, radialRetraction_of_le_norm hx, smul_smul,
    div_eq_mul_inv, inv_mul_cancel_left₀ hr.ne']

/-- At time `t`, the self-map `w ↦ w / max (a + (1 - a) t) ‖w‖` of the disk, for `0 < a ≤ 1`. It
scales the ball of radius `a + (1 - a) t` onto the disk and pushes the rest radially onto the
boundary sphere: the end map of `TauCeti.TopCat.diskRadialPush` with radius `a + (1 - a) t`. At
time `1` it is the identity, and it fixes the boundary sphere at all times. -/
def clampMap (n : ℕ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    C(I × TopCat.disk.{u} n, TopCat.disk.{u} n) :=
  ⟨fun q ↦ ULift.up ⟨(max (a + (1 - a) * q.1) ‖q.2.down.val‖)⁻¹ • q.2.down.val, by
    have hpos : 0 < max (a + (1 - a) * (q.1 : ℝ)) ‖q.2.down.val‖ :=
      lt_max_of_lt_left (by nlinarith [q.1.property.1])
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _⟩, by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    have hn : Continuous fun q : I × TopCat.disk.{u} n ↦ q.2.down.val := by fun_prop
    exact (((continuous_const.add (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst))).max (continuous_norm.comp hn)).inv₀
        fun q ↦ (lt_max_of_lt_left (add_pos_of_pos_of_nonneg ha
          (mul_nonneg (by linarith) q.1.property.1))).ne').smul hn⟩

@[simp]
theorem coe_clampMap_down {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (q : I × TopCat.disk.{u} n) :
    ((clampMap n ha ha₁ q).down : EuclideanSpace ℝ (Fin n)) =
      (max (a + (1 - a) * q.1) ‖q.2.down.val‖)⁻¹ • q.2.down.val :=
  (rfl)

/-- At time `t`, the clamp map is the end map of the radial push with radius `a + (1 - a) t`. -/
theorem clampMap_eq_diskRadialPush_one {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (t : I)
    (w : TopCat.disk.{u} n) :
    clampMap n ha ha₁ (t, w) =
      diskRadialPush n (r := a + (1 - a) * t) (by nlinarith [t.property.1]) (1, w) := by
  have hr : 0 < a + (1 - a) * (t : ℝ) := by nlinarith [t.property.1]
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_clampMap_down]
  rcases le_total ‖w.down.val‖ (a + (1 - a) * t) with hw | hw
  · rw [coe_diskRadialPush_one_of_norm_le hr.le hw, max_eq_left hw]
  · rw [coe_diskRadialPush_one_of_le_norm hr hw, max_eq_right hw]

/-- At time `0` the clamp map is the end map of the radial push with radius `a`. -/
@[simp]
theorem clampMap_zero {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (w : TopCat.disk.{u} n) :
    clampMap n ha ha₁ (0, w) = diskRadialPush n ha.le (1, w) := by
  simpa using clampMap_eq_diskRadialPush_one ha ha₁ 0 w

/-- At time `1` the clamp map is the identity. -/
@[simp]
theorem clampMap_one {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (w : TopCat.disk.{u} n) :
    clampMap n ha ha₁ (1, w) = w := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_clampMap_down, Set.Icc.coe_one, mul_one, add_sub_cancel,
    max_eq_left (mem_closedBall_zero_iff.1 w.down.property), inv_one, one_smul]

/-- The clamp map fixes the boundary sphere. -/
@[simp]
theorem clampMap_diskBoundaryInclusion {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (t : I)
    (θ : TopCat.diskBoundary.{u} n) :
    clampMap n ha ha₁ (t, TopCat.diskBoundaryInclusion n θ) = TopCat.diskBoundaryInclusion n θ := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_clampMap_down, TopCat.norm_diskBoundaryInclusion,
    max_eq_right (by nlinarith [t.property.1, t.property.2]), inv_one, one_smul]

end TauCeti.TopCat
